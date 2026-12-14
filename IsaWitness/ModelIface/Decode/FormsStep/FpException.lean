/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpKit
public import IsaWitness.ModelIface.Decode.Binding
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.ModelGenRun.Part0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.ModelGenRun.Part1

/-!
# Scalar FP exception-entry branch and cumulative FPSR writes (`FormsStep`, D963)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpException

def cumulativeBit : FPExc → Nat
  | .FPExc_InvalidOp => 0
  | .FPExc_DivideByZero => 1
  | .FPExc_Overflow => 2
  | .FPExc_Underflow => 3
  | .FPExc_Inexact => 4
  | .FPExc_InputDenorm => 7

def take (el : BitVec 2) (record : ExceptionRecord) : Prog :=
  .call (fun s => .exc (.takeException el record s.regs._PC 0)) (fun _ => .done)

def enter (record : ExceptionRecord) : Prog :=
  askEL2 fun enabled =>
    if enabled then testRegs hcrTge (take EL2 record) (take EL1 record)
    else take EL1 record

private def trapTail (except : ExceptionRecord) : SailM Unit := do
  let route_to_el2 ← (do
    if (← EL2Enabled ()) then
      let w__3 ← readReg Register.HCR_EL2
      pure (_get_HCR_EL2_Type_TGE w__3 == 1#1)
    else pure false : SailM Bool)
  let preferred_exception_return ← ThisInstrAddr 64
  let vect_offset : Int := BitVec.toNat 0x0#4
  let w__4 ← readReg Register.PSTATE
  if (BitVec.toNat w__4.EL >b BitVec.toNat EL1) then
    let w__5 ← readReg Register.PSTATE
    AArch64_TakeException w__5.EL except preferred_exception_return vect_offset
  else
    if route_to_el2 then
      AArch64_TakeException EL2 except preferred_exception_return vect_offset
    else
      AArch64_TakeException EL1 except preferred_exception_return vect_offset

def trapSyndrome (record : ExceptionRecord) (unknown : BitVec 3)
    (accumulated : BitVec 8) : ExceptionRecord :=
  let syndrome := BitVec.update record.syndrome 23 (Bit 1#1)
  let syndrome := Sail.BitVec.updateSubrange syndrome 10 8 unknown
  let split := (BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access accumulated 7])) +++
    Sail.BitVec.extractLsb accumulated 4 0
  let syndrome := Sail.BitVec.updateSubrange syndrome 7 7 (Sail.BitVec.extractLsb split 5 5)
  let syndrome := Sail.BitVec.updateSubrange syndrome 4 0 (Sail.BitVec.extractLsb split 4 0)
  { record with syndrome }

def fpRecord (seed : ExceptionRecord) (space : PASpace) (address : BitVec 56) : ExceptionRecord :=
  { smTrapRecord seed space address with
    exceptype := .Exception_FPTrappedException, syndrome := 0#25 }

def trapProgram (accumulated : BitVec 8) : Prog :=
  .choose 721 (.model .«ExceptionRecord») fun seed =>
  .choose 137 (.model .«PASpace») fun space =>
  .choose 6 (.bits 56) fun address =>
  .choose 6 (.bits 3) fun unknown =>
  enter (trapSyndrome (fpRecord seed space address) unknown accumulated)

private def trapPrefix (accumulated : BitVec 8) : SailM ExceptionRecord := do
  let record ← ExceptionSyndrome .Exception_FPTrappedException
  let unknown ← __UNKNOWN_bits 3
  pure (trapSyndrome record unknown accumulated)

def trapEnabled (except : FPExc) (fpcr : BitVec 64) : Bool :=
  (BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access fpcr
    (Sail.Int.toNatChecked ((cumulativeBit except : Int) + 8))])) == 1#1

def setCumulative (except : FPExc) (r : Regs) : Regs :=
  { r with FPSR := BitVec.update r.FPSR (cumulativeBit except) (Bit 1#1) }

def takeFP (except : FPExc) : Prog :=
  .choose 6 (.bits 8) fun accumulated =>
    .bump 8 (trapProgram (BitVec.update accumulated (cumulativeBit except) (Bit 1#1)))

def exceptionGate (except : FPExc) (fpcr : BitVec 64) (signal flag : Prog) : Prog :=
  if trapEnabled except fpcr then
    testRegs streaming (askFullA64 (fun full => if full then signal else flag)) signal
  else flag

def signal (except : FPExc) : SailM Unit := do
  let accumulated ← GetAccumulatedFPExceptions ()
  let accumulated := BitVec.update accumulated (cumulativeBit except) (Bit 1#1)
  let supported ← __IMPDEF_boolean "Support trapping of floating-point exceptions"
  if supported then do
    let a32 ← UsingAArch32 ()
    if a32 then AArch32_FPTrappedException accumulated
    else
      let ase ← IsASEInstruction ()
      AArch64_FPTrappedException ase accumulated
  else pure ()

private def stickyModel (except : FPExc) : SailM Unit := do
  let a32 ← UsingAArch32 ()
  if a32 then do
    let fpscr ← FPSCR_read__1 ()
    FPSCR_write (Mk_FPSCR_Type (Sail.BitVec.updateSubrange fpscr (cumulativeBit except)
      (cumulativeBit except) (Sail.BitVec.castWidth 1#1)))
  else
    let fpsr ← readReg Register.FPSR
    writeReg Register.FPSR (BitVec.update fpsr (cumulativeBit except) (Bit 1#1))

private def shouldTrap (except : FPExc) (fpcr : BitVec 64) : SailM Bool := do
  if trapEnabled except fpcr then
    let enabled ← if !(← HaveSME ()) then pure true else do
      let pstate ← readReg Register.PSTATE
      pure (pstate.SM == 0#1)
    if enabled then pure true else IsFullA64Enabled ()
  else pure false

private def processModel (except : FPExc) (fpcr : BitVec 64) : SailM Unit := do
  let _ ← undefined_bool_at (← occLabel 890) ()
  let trap ← shouldTrap except fpcr
  if trap then signal except else stickyModel except

private def exceptionPlan (except : FPExc) (fpcr : BitVec 64) (r : Regs) : Bool × List Nat :=
  if trapEnabled except fpcr then
    if streaming r then fullA64Plan r else (true, [])
  else (false, [])

def setFlag (except : FPExc) (k : Prog) : Prog :=
  .setRegs (fun _ => setCumulative except) [.field .FPSR] k

def processException (except : FPExc) (fpcr : BitVec 64) (k : Prog) : Prog :=
  .bump 890 (exceptionGate except fpcr (takeFP except) (setFlag except k))

private theorem trapTail_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    (record : ExceptionRecord) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    trapTail record s = (enter record).run s := by
  let t := BtiStep.bumpsState (el2Sites s.regs) s
  have hr : t.regs = s.regs := bumpsState_regs _ _
  have eq : EL2Enabled () s = .ok (el2At s.regs) t :=
    hSA.el2Query_run s cfg.noAArch32Above cfg.aa64el0
  have pc := hEod.thisInstrAddr_run t
  have elConst : ((0 : Nat) >b (BitVec.toNat EL1)) = false := rfl
  have outcome (el : BitVec 2) :
      (take el record).run t = AArch64_TakeException el record t.regs._PC 0 t := by
    obtain ⟨e, out, h⟩ := (hAE.ae_take el record t.regs._PC 0).err t
    simp [take, Prog.run, Call.run, Exc.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, h]
  have same : BtiStep.bumpsState (el2Sites s.regs) s = t := rfl
  cases h2 : el2At s.regs <;> cases ht : hcrTge s.regs <;>
    simp only [hcrTge] at ht <;>
    simp only [trapTail, enter, hSA.askEL2_run, same, eq, h2, testRegs_run, hr, ht,
      bind, EStateM.bind, pc, pure, EStateM.pure, PreSail.readReg_apply, Register.PSTATE_get,
      cfg.el0, elConst, BitVec.toNat_zero, Bool.false_eq_true, ↓reduceIte, outcome, hcrTge] <;>
    rfl

private theorem trapTail_err
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    (record : ExceptionRecord) (s : State) :
    ∃ e t, trapTail record s = .error e t := by
  unfold trapTail
  simp only [bind, EStateM.bind]
  cases h0 : EL2Enabled () s with
  | error e t => exact ⟨e, t, rfl⟩
  | ok en t =>
    have hstep (r2 : Bool) (t1 : State) :
        ∃ e u, (match ThisInstrAddr 64 t1 with
          | .ok ret u =>
            match readReg Register.PSTATE u with
            | .ok w4 v =>
              (if BitVec.toNat w4.EL >b BitVec.toNat EL1 then
                EStateM.bind (readReg Register.PSTATE) fun w5 =>
                  AArch64_TakeException w5.EL record ret (BitVec.toNat 0x0#4)
              else if r2 then AArch64_TakeException EL2 record ret (BitVec.toNat 0x0#4)
              else AArch64_TakeException EL1 record ret (BitVec.toNat 0x0#4)) v
            | .error e v => .error e v
          | .error e u => .error e u) = .error e u := by
      cases h2 : ThisInstrAddr 64 t1 with
      | error e u => exact ⟨e, u, rfl⟩
      | ok ret u =>
        simp only [PreSail.readReg_apply]
        split
        · exact (hAE.ae_take _ record ret _).err u
        · split
          · exact (hAE.ae_take EL2 record ret _).err u
          · exact (hAE.ae_take EL1 record ret _).err u
    cases en
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
      exact hstep false t
    · simp only [↓reduceIte, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure]
      exact hstep (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get t.regs) == 1#1) t

private theorem vectorTFV_run (s : State) :
    __IMPDEF_boolean "vector instructions set TFV to 1" s = .ok true s := rfl

private theorem tfvAfterUnknown (syndrome : BitVec 25) (unknown : BitVec 3) :
    (BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access
      (Sail.BitVec.updateSubrange (BitVec.update syndrome 23 (Bit 1#1)) 10 8 unknown) 23])) =
      1#1 := by
  rw [IsaWitness.ModelIface.Decode.singletonAccess _ _ (by decide)]
  have bitOne : Bit 1#1 = 1#1 := rfl
  have tfv : (Sail.BitVec.updateSubrange
      (BitVec.update syndrome 23 (Bit 1#1)) 10 8 unknown).getLsbD 23 = true := by
    simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.update, bitOne,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_one]
    rfl
  rw [tfv]; rfl

private theorem trap_decomp (is_ase : Bool) (accumulated : BitVec 8) :
    AArch64_FPTrappedException is_ase accumulated =
      EStateM.bind (trapPrefix accumulated) trapTail := by
  funext s
  cases hx : ExceptionSyndrome .Exception_FPTrappedException s with
  | error e t =>
    simp only [AArch64_FPTrappedException, trapPrefix, bind, EStateM.bind, hx]
  | ok record t =>
    cases hu : __UNKNOWN_bits 3 t with
    | error e u =>
      cases is_ase <;>
        simp only [AArch64_FPTrappedException, trapPrefix, bind, EStateM.bind, hx,
          vectorTFV_run, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, hu]
    | ok unknown u =>
      cases is_ase <;>
        simp only [AArch64_FPTrappedException, trapPrefix, bind, EStateM.bind, hx,
          vectorTFV_run, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, hu,
          tfvAfterUnknown, BitVec.reduceBEq, trapSyndrome, trapTail] <;> rfl

private theorem fpTrap_err
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    (is_ase : Bool) (accumulated : BitVec 8) (s : State) :
    ∃ e t, AArch64_FPTrappedException is_ase accumulated s = .error e t := by
  rw [congrFun (trap_decomp is_ase accumulated) s]
  cases hp : trapPrefix accumulated s with
  | error e t => exact ⟨e, t, by simp [EStateM.bind, hp]⟩
  | ok rec t =>
    obtain ⟨e, u, h⟩ := trapTail_err rec t
    exact ⟨e, u, by simp [EStateM.bind, hp, h]⟩

private theorem unknownBits_run (n : Nat) (s : State) :
    __UNKNOWN_bits n s = (Undef.bits n).run (nextLabel 6 s) (bumpState 6 s) := by
  have width : Sail.Int.toNatChecked (n : Int) = n := by simp [Sail.Int.toNatChecked]
  simp only [__UNKNOWN_bits, bind, EStateM.bind, occLabel_run, Functor.map, EStateM.map, Undef.run]
  generalize h : Sail.Int.toNatChecked (n : Int) = w
  have same : w = n := h.symm.trans width
  clear h; subst w
  cases undefined_bitvector_at (nextLabel 6 s) n (bumpState 6 s) <;>
    simp only [Sail.BitVec.castWidth_eq]

theorem trapProgram_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    (is_ase : Bool) (accumulated : BitVec 8) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    AArch64_FPTrappedException is_ase accumulated s = (trapProgram accumulated).run s := by
  let s1 := bumpState 721 s
  let s2 := bumpState 137 s1
  let s3 := bumpState 6 s2
  let s4 := bumpState 6 s3
  have h1 := hDraw.undef_pure (.model .«ExceptionRecord»)
    (by intro l state; exact ⟨_, rfl⟩) (nextLabel 721 s) s1
  have h2 := hDraw.undef_pure (.model .«PASpace»)
    (by intro l state; exact ⟨_, rfl⟩) (nextLabel 137 s1) s2
  have h3 := hDraw.undef_pure (.bits 56) (by trivial) (nextLabel 6 s2) s3
  have h4 := hDraw.undef_pure (.bits 3) (by trivial) (nextLabel 6 s3) s4
  obtain ⟨rec, hrec⟩ := h1
  obtain ⟨sp, hsp⟩ := h2
  obtain ⟨pa, hpa⟩ := h3
  obtain ⟨unknown, hunknown⟩ := h4
  have record : ExceptionSyndrome .Exception_FPTrappedException s =
    .ok (fpRecord rec sp pa) s3 := by
    rw [hSA.exceptionSyndrome_run]
    simp only [Undef.run, hMG1.ModelGen_run_ExceptionRecord,
      hMG0.ModelGen_run_PASpace] at hrec hsp hpa
    simp only [syndrome, s1, s2, s3, hrec, hsp, fpRecord]
    erw [hpa]
  have bits : __UNKNOWN_bits 3 s3 = .ok unknown s4 := (unknownBits_run 3 s3).trans hunknown
  have cfg4 : ReadyBtiStep.ExecutionConfig s4.regs := cfg
  have prefixRun : trapPrefix accumulated s =
      .ok (trapSyndrome (fpRecord rec sp pa) unknown accumulated) s4 := by
    simp only [trapPrefix, bind, EStateM.bind, record, bits, pure, EStateM.pure]
  have model := congrFun (trap_decomp is_ase accumulated) s
  rw [model]
  simp only [EStateM.bind, prefixRun]
  have tail := trapTail_run (trapSyndrome (fpRecord rec sp pa) unknown accumulated) s4 cfg4
  rw [tail]
  have t1 : bumpState 721 s = s1 := rfl
  have t2 : bumpState 137 s1 = s2 := rfl
  have t3 : bumpState 6 s2 = s3 := rfl
  have t4 : bumpState 6 s3 = s4 := rfl
  simp only [trapProgram, Prog.run, bind, EStateM.bind, occLabel_run, t1, hrec, t2, hsp, t3, hpa,
    t4, hunknown]

private theorem trappingSupported_run (s : State) :
    __IMPDEF_boolean "Support trapping of floating-point exceptions" s = .ok true s := rfl

private theorem takeFP_result
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    (except : FPExc) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ∃ e t, signal except s = .error e t ∧ (takeFP except).run s = .error e t := by
  let t := bumpState 6 s
  let u := bumpState 8 t
  have tEq : bumpState 6 s = t := rfl
  have uEq : bumpState 8 t = u := rfl
  obtain ⟨accumulated, haccumulated⟩ :=
    hDraw.undef_pure (.bits 8) (by trivial) (nextLabel 6 s) t
  obtain ⟨ase, hase⟩ := hDraw.undef_pure .bool (by trivial) (nextLabel 8 t) u
  have accRead : GetAccumulatedFPExceptions () s = .ok accumulated t :=
    (unknownBits_run 8 s).trans haccumulated
  have aseRead : IsASEInstruction () t = .ok ase u := by
    have read : undefined_bool_at (nextLabel 8 t) () u = .ok ase u := hase
    simp only [IsASEInstruction, __UNKNOWN_boolean, bind, EStateM.bind, occLabel_run, uEq, read]
  have a32 : UsingAArch32 () t = .ok false t :=
    hEod.usingAArch32_run t cfg.aarch64 cfg.aa64el0
  let updated := BitVec.update accumulated (cumulativeBit except) (Bit 1#1)
  have fixed : signal except s = AArch64_FPTrappedException ase updated u := by
    simp only [signal, bind, EStateM.bind, accRead, trappingSupported_run, a32,
      Bool.false_eq_true, ↓reduceIte, aseRead, updated]
  have program : (takeFP except).run s = (trapProgram updated).run u := by
    simp only [takeFP, Prog.run, bind, EStateM.bind, occLabel_run, tEq, haccumulated, uEq, updated]
  obtain ⟨e, out, h⟩ := fpTrap_err ase updated u
  exact ⟨e, out, fixed.trans h, program.trans ((trapProgram_run ase updated u cfg).symm.trans h)⟩

private theorem takeFP_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    (except : FPExc) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (k : Prog) :
    EStateM.bind (signal except) (fun _ => k.run) s = (takeFP except).run s := by
  obtain ⟨e, t, h1, h2⟩ := takeFP_result except s cfg
  simp [EStateM.bind, h1, h2]

private theorem setFlag_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    (except : FPExc) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (k : Prog) :
    EStateM.bind (stickyModel except) (fun _ => k.run) s = (setFlag except k).run s := by
  simp only [stickyModel, hEod.usingAArch32_run s cfg.aarch64 cfg.aa64el0,
    bind, EStateM.bind, Bool.false_eq_true, ↓reduceIte, PreSail.readReg_apply,
    PreSail.writeReg_apply, setFlag, Prog.run, setCumulative]
  rfl

theorem trapEnabled_bit (fpcr : BitVec 64) (except : FPExc) :
    trapEnabled except fpcr = fpcr.getLsbD (cumulativeBit except + 8) := by
  have index : Sail.Int.toNatChecked ((cumulativeBit except : Int) + 8) =
      cumulativeBit except + 8 := by cases except <;> rfl
  have inRange : cumulativeBit except + 8 < 64 := by cases except <;> decide
  unfold trapEnabled
  rw [index, IsaWitness.ModelIface.Decode.singletonAccess _ _ inRange]
  cases h : fpcr.getLsbD (cumulativeBit except + 8) <;> rfl

private theorem processModel_eq (except : FPExc) (fpcr : BitVec 64) :
    FPProcessException except fpcr = processModel except fpcr := by
  cases except <;> funext s <;>
    simp only [FPProcessException, processModel, shouldTrap, signal, stickyModel, cumulativeBit,
      trapEnabled, SetAccumulatedFPExceptions, bind, EStateM.bind, occLabel_run] <;> rfl

private theorem smClear (r : Regs) : (r.PSTATE.SM == 0#1) = !(r.PSTATE.SM == 1#1) := by
  have h : r.PSTATE.SM.toNat < 2 := r.PSTATE.SM.isLt
  have eq : r.PSTATE.SM.toNat = 0 ∨ r.PSTATE.SM.toNat = 1 := by omega
  rcases eq with h | h
  · rw [show r.PSTATE.SM = 0#1 from BitVec.eq_of_toNat_eq h]; rfl
  · rw [show r.PSTATE.SM = 1#1 from BitVec.eq_of_toNat_eq h]; rfl

private theorem exceptionGate_run [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  (except : FPExc) (fpcr : BitVec 64) (s : State)
    (sig flag : Prog) :
    (exceptionGate except fpcr sig flag).run s =
      (if (exceptionPlan except fpcr s.regs).1 then sig else flag).run
        (BtiStep.bumpsState (exceptionPlan except fpcr s.regs).2 s) := by
  cases en : trapEnabled except fpcr
  · simp [exceptionGate, exceptionPlan, en, BtiStep.bumpsState]
  · cases stream : streaming s.regs <;>
      simp [exceptionGate, exceptionPlan, en, stream, testRegs_run, askFullA64_run,
        BtiStep.bumpsState]

private theorem shouldTrap_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    (except : FPExc) (fpcr : BitVec 64) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    shouldTrap except fpcr s = .ok (exceptionPlan except fpcr s.regs).1
      (BtiStep.bumpsState (exceptionPlan except fpcr s.regs).2 s) := by
  have full := fullA64Model_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  have sme : HaveSME () s = .ok (featureAt s.regs .FEAT_SME) s := feature_run .FEAT_SME s
  cases en : trapEnabled except fpcr <;> cases hs : featureAt s.regs .FEAT_SME <;>
    cases hm : s.regs.PSTATE.SM == 1#1 <;>
    simp [shouldTrap, exceptionPlan, streaming, en, hs, hm, sme, full, smClear, bind, EStateM.bind,
      PreSail.readReg_apply, pure, EStateM.pure, BtiStep.bumpsState]

theorem processException_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    (except : FPExc) (fpcr : BitVec 64) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (k : Prog) :
    EStateM.bind (FPProcessException except fpcr) (fun _ => k.run) s =
      (processException except fpcr k).run s := by
  let t := bumpState 890 s
  have bt : bumpState 890 s = t := rfl
  have tCfg : ReadyBtiStep.ExecutionConfig t.regs := cfg
  let plan := exceptionPlan except fpcr t.regs
  let u := BtiStep.bumpsState plan.2 t
  have hu : u.regs = t.regs := bumpsState_regs _ _
  have uCfg : ReadyBtiStep.ExecutionConfig u.regs := by rwa [hu]
  have test : shouldTrap except fpcr t = .ok plan.1 u := shouldTrap_run except fpcr t tCfg
  have gate : (exceptionGate except fpcr (takeFP except) (setFlag except k)).run t =
      (if plan.1 then takeFP except else setFlag except k).run u :=
    exceptionGate_run except fpcr t _ _
  obtain ⟨b, hb⟩ := hDraw.undef_pure .bool (by trivial) (nextLabel 890 s) t
  simp only [Undef.run] at hb
  rw [processModel_eq]
  simp only [processModel, bind, EStateM.bind, occLabel_run, bt, hb, test,
    processException, Prog.run, gate]
  cases h : plan.1
  · exact setFlag_run except u uCfg k
  · exact takeFP_run except u uCfg k

theorem processException_config
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    (except : FPExc) (fpcr : BitVec 64) (s t : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (out : FPProcessException except fpcr s = .ok () t) :
    ReadyBtiStep.ExecutionConfig t.regs := by
  let pre := bumpState 890 s
  have preEq : bumpState 890 s = pre := rfl
  have preCfg : ReadyBtiStep.ExecutionConfig pre.regs := cfg
  obtain ⟨b, hb⟩ := hDraw.undef_pure .bool (by trivial) (nextLabel 890 s) pre
  simp only [Undef.run] at hb
  rw [processModel_eq] at out
  simp only [processModel, Bind.bind, EStateM.bind, occLabel_run, preEq, hb] at out
  let plan := exceptionPlan except fpcr pre.regs
  let mid := BtiStep.bumpsState plan.2 pre
  have test : shouldTrap except fpcr pre = .ok plan.1 mid := shouldTrap_run except fpcr pre preCfg
  have regs : mid.regs = pre.regs := bumpsState_regs _ _
  have ready : ReadyBtiStep.ExecutionConfig mid.regs := by rwa [regs]
  rw [test] at out
  cases h : plan.1
  · simp only [h, Bool.false_eq_true, ↓reduceIte, stickyModel, Bind.bind, EStateM.bind,
      hEod.usingAArch32_run mid ready.aarch64 ready.aa64el0, PreSail.readReg_apply,
      PreSail.writeReg_apply, EStateM.Result.ok.injEq, true_and] at out
    subst t
    exact ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  · obtain ⟨er, u, herr, _⟩ := takeFP_result except mid ready
    simp [h, herr] at out

end IsaWitness.ModelIface.Decode.FormsStep.FpException
