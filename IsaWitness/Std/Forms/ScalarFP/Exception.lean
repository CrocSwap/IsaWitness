/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Exception.Defs
import all IsaWitness.Std.Forms.ScalarFP.Exception.Defs
public import IsaWitness.Std.Kit.ScalarFP.EffectBounds
public import IsaWitness.Std.Forms.ScalarFP.Control
public import IsaWitness.Std.Base.Decode.Binding
import IsaWitness.Std.Model.ModelGenRun

@[expose] public section

/-! The scalar FP exception-entry branch and cumulative FPSR writes. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.ScalarFP

private theorem trapTail_run (record : ExceptionRecord) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    trapTail record s = (enter record).run s := by
  let t := BtiStep.bumpsState (el2Sites s.regs) s
  have hr : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have eq : EL2Enabled () s = .ok (el2At s.regs) t :=
    el2Query_run s cfg.noAArch32Above cfg.aa64el0
  have pc := thisInstrAddr_run t
  have elConst : ((0 : Nat) >b (BitVec.toNat EL1)) = false := rfl
  have outcome (el : BitVec 2) :
      (take el record).run t = AArch64_TakeException el record t.regs._PC 0 t := by
    obtain ⟨e, out, h⟩ := (ae_take el record t.regs._PC 0).err t
    simp [take, Prog.run_call, Call.run, Exc.run, h]
  have same : BtiStep.bumpsState (el2Sites s.regs) s = t := rfl
  cases h2 : el2At s.regs <;> cases ht : hcrTge s.regs <;>
    simp only [hcrTge] at ht <;>
    simp only [trapTail, enter, askEL2_run, same, eq, h2, testRegs, Prog.run_test, hr, ht,
      bind, EStateM.bind, pc, pure, EStateM.pure, PreSail.readReg_apply, pstate_get,
      cfg.el0, elConst, BitVec.toNat_zero, Bool.false_eq_true, ↓reduceIte, outcome, hcrTge] <;> rfl

private theorem vectorTFV_run (s : State) :
    __IMPDEF_boolean "vector instructions set TFV to 1" s = .ok true s := by rfl

private theorem tfvAfterUnknown (syndrome : BitVec 25) (unknown : BitVec 3) :
    (BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access
      (Sail.BitVec.updateSubrange (BitVec.update syndrome 23 (Bit 1#1)) 10 8 unknown) 23])) = 1#1 := by
  rw [IsaWitness.Std.Decode.singletonAccess _ _ (by decide)]
  have bitOne : Bit 1#1 = 1#1 := rfl
  have tfv : (Sail.BitVec.updateSubrange
      (BitVec.update syndrome 23 (Bit 1#1)) 10 8 unknown).getLsbD 23 = true := by
    simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.update, bitOne,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_one]
    rfl
  rw [tfv]
  rfl

private theorem trap_decomp (is_ase : Bool) (accumulated : BitVec 8) :
    AArch64_FPTrappedException is_ase accumulated = EStateM.bind (trapPrefix accumulated) trapTail := by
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

private theorem unknownBits_run (n : Nat) (s : State) :
    __UNKNOWN_bits n s = (Undef.bits n).run (nextLabel 6 s) (bumpState 6 s) := by
  have width : Sail.Int.toNatChecked (n : Int) = n := by simp [Sail.Int.toNatChecked]
  simp only [__UNKNOWN_bits, bind, EStateM.bind, occLabel_run, Functor.map, EStateM.map, Undef.run]
  generalize h : Sail.Int.toNatChecked (n : Int) = w
  have same : w = n := h.symm.trans width
  clear h
  subst w
  cases undefined_bitvector_at (nextLabel 6 s) n (bumpState 6 s) <;>
    simp only [Sail.BitVec.castWidth_eq]


theorem trapProgram_run (is_ase : Bool) (accumulated : BitVec 8) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    AArch64_FPTrappedException is_ase accumulated s = (trapProgram accumulated).run s := by
  let s1 := bumpState 721 s
  let s2 := bumpState 137 s1
  let s3 := bumpState 6 s2
  let s4 := bumpState 6 s3
  have h1 := undef_pure (.model .«ExceptionRecord») (by intro l state; exact ⟨_, rfl⟩) (nextLabel 721 s) s1
  have h2 := undef_pure (.model .«PASpace») (by intro l state; exact ⟨_, rfl⟩) (nextLabel 137 s1) s2
  have h3 := undef_pure (.bits 56) (by trivial) (nextLabel 6 s2) s3
  have h4 := undef_pure (.bits 3) (by trivial) (nextLabel 6 s3) s4
  obtain ⟨rec, hrec⟩ := h1
  obtain ⟨sp, hsp⟩ := h2
  obtain ⟨pa, hpa⟩ := h3
  obtain ⟨unknown, hunknown⟩ := h4
  have record : ExceptionSyndrome .Exception_FPTrappedException s = .ok (fpRecord rec sp pa) s3 := by
    rw [exceptionSyndrome_run]
    simp only [Undef.run, ModelGen.run_ExceptionRecord, ModelGen.run_PASpace] at hrec hsp hpa
    simp only [syndrome, s1, s2, s3, hrec, hsp, fpRecord]
    erw [hpa]
  have bits : __UNKNOWN_bits 3 s3 = .ok unknown s4 := (unknownBits_run 3 s3).trans hunknown
  have cfg4 : ReadyBtiStep.ExecutionConfig s4.regs := cfg
  have prefixRun : trapPrefix accumulated s = .ok (trapSyndrome (fpRecord rec sp pa) unknown accumulated) s4 := by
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
  simp only [trapProgram, Prog.run_choose, t1, hrec, t2, hsp, t3, hpa, t4, hunknown]


theorem setCumulative_frames (except : FPExc) :
    Footprint.Frames [.field .FPSR] (setCumulative except) := by
  intro r
  rfl

def setFlag (except : FPExc) (k : Prog) : Prog :=
  .setRegs (fun _ => setCumulative except) [.field .FPSR] (fun _ => setCumulative_frames except) k

def processException (except : FPExc) (fpcr : BitVec 64) (k : Prog) : Prog :=
  .bump 890 (exceptionGate except fpcr (takeFP except) (setFlag except k))

theorem processException_reads {ls : List Loc}
    (access : ∀ l ∈ accessReads, l ∈ ls) (fpsr : Loc.field .FPSR ∈ ls)
    (except : FPExc) (fpcr : BitVec 64) {k : Prog} (tail : k.Reads ls) :
    (processException except fpcr k).Reads ls := by
  have pc : Loc.field ._PC ∈ ls := access _ (by decide : Loc.field ._PC ∈ accessReads)
  have entered (record : ExceptionRecord) (el : BitVec 2) : (take el record).Reads ls := by
    refine .call (fun s s' h => ?_) (fun _ => .done)
    rw [agree_PC h pc]
  have invoke (record : ExceptionRecord) : (enter record).Reads ls := by
    apply askEL2_reads access
    intro enabled
    cases enabled
    · exact entered _ _
    · exact testRegs_reads (by simd_reads access) (entered _ _) (entered _ _)
  have trap (accumulated : BitVec 8) : (trapProgram accumulated).Reads ls :=
    .choose (fun _ => .choose (fun _ => .choose (fun _ => .choose (fun _ => invoke _))))
  have signal : (takeFP except).Reads ls := .choose (fun _ => .bump (trap _))
  have sticky : (setFlag except k).Reads ls := by
    refine .setRegs (fun _ _ r r' _ agree => ?_) tail
    have same : r.FPSR = r'.FPSR := by
      have output := congrArg (fun regs : Regs => regs.FPSR) (agree _ fpsr)
      exact output
    intro l membership
    simp only [List.mem_singleton] at membership
    subst l
    simp only [Loc.copy, setCumulative, same]
  apply Prog.Reads.bump
  unfold exceptionGate
  cases h : trapEnabled except fpcr
  · exact sticky
  · refine testRegs_reads (by simd_reads access) (askFullA64_reads access (fun full => ?_)) signal
    cases full
    · exact sticky
    · exact signal

theorem processException_effects {ws : List Loc} {cs : List CallKind} {ks : List Nat}
    (fpsr : Loc.field .FPSR ∈ ws) (takeKind : CallKind.takeException ∈ cs)
    (unknown : 6 ∈ ks) (space : 137 ∈ ks) (record : 721 ∈ ks)
    (except : FPExc) (fpcr : BitVec 64) {k : Prog} (tail : ProgramEffects ws cs ks k) :
    ProgramEffects ws cs ks (processException except fpcr k) := by
  have takeEffects (el : BitVec 2) (rec : ExceptionRecord) : ProgramEffects ws cs ks (take el rec) :=
    .call (fun _ => takeKind) (fun _ => .done)
  have enterEffects (rec : ExceptionRecord) : ProgramEffects ws cs ks (enter rec) := by
    apply ProgramEffects.askEL2
    intro enabled
    cases enabled
    · exact takeEffects _ _
    · exact .test (takeEffects _ _) (takeEffects _ _)
  have trap (accumulated : BitVec 8) : ProgramEffects ws cs ks (trapProgram accumulated) :=
    .choose record (fun _ => .choose space (fun _ =>
      .choose unknown (fun _ => .choose unknown (fun _ => enterEffects _))))
  have signal : ProgramEffects ws cs ks (takeFP except) :=
    .choose unknown (fun _ => .bump (trap _))
  have sticky : ProgramEffects ws cs ks (setFlag except k) :=
    .setRegs (by intro l h; simpa using (List.mem_singleton.mp h).symm ▸ fpsr) tail
  apply ProgramEffects.bump
  unfold exceptionGate
  cases h : trapEnabled except fpcr
  · exact sticky
  · refine .test (ProgramEffects.askFullA64 fun full => ?_) signal
    cases full
    · exact sticky
    · exact signal

private theorem trappingSupported_run (s : State) :
    __IMPDEF_boolean "Support trapping of floating-point exceptions" s = .ok true s := by rfl


private theorem fpTrap_alwaysErr (is_ase : Bool) (accumulated : BitVec 8) :
    AlwaysErr (AArch64_FPTrappedException is_ase accumulated) := by
  delta AArch64_FPTrappedException
  ae_auto [ae_take]

private theorem takeFP_result (except : FPExc) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ∃ e t, signal except s = .error e t ∧ (takeFP except).run s = .error e t := by
  let t := bumpState 6 s
  let u := bumpState 8 t
  have tEq : bumpState 6 s = t := rfl
  have uEq : bumpState 8 t = u := rfl
  obtain ⟨accumulated, haccumulated⟩ := undef_pure (.bits 8) (by trivial) (nextLabel 6 s) t
  obtain ⟨ase, hase⟩ := undef_pure .bool (by trivial) (nextLabel 8 t) u
  have accRead : GetAccumulatedFPExceptions () s = .ok accumulated t :=
    (unknownBits_run 8 s).trans haccumulated
  have aseRead : IsASEInstruction () t = .ok ase u := by
    have read : undefined_bool_at (nextLabel 8 t) () u = .ok ase u := hase
    simp only [IsASEInstruction, __UNKNOWN_boolean, bind, EStateM.bind, occLabel_run, uEq, read]
  have a32 : UsingAArch32 () t = .ok false t :=
    usingAArch32_run t cfg.aarch64 cfg.aa64el0
  let updated := BitVec.update accumulated (cumulativeBit except) (Bit 1#1)
  have fixed : signal except s = AArch64_FPTrappedException ase updated u := by
    simp only [signal, bind, EStateM.bind, accRead, trappingSupported_run, a32,
      Bool.false_eq_true, ↓reduceIte, aseRead, updated]
  have program : (takeFP except).run s = (trapProgram updated).run u := by
    simp only [takeFP, Prog.run_choose, tEq, haccumulated, Prog.run_bump, uEq, updated]
  obtain ⟨e, out, h⟩ := (fpTrap_alwaysErr ase updated).err u
  exact ⟨e, out, fixed.trans h, program.trans ((trapProgram_run ase updated u cfg).symm.trans h)⟩

private theorem takeFP_run (except : FPExc) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (k : Prog) : EStateM.bind (signal except) (fun _ => k.run) s = (takeFP except).run s := by
  obtain ⟨e, t, model, program⟩ := takeFP_result except s cfg
  simp only [EStateM.bind, model, program]

private theorem setFlag_run (except : FPExc) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (k : Prog) : EStateM.bind (stickyModel except) (fun _ => k.run) s = (setFlag except k).run s := by
  simp only [stickyModel, usingAArch32_run s cfg.aarch64 cfg.aa64el0, bind, EStateM.bind,
    Bool.false_eq_true, ↓reduceIte, PreSail.readReg_apply, PreSail.writeReg_apply,
    setFlag, Prog.run_setRegs, setCumulative]
  rfl

theorem trapEnabled_bit (fpcr : BitVec 64) (except : FPExc) :
    trapEnabled except fpcr = fpcr.getLsbD (cumulativeBit except + 8) := by
  have index : Sail.Int.toNatChecked ((cumulativeBit except : Int) + 8) = cumulativeBit except + 8 := by
    cases except <;> rfl
  have inRange : cumulativeBit except + 8 < 64 := by cases except <;> decide
  unfold trapEnabled
  rw [index, IsaWitness.Std.Decode.singletonAccess _ _ inRange]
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
  · rw [show r.PSTATE.SM = 0#1 from BitVec.eq_of_toNat_eq h]
    rfl
  · rw [show r.PSTATE.SM = 1#1 from BitVec.eq_of_toNat_eq h]
    rfl

private theorem exceptionGate_run (except : FPExc) (fpcr : BitVec 64) (s : State) (signal flag : Prog) :
    (exceptionGate except fpcr signal flag).run s =
      (if (exceptionPlan except fpcr s.regs).1 then signal else flag).run
        (BtiStep.bumpsState (exceptionPlan except fpcr s.regs).2 s) := by
  cases en : trapEnabled except fpcr
  · simp [exceptionGate, exceptionPlan, en, BtiStep.bumpsState]
  · cases stream : streaming s.regs <;>
      simp [exceptionGate, exceptionPlan, en, stream, testRegs, askFullA64_run, BtiStep.bumpsState]

private theorem shouldTrap_run (except : FPExc) (fpcr : BitVec 64) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    shouldTrap except fpcr s = .ok (exceptionPlan except fpcr s.regs).1
      (BtiStep.bumpsState (exceptionPlan except fpcr s.regs).2 s) := by
  have full := fullA64Model_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  have sme : HaveSME () s = .ok (featureAt s.regs .FEAT_SME) s := feature_run .FEAT_SME s
  cases en : trapEnabled except fpcr <;> cases hs : featureAt s.regs .FEAT_SME <;>
    cases hm : s.regs.PSTATE.SM == 1#1 <;>
    simp [shouldTrap, exceptionPlan, streaming, en, hs, hm, sme, full, smClear, bind, EStateM.bind,
      PreSail.readReg_apply, pstate_get, pure, EStateM.pure, BtiStep.bumpsState]

theorem processException_run (except : FPExc) (fpcr : BitVec 64) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (k : Prog) :
    EStateM.bind (FPProcessException except fpcr) (fun _ => k.run) s =
      (processException except fpcr k).run s := by
  let t := bumpState 890 s
  have bt : bumpState 890 s = t := rfl
  have tCfg : ReadyBtiStep.ExecutionConfig t.regs := cfg
  let plan := exceptionPlan except fpcr t.regs
  let u := BtiStep.bumpsState plan.2 t
  have hu : u.regs = t.regs := BtiStep.bumpsState_regs _ _
  have uCfg : ReadyBtiStep.ExecutionConfig u.regs := by rwa [hu]
  have test : shouldTrap except fpcr t = .ok plan.1 u := shouldTrap_run except fpcr t tCfg
  have gate : (exceptionGate except fpcr (takeFP except) (setFlag except k)).run t =
      (if plan.1 then takeFP except else setFlag except k).run u :=
    exceptionGate_run except fpcr t _ _
  obtain ⟨b, hb⟩ := undef_pure .bool (by trivial) (nextLabel 890 s) t
  simp only [Undef.run] at hb
  rw [processModel_eq]
  simp only [processModel, bind, EStateM.bind, occLabel_run, bt, hb, test,
    processException, Prog.run_bump, gate]
  cases h : plan.1
  · exact setFlag_run except u uCfg k
  · exact takeFP_run except u uCfg k

theorem processException_config (except : FPExc) (fpcr : BitVec 64) (s t : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (out : FPProcessException except fpcr s = .ok () t) :
    ReadyBtiStep.ExecutionConfig t.regs := by
  let pre := bumpState 890 s
  have preEq : bumpState 890 s = pre := rfl
  have preCfg : ReadyBtiStep.ExecutionConfig pre.regs := cfg
  obtain ⟨b, hb⟩ := undef_pure .bool (by trivial) (nextLabel 890 s) pre
  simp only [Undef.run] at hb
  rw [processModel_eq] at out
  simp only [processModel, Bind.bind, EStateM.bind, occLabel_run, preEq, hb] at out
  let plan := exceptionPlan except fpcr pre.regs
  let mid := BtiStep.bumpsState plan.2 pre
  have test : shouldTrap except fpcr pre = .ok plan.1 mid := shouldTrap_run except fpcr pre preCfg
  have regs : mid.regs = pre.regs := BtiStep.bumpsState_regs _ _
  have ready : ReadyBtiStep.ExecutionConfig mid.regs := by rwa [regs]
  rw [test] at out
  cases h : plan.1
  · simp only [h, Bool.false_eq_true, ↓reduceIte, stickyModel, Bind.bind, EStateM.bind,
      usingAArch32_run mid ready.aarch64 ready.aa64el0, PreSail.readReg_apply,
      PreSail.writeReg_apply, EStateM.Result.ok.injEq, true_and] at out
    subst t
    exact ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩
  · obtain ⟨er, u, herr, _⟩ := takeFP_result except mid ready
    simp [h, herr] at out

end IsaWitness.Std.Forms.ScalarFP
