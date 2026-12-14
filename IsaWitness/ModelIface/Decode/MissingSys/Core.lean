/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.MissingSys.Decode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run

/-!
# Step theorems for 10 of the 11 `MissingSys` System forms (D909)

Proves the `__DecodeA64 = Prog.run` step equations for `dcps1`, `dcps2`, `dcps3`, `wfet`, `wfit`,
`sys`, `sysl`, `sysp`, `mrs`, and `msr_reg`, using `MissingSys.Decode` + `ModelFacts`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192

namespace IsaWitness.ModelIface.Decode.MissingSys

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hRun : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]

/-! ## Local copies of the 10 program shapes (definitionally equal to `Missing11`) -/

def undefProg : Prog := .raise (fun _ => .Error_Undefined ())

def dcpsBody (target : BitVec 2) (bti : Bool) : Prog :=
  .test (fun s => haltedAt s.regs)
    (EodCases.eodW bti (.call (fun _ => .debug (.changeState target)) (fun _ => .done)))
    (EodCases.eodW bti undefProg)

def timedWaitProg (interrupt : Bool) (rd : BitVec 5) : Prog :=
  .peek (fun r => if hn : rd.toNat < 31 then r.gpr[rd.toNat]'hn else 0#64) fun timeout =>
    let wait : Prog :=
      .call (fun _ => .userSys (.timedWait (if interrupt then .interrupt timeout
        else .event timeout))) (fun _ => .done)
    let onHalt : Prog :=
      .choose 514 .bool (fun skip =>
        if skip then .raise (fun _ => .Error_ExceptionTaken ()) else wait)
    .test (fun s => haltedAt s.regs) onHalt wait

def sysSeq (c1 c2 : Call Unit) : Prog :=
  .call (fun _ => c1) (fun _ => .call (fun _ => c2) (fun _ => .done))

def oddPair (rt : BitVec 5) : Bool := (rt.toNat % 2 == 1) && (rt != 31#5)
def pairReg (rt : BitVec 5) : Nat := if rt.toNat == 31 then 31 else rt.toNat + 1

/-! ## Field extraction helpers -/

private theorem fld_dcps_lo (k : BitVec 5) (imm16 : BitVec 16) :
    fld (1701#11 +++ imm16 +++ k) 0 2 = k.extractLsb' 0 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show i < 5 by omega,
    ↓reduceIte, decide_eq_true hi, decide_true, Bool.true_and, Nat.zero_add]

private theorem fld_dcps_imm (k : BitVec 5) (imm16 : BitVec 16) :
    fld (1701#11 +++ imm16 +++ k) 5 16 = imm16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    show ¬(5 + i < 5) by omega, show 5 + i - 5 = i by omega, hi, ↓reduceIte,
    decide_eq_true hi, decide_true, Bool.true_and]

private theorem fld_wfx_rd (pref : BitVec 27) (rd : BitVec 5) :
    fld (pref +++ rd) 0 5 = rd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, ↓reduceIte,
    decide_eq_true hi, decide_true, Bool.true_and, Nat.zero_add]

private theorem fld_sys (pref : BitVec 13) (op1 : BitVec 3) (crn crm : BitVec 4)
    (op2 : BitVec 3) (rt : BitVec 5) :
    fld (pref +++ op1 +++ crn +++ crm +++ op2 +++ rt) 0 5 = rt ∧
    fld (pref +++ op1 +++ crn +++ crm +++ op2 +++ rt) 5 3 = op2 ∧
    fld (pref +++ op1 +++ crn +++ crm +++ op2 +++ rt) 8 4 = crm ∧
    fld (pref +++ op1 +++ crn +++ crm +++ op2 +++ rt) 12 4 = crn ∧
    fld (pref +++ op1 +++ crn +++ crm +++ op2 +++ rt) 16 3 = op1 ∧
    fld (pref +++ op1 +++ crn +++ crm +++ op2 +++ rt) 21 1 = pref.extractLsb' 2 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, ↓reduceIte,
      decide_eq_true hi, decide_true, Bool.true_and, Nat.zero_add]
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(5 + i < 5) by omega,
      show 5 + i - 5 = i by omega, hi, ↓reduceIte, decide_eq_true hi, decide_true, Bool.true_and]
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(8 + i < 5) by omega,
      show ¬(8 + i - 5 < 3) by omega, show 8 + i - 5 - 3 = i by omega, hi, ↓reduceIte,
      decide_eq_true hi, decide_true, Bool.true_and]
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(12 + i < 5) by omega,
      show ¬(12 + i - 5 < 3) by omega, show ¬(12 + i - 5 - 3 < 4) by omega,
      show 12 + i - 5 - 3 - 4 = i by omega, hi, ↓reduceIte, decide_eq_true hi, decide_true,
          Bool.true_and]
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(16 + i < 5) by omega,
      show ¬(16 + i - 5 < 3) by omega, show ¬(16 + i - 5 - 3 < 4) by omega,
      show ¬(16 + i - 5 - 3 - 4 < 4) by omega, show 16 + i - 5 - 3 - 4 - 4 = i by omega, hi,
      ↓reduceIte, decide_eq_true hi, decide_true, Bool.true_and]
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(21 + i < 5) by omega,
      show ¬(21 + i - 5 < 3) by omega, show ¬(21 + i - 5 - 3 < 4) by omega,
      show ¬(21 + i - 5 - 3 - 4 < 4) by omega, show ¬(21 + i - 5 - 3 - 4 - 4 < 3) by omega,
      show 21 + i - 5 - 3 - 4 - 4 - 3 = 2 + i by omega, ↓reduceIte, decide_eq_true hi,
      Bool.true_and]

private theorem fld_sysreg (pref : BitVec 12) (o0 : BitVec 1) (op1 : BitVec 3)
    (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) :
    fld (pref +++ o0 +++ op1 +++ crn +++ crm +++ op2 +++ rt) 0 5 = rt ∧
    fld (pref +++ o0 +++ op1 +++ crn +++ crm +++ op2 +++ rt) 5 3 = op2 ∧
    fld (pref +++ o0 +++ op1 +++ crn +++ crm +++ op2 +++ rt) 8 4 = crm ∧
    fld (pref +++ o0 +++ op1 +++ crn +++ crm +++ op2 +++ rt) 12 4 = crn ∧
    fld (pref +++ o0 +++ op1 +++ crn +++ crm +++ op2 +++ rt) 16 3 = op1 ∧
    fld (pref +++ o0 +++ op1 +++ crn +++ crm +++ op2 +++ rt) 19 1 = o0 ∧
    fld (pref +++ o0 +++ op1 +++ crn +++ crm +++ op2 +++ rt) 21 1 = pref.extractLsb' 1 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, ↓reduceIte,
      decide_eq_true hi, decide_true, Bool.true_and, Nat.zero_add]
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(5 + i < 5) by omega,
      show 5 + i - 5 = i by omega, hi, ↓reduceIte, decide_eq_true hi, decide_true, Bool.true_and]
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(8 + i < 5) by omega,
      show ¬(8 + i - 5 < 3) by omega, show 8 + i - 5 - 3 = i by omega, hi, ↓reduceIte,
      decide_eq_true hi, decide_true, Bool.true_and]
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(12 + i < 5) by omega,
      show ¬(12 + i - 5 < 3) by omega, show ¬(12 + i - 5 - 3 < 4) by omega,
      show 12 + i - 5 - 3 - 4 = i by omega, hi, ↓reduceIte, decide_eq_true hi, decide_true,
          Bool.true_and]
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(16 + i < 5) by omega,
      show ¬(16 + i - 5 < 3) by omega, show ¬(16 + i - 5 - 3 < 4) by omega,
      show ¬(16 + i - 5 - 3 - 4 < 4) by omega, show 16 + i - 5 - 3 - 4 - 4 = i by omega, hi,
      ↓reduceIte, decide_eq_true hi, decide_true, Bool.true_and]
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(19 + i < 5) by omega,
      show ¬(19 + i - 5 < 3) by omega, show ¬(19 + i - 5 - 3 < 4) by omega,
      show ¬(19 + i - 5 - 3 - 4 < 4) by omega, show ¬(19 + i - 5 - 3 - 4 - 4 < 3) by omega,
      show 19 + i - 5 - 3 - 4 - 4 - 3 = i by omega, hi, ↓reduceIte, decide_true, Bool.true_and]
  · simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      show ¬(21 + i < 5) by omega,
      show ¬(21 + i - 5 < 3) by omega, show ¬(21 + i - 5 - 3 < 4) by omega,
      show ¬(21 + i - 5 - 3 - 4 < 4) by omega, show ¬(21 + i - 5 - 3 - 4 - 4 < 3) by omega,
      show ¬(21 + i - 5 - 3 - 4 - 4 - 3 < 1) by omega,
      show 21 + i - 5 - 3 - 4 - 4 - 3 - 1 = 1 + i by omega, ↓reduceIte, decide_eq_true hi,
      Bool.true_and]

/-! ## `Dcps1`, `Dcps2`, `Dcps3` -/

private theorem dcps_finish_run (target : BitVec 2) (s : State) :
    (Prog.call (fun _ => .debug (.changeState target)) (fun _ => .done)).run s =
      DCPSInstruction target s := by
  simp only [Prog.run, Call.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, DebugOp.run]
  cases h : DCPSInstruction target s <;> rfl

private theorem dcps_body_eq (target : BitVec 2) (b : Bool) (pre : State)
    (hb : featureAt pre.regs .FEAT_BTI = b) (nrw : pre.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt pre.regs .FEAT_AA64EL0 = true) :
    (do let h ← Halted ()
        if !h then do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
        else do __ArmCertEndOfDecode (); DCPSInstruction target : SailM Unit) pre =
      (dcpsBody target b).run pre := by
  cases hh : haltedAt pre.regs
  · simp only [bind, EStateM.bind, hEnd.halted_run, hh, Bool.not_false, ↓reduceIte, dcpsBody,
      Prog.run, get, getThe, MonadStateOf.get, EStateM.get, Bool.false_eq_true]
    exact hEod.eod_bind b (sailThrow (.Error_Undefined ())) undefProg pre hb nrw aa64 rfl
  · simp only [bind, EStateM.bind, hEnd.halted_run, hh, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, dcpsBody, Prog.run, get, getThe, MonadStateOf.get, EStateM.get]
    exact hEod.eod_bind b (DCPSInstruction target) _ pre hb nrw aa64
      (dcps_finish_run target pre).symm

theorem step_dcps1 {real : Type} [Sail.SailReal real] (imm16 : BitVec 16) (pc : Int) (s : State)
    (b : Bool) (ready : UserReady .dcps1_aarch64_instrs_system_exceptions_debug_exception s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (1701#11 +++ imm16 +++ 1#5) &&& 0xFFE0001F#32 = 0xD4A00001#32) :
    (__DecodeA64 (real := real) pc (1701#11 +++ imm16 +++ 1#5) : SailM Unit) s =
      (BtiStep.decodePrefix 192 [] (dcpsBody 1#2 b)).run s := by
  rw [decode_dcps1 pc _ s hmask ready.seeLt, fld_dcps_lo, fld_dcps_imm]
  change decode_dcps1_aarch64_instrs_system_exceptions_debug_exception 1#2 imm16
    { s with regs := Register.SEE.set 192 s.regs } = _
  unfold decode_dcps1_aarch64_instrs_system_exceptions_debug_exception
    execute_aarch64_instrs_system_exceptions_debug_exception
  exact dcps_body_eq 1#2 b { s with regs := Register.SEE.set 192 s.regs } hb ready.aarch64
    ready.aa64el0

theorem step_dcps2 {real : Type} [Sail.SailReal real] (imm16 : BitVec 16) (pc : Int) (s : State)
    (b : Bool) (ready : UserReady .dcps2_aarch64_instrs_system_exceptions_debug_exception s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (1701#11 +++ imm16 +++ 2#5) &&& 0xFFE0001F#32 = 0xD4A00002#32) :
    (__DecodeA64 (real := real) pc (1701#11 +++ imm16 +++ 2#5) : SailM Unit) s =
      (BtiStep.decodePrefix 193 [] (dcpsBody 2#2 b)).run s := by
  rw [decode_dcps2 pc _ s hmask ready.seeLt, fld_dcps_lo, fld_dcps_imm]
  change decode_dcps2_aarch64_instrs_system_exceptions_debug_exception 2#2 imm16
    { s with regs := Register.SEE.set 193 s.regs } = _
  unfold decode_dcps2_aarch64_instrs_system_exceptions_debug_exception
    execute_aarch64_instrs_system_exceptions_debug_exception
  exact dcps_body_eq 2#2 b { s with regs := Register.SEE.set 193 s.regs } hb ready.aarch64
    ready.aa64el0

theorem step_dcps3 {real : Type} [Sail.SailReal real] (imm16 : BitVec 16) (pc : Int) (s : State)
    (b : Bool) (ready : UserReady .dcps3_aarch64_instrs_system_exceptions_debug_exception s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (1701#11 +++ imm16 +++ 3#5) &&& 0xFFE0001F#32 = 0xD4A00003#32) :
    (__DecodeA64 (real := real) pc (1701#11 +++ imm16 +++ 3#5) : SailM Unit) s =
      (BtiStep.decodePrefix 194 [] (dcpsBody 3#2 b)).run s := by
  rw [decode_dcps3 pc _ s hmask ready.seeLt, fld_dcps_lo, fld_dcps_imm]
  change decode_dcps3_aarch64_instrs_system_exceptions_debug_exception 3#2 imm16
    { s with regs := Register.SEE.set 194 s.regs } = _
  unfold decode_dcps3_aarch64_instrs_system_exceptions_debug_exception
    execute_aarch64_instrs_system_exceptions_debug_exception
  exact dcps_body_eq 3#2 b { s with regs := Register.SEE.set 194 s.regs } hb ready.aarch64
    ready.aa64el0

/-! ## `Wfet`, `Wfit` -/

private theorem readTimeout (rd : BitVec 5) (s : State) :
    X_read (rd.toNat : Int) 64 s =
      .ok (if hn : rd.toNat < 31 then s.regs.gpr[rd.toNat]'hn else 0#64) s := by
  rw [hGpr.x_read64_total_spec rd.toNat s (by have := rd.isLt; omega)]
  by_cases hn : rd.toNat < 31
  · have hne : rd.toNat ≠ 31 := by omega
    simp only [hn, hne, ↓reduceDIte, ↓reduceIte, getElem?_pos, Option.getD_some]
  · have heq : rd.toNat = 31 := by have := rd.isLt; omega
    rw [dif_neg hn, if_pos heq]

private theorem timedWait_run (interrupt : Bool) (rd : BitVec 5) (s : State) :
    (timedWaitProg interrupt rd).run s =
      (if interrupt then execute_aarch64_instrs_system_sysinstwithreg_wfit rd.toNat
       else execute_aarch64_instrs_system_sysinstwithreg_wfet rd.toNat) s := by
  have hwait (timeout : BitVec 64) (t : State) :
      (Prog.call (fun _ => .userSys (.timedWait (if interrupt then .interrupt timeout
        else .event timeout))) (fun _ => .done)).run t =
        (if interrupt then Hint_WFI timeout.toNat .WFxType_WFIT
         else Hint_WFE timeout.toNat .WFxType_WFET) t := by
    cases interrupt <;>
      simp only [Prog.run, Call.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
          EStateM.get, pure, EStateM.pure, UserSysOp.run, Bool.false_eq_true,
        ↓reduceIte]
    · cases h : Hint_WFE timeout.toNat .WFxType_WFET t <;> rfl
    · cases h : Hint_WFI timeout.toNat .WFxType_WFIT t <;> rfl
  have hhalt (timeout : BitVec 64) (t : State) :
      (Prog.choose 514 .bool fun skip =>
        if skip then .raise (fun _ => .Error_ExceptionTaken ())
        else .call (fun _ => .userSys (.timedWait (if interrupt then .interrupt timeout
          else .event timeout))) (fun _ => .done)).run t =
      EStateM.bind (ConstrainUnpredictableBool .Unpredictable_WFxTDEBUG)
        (fun skip => if skip then
          (EndOfInstruction () >>= fun _ =>
            if interrupt then Hint_WFI timeout.toNat .WFxType_WFIT
            else Hint_WFE timeout.toNat .WFxType_WFET)
          else (if interrupt then Hint_WFI timeout.toNat .WFxType_WFIT
            else Hint_WFE timeout.toNat .WFxType_WFET)) t := by
    simp only [Prog.run, ConstrainUnpredictableBool, bind, EStateM.bind, get, getThe,
        MonadStateOf.get, EStateM.get, Undef.run, hRun.occLabel_run, bind,
      EStateM.bind]
    cases undefined_bool_at (nextLabel 514 t) () (bumpState 514 t) with
    | error e u => rfl
    | ok skip u =>
      cases skip
      · exact hwait timeout u
      · rfl
  cases interrupt <;> cases hh : haltedAt s.regs <;>
    simp only [timedWaitProg, Prog.run, get, getThe, MonadStateOf.get, EStateM.get,
      execute_aarch64_instrs_system_sysinstwithreg_wfit,
      execute_aarch64_instrs_system_sysinstwithreg_wfet, readTimeout, hEnd.halted_run, bind,
      EStateM.bind, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, hh]
  · exact hwait _ _
  · exact hhalt _ _
  · exact hwait _ _
  · exact hhalt _ _

theorem step_wfet {real : Type} [Sail.SailReal real] (rd : BitVec 5) (pc : Int) (s : State)
    (b : Bool) (ready : UserReady .wfet_aarch64_instrs_system_sysinstwithreg_wfet s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (111679616#27 +++ rd) &&& 0xFFFFFFE0#32 = 0xD5031000#32) :
    (__DecodeA64 (real := real) pc (111679616#27 +++ rd) : SailM Unit) s =
      (BtiStep.decodePrefix 1028 [] (.test (fun s => featureAt s.regs .FEAT_WFxT)
        (EodCases.eodW b (timedWaitProg false rd)) (EodCases.eodW b undefProg))).run s := by
  rw [decode_wfet pc _ s hmask ready.seeLt, fld_wfx_rd]
  let pre : State := { s with regs := Register.SEE.set 1028 s.regs }
  change decode_wfet_aarch64_instrs_system_sysinstwithreg_wfet rd pre =
    (Prog.test (fun s => featureAt s.regs .FEAT_WFxT) (EodCases.eodW b (timedWaitProg false rd))
      (EodCases.eodW b undefProg)).run pre
  cases hf : featureAt pre.regs .FEAT_WFxT
  · simp only [decode_wfet_aarch64_instrs_system_sysinstwithreg_wfet, HaveFeatWFxT,
      hEnd.feature_run,
      hf, bind, EStateM.bind, Bool.not_false, ↓reduceIte, BtiStep.decodePrefix, BtiStep.bumps,
          List.foldr,
      Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, set,
          MonadStateOf.set, EStateM.set, Bool.false_eq_true]
    exact hEod.eod_bind b (sailThrow (.Error_Undefined ())) undefProg pre hb ready.aarch64
      ready.aa64el0 rfl
  · simp only [decode_wfet_aarch64_instrs_system_sysinstwithreg_wfet, HaveFeatWFxT,
      hEnd.feature_run,
      hf, bind, EStateM.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BtiStep.decodePrefix,
      BtiStep.bumps, List.foldr, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
          EStateM.get, set, MonadStateOf.set, EStateM.set]
    exact hEod.eod_bind b (execute_aarch64_instrs_system_sysinstwithreg_wfet rd.toNat)
      (timedWaitProg false rd) pre hb ready.aarch64 ready.aa64el0
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using (timedWait_run false rd pre).symm)

theorem step_wfit {real : Type} [Sail.SailReal real] (rd : BitVec 5) (pc : Int) (s : State)
    (b : Bool) (ready : UserReady .wfit_aarch64_instrs_system_sysinstwithreg_wfit s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (111679617#27 +++ rd) &&& 0xFFFFFFE0#32 = 0xD5031020#32) :
    (__DecodeA64 (real := real) pc (111679617#27 +++ rd) : SailM Unit) s =
      (BtiStep.decodePrefix 1029 [] (.test (fun s => featureAt s.regs .FEAT_WFxT)
        (EodCases.eodW b (timedWaitProg true rd)) (EodCases.eodW b undefProg))).run s := by
  rw [decode_wfit pc _ s hmask ready.seeLt, fld_wfx_rd]
  let pre : State := { s with regs := Register.SEE.set 1029 s.regs }
  change decode_wfit_aarch64_instrs_system_sysinstwithreg_wfit rd pre =
    (Prog.test (fun s => featureAt s.regs .FEAT_WFxT) (EodCases.eodW b (timedWaitProg true rd))
      (EodCases.eodW b undefProg)).run pre
  cases hf : featureAt pre.regs .FEAT_WFxT
  · simp only [decode_wfit_aarch64_instrs_system_sysinstwithreg_wfit, HaveFeatWFxT,
      hEnd.feature_run,
      hf, bind, EStateM.bind, Bool.not_false, ↓reduceIte, BtiStep.decodePrefix, BtiStep.bumps,
          List.foldr,
      Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, set,
          MonadStateOf.set, EStateM.set, Bool.false_eq_true]
    exact hEod.eod_bind b (sailThrow (.Error_Undefined ())) undefProg pre hb ready.aarch64
      ready.aa64el0 rfl
  · simp only [decode_wfit_aarch64_instrs_system_sysinstwithreg_wfit, HaveFeatWFxT,
      hEnd.feature_run,
      hf, bind, EStateM.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BtiStep.decodePrefix,
      BtiStep.bumps, List.foldr, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
          EStateM.get, set, MonadStateOf.set, EStateM.set]
    exact hEod.eod_bind b (execute_aarch64_instrs_system_sysinstwithreg_wfit rd.toNat)
      (timedWaitProg true rd) pre hb ready.aarch64 ready.aa64el0
      (by simpa only [↓reduceIte] using (timedWait_run true rd pre).symm)

/-! ## `Sys`, `Sysl`, `Sysp`, `Mrs`, `Msr` -/

private theorem sysSeq_run (c1 c2 : Call Unit) (s : State) :
    (sysSeq c1 c2).run s = EStateM.bind c1.run (fun _ => c2.run) s := by
  simp only [sysSeq, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    pure, EStateM.pure]
  cases h1 : c1.run s with
  | error e t => simp [h1]
  | ok _ t => cases h2 : c2.run t <;> simp [h1, h2]

theorem step_sys {real : Type} [Sail.SailReal real] (op1 : BitVec 3) (crn crm : BitVec 4)
    (op2 : BitVec 3) (rt : BitVec 5) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .sys_aarch64_instrs_system_sysops s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (6817#13 +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFF80000#32 = 0xD5080000#32) :
(__DecodeA64 (real := real) pc (6817#13 +++ op1 +++ crn +++ crm +++ op2 +++ rt) : SailM Unit) s =
      (BtiStep.decodePrefix 1004 [] (EodCases.eodW b (sysSeq
        (.sys (.accessCheck 1#2 op1 crn crm op2 rt 0#1))
        (.sys (.instr 1 op1.toNat crn.toNat crm.toNat op2.toNat rt.toNat))))).run s := by
  have ⟨h0, h1, h2, h3, h4, h5⟩ := fld_sys 6817#13 op1 crn crm op2 rt
  rw [decode_sys pc _ s hmask ready.seeLt, h0, h1, h2, h3, h4, h5]
  let pre : State := { s with regs := Register.SEE.set 1004 s.regs }
  change decode_sys_aarch64_instrs_system_sysops rt op2 crm crn op1 0#1 pre = _
  unfold decode_sys_aarch64_instrs_system_sysops execute_aarch64_instrs_system_sysops
  refine hEod.eod_bind b _ _ pre hb ready.aarch64 ready.aa64el0 ?_
  rw [sysSeq_run]; rfl

theorem step_sysl {real : Type} [Sail.SailReal real] (op1 : BitVec 3) (crn crm : BitVec 4)
    (op2 : BitVec 3) (rt : BitVec 5) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .sysl_aarch64_instrs_system_sysops s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (6821#13 +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFF80000#32 = 0xD5280000#32) :
(__DecodeA64 (real := real) pc (6821#13 +++ op1 +++ crn +++ crm +++ op2 +++ rt) : SailM Unit) s =
      (BtiStep.decodePrefix 1005 [] (EodCases.eodW b (sysSeq
        (.sys (.accessCheck 1#2 op1 crn crm op2 rt 1#1))
        (.sys (.instrR 1 op1.toNat crn.toNat crm.toNat op2.toNat rt.toNat))))).run s := by
  have ⟨h0, h1, h2, h3, h4, h5⟩ := fld_sys 6821#13 op1 crn crm op2 rt
  rw [decode_sysl pc _ s hmask ready.seeLt, h0, h1, h2, h3, h4, h5]
  let pre : State := { s with regs := Register.SEE.set 1005 s.regs }
  change decode_sysl_aarch64_instrs_system_sysops rt op2 crm crn op1 1#1 pre = _
  unfold decode_sysl_aarch64_instrs_system_sysops execute_aarch64_instrs_system_sysops
  refine hEod.eod_bind b _ _ pre hb ready.aarch64 ready.aa64el0 ?_
  rw [sysSeq_run]; rfl

private theorem oddPair_eq (rt : BitVec 5) :
    (BitVec.setWidth 1 (BitVec.join1 [BitVec.access rt 0]) == 1#1 && rt != 31#5) = oddPair rt := by
  revert rt; decide

private theorem toNatChecked_nat (n : Nat) : Sail.Int.toNatChecked (n : Int) = n := by
  simp [Sail.Int.toNatChecked]

private theorem pairReg_nat (rt : BitVec 5) :
    Sail.Int.toNatChecked (if ((rt.toNat : Int) == 31) = true then 31 else (rt.toNat : Int) + 1) =
      pairReg rt := by
  revert rt; decide

theorem step_sysp {real : Type} [Sail.SailReal real] (op1 : BitVec 3) (crn crm : BitVec 4)
    (op2 : BitVec 3) (rt : BitVec 5) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .sysp_aarch64_instrs_system_sysops_128 s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (6825#13 +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFF80000#32 = 0xD5480000#32) :
(__DecodeA64 (real := real) pc (6825#13 +++ op1 +++ crn +++ crm +++ op2 +++ rt) : SailM Unit) s =
      (BtiStep.decodePrefix 1006 [] (.test (fun s => featureAt s.regs .FEAT_SYSINSTR128)
        (EodCases.eodW b (if oddPair rt then undefProg else
          sysSeq (.sys (.accessCheck 1#2 op1 crn crm op2 rt 0#1))
            (.sys (.instr128 1 op1.toNat crn.toNat crm.toNat op2.toNat rt.toNat (pairReg rt)))))
        (EodCases.eodW b undefProg))).run s := by
  have ⟨h0, h1, h2, h3, h4, h5⟩ := fld_sys 6825#13 op1 crn crm op2 rt
  rw [decode_sysp pc _ s hmask ready.seeLt, h0, h1, h2, h3, h4, h5]
  let pre : State := { s with regs := Register.SEE.set 1006 s.regs }
  change decode_sysp_aarch64_instrs_system_sysops_128 rt op2 crm crn op1 0#1 pre =
    (Prog.test (fun s => featureAt s.regs .FEAT_SYSINSTR128)
      (EodCases.eodW b (if oddPair rt then undefProg else
        sysSeq (.sys (.accessCheck 1#2 op1 crn crm op2 rt 0#1))
          (.sys (.instr128 1 op1.toNat crn.toNat crm.toNat op2.toNat rt.toNat (pairReg rt)))))
      (EodCases.eodW b undefProg)).run pre
  cases hf : featureAt pre.regs .FEAT_SYSINSTR128
  · simp only [decode_sysp_aarch64_instrs_system_sysops_128, HaveSysInstr128, hEnd.feature_run,
      hf, bind, EStateM.bind, Bool.not_false, ↓reduceIte, BtiStep.decodePrefix, BtiStep.bumps,
          List.foldr,
      Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, set,
          MonadStateOf.set, EStateM.set, Bool.false_eq_true]
    exact hEod.eod_bind b (sailThrow (.Error_Undefined ())) undefProg pre hb ready.aarch64
      ready.aa64el0 rfl
  · cases hp : oddPair rt
    · simp only [decode_sysp_aarch64_instrs_system_sysops_128, HaveSysInstr128, hEnd.feature_run,
        hf, bind, EStateM.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run, bind, EStateM.bind, get, getThe,
            MonadStateOf.get, EStateM.get, set, MonadStateOf.set, EStateM.set, oddPair_eq, hp]
      refine hEod.eod_bind b _ _ pre hb ready.aarch64 ready.aa64el0 ?_
      rw [sysSeq_run]
      simp only [execute_aarch64_instrs_system_sysops_128, Call.run, SysOp.run, bind, EStateM.bind,
        toNatChecked_nat, pairReg_nat]
      rfl
    · simp only [decode_sysp_aarch64_instrs_system_sysops_128, HaveSysInstr128, hEnd.feature_run,
        hf, bind, EStateM.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run, bind, EStateM.bind, get, getThe,
            MonadStateOf.get, EStateM.get, set, MonadStateOf.set, EStateM.set, oddPair_eq, hp]
      exact hEod.eod_bind b (sailThrow (.Error_Undefined ())) undefProg pre hb ready.aarch64
        ready.aa64el0 rfl

private theorem o0_bv (o0 : BitVec 1) :
    (1#1 +++ o0) = (2#2 + BitVec.zeroExtend 2 o0) := by
  revert o0; decide

private theorem o0_nat (o0 : BitVec 1) :
    Sail.Int.toNatChecked (2 + (o0.toNat : Int)) = 2 + o0.toNat := by
  revert o0; decide

theorem step_mrs {real : Type} [Sail.SailReal real] (o0 : BitVec 1) (op1 : BitVec 3)
    (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .mrs_aarch64_instrs_system_register_system s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (3411#12 +++ o0 +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFF00000#32 =
      0xD5300000#32) :
    (__DecodeA64 (real := real) pc (3411#12 +++ o0 +++ op1 +++ crn +++ crm +++ op2 +++ rt) :
      SailM Unit) s =
      (BtiStep.decodePrefix 701 [] (EodCases.eodW b (sysSeq
        (.sys (.accessCheck (2#2 + BitVec.zeroExtend 2 o0) op1 crn crm op2 rt 1#1))
(.sys (.read (2 + o0.toNat) op1.toNat crn.toNat crm.toNat op2.toNat rt.toNat))))).run s := by
  have ⟨h0, h1, h2, h3, h4, h5, h6⟩ := fld_sysreg 3411#12 o0 op1 crn crm op2 rt
  rw [decode_mrs pc _ s hmask ready.seeLt, h0, h1, h2, h3, h4, h5, h6]
  let pre : State := { s with regs := Register.SEE.set 701 s.regs }
  change decode_mrs_aarch64_instrs_system_register_system rt op2 crm crn op1 o0 1#1 pre = _
  unfold decode_mrs_aarch64_instrs_system_register_system
    execute_aarch64_instrs_system_register_system
  refine hEod.eod_bind b _ _ pre hb ready.aarch64 ready.aa64el0 ?_
  rw [sysSeq_run]
  simp only [Call.run, SysOp.run, bind, EStateM.bind, o0_bv, o0_nat, toNatChecked_nat,
    BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem step_msr {real : Type} [Sail.SailReal real] (o0 : BitVec 1) (op1 : BitVec 3)
    (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) (pc : Int) (s : State) (b : Bool)
    (ready : UserReady .msr_reg_aarch64_instrs_system_register_system s)
    (hb : featureAt s.regs .FEAT_BTI = b)
    (hmask : (3409#12 +++ o0 +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFF00000#32 =
      0xD5100000#32) :
    (__DecodeA64 (real := real) pc (3409#12 +++ o0 +++ op1 +++ crn +++ crm +++ op2 +++ rt) :
      SailM Unit) s =
      (BtiStep.decodePrefix 702 [] (EodCases.eodW b (sysSeq
        (.sys (.accessCheck (2#2 + BitVec.zeroExtend 2 o0) op1 crn crm op2 rt 0#1))
(.sys (.write (2 + o0.toNat) op1.toNat crn.toNat crm.toNat op2.toNat rt.toNat))))).run s := by
  have ⟨h0, h1, h2, h3, h4, h5, h6⟩ := fld_sysreg 3409#12 o0 op1 crn crm op2 rt
  rw [decode_msr pc _ s hmask ready.seeLt, h0, h1, h2, h3, h4, h5, h6]
  let pre : State := { s with regs := Register.SEE.set 702 s.regs }
  change decode_msr_reg_aarch64_instrs_system_register_system rt op2 crm crn op1 o0 0#1 pre = _
  unfold decode_msr_reg_aarch64_instrs_system_register_system
    execute_aarch64_instrs_system_register_system
  refine hEod.eod_bind b _ _ pre hb ready.aarch64 ready.aa64el0 ?_
  rw [sysSeq_run]
  simp only [Call.run, SysOp.run, bind, EStateM.bind, o0_bv, o0_nat, toNatChecked_nat,
    BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  rfl

end IsaWitness.ModelIface.Decode.MissingSys
