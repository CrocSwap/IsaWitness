/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.System.Immediate
public import IsaWitness.Std.Kit.SimdControlFacts
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
public import IsaWitness.Std.Forms.System.ImmediateComplete.Defs
import all IsaWitness.Std.Forms.System.ImmediateComplete.Defs

public section

/-! Full MSR-immediate decode and effects at EL0, including TME and DAIF routing. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Forms.System.MsrImmediate

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem opCases (op : BitVec 3) :
    op = 0#3 ∨ op = 1#3 ∨ op = 2#3 ∨ op = 3#3 ∨
    op = 4#3 ∨ op = 5#3 ∨ op = 6#3 ∨ op = 7#3 := by
  have bound := op.isLt
  have h : op.toNat = 0 ∨ op.toNat = 1 ∨ op.toNat = 2 ∨ op.toNat = 3 ∨
      op.toNat = 4 ∨ op.toNat = 5 ∨ op.toNat = 6 ∨ op.toNat = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;>
    first | exact Or.inl (BitVec.eq_of_toNat_eq h)
          | exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
          | exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
          | exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))))))

private theorem deny_run (op1 op2 : BitVec 3) (crm : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (ne : op1 ≠ 3#3) :
    immediateRest op2 crm op1 s = .error (.User (.Error_Undefined ())) (bumpState 4662 s) := by
  have less1 : (EL0.toNat <b EL1.toNat) = true := rfl
  have less2 : (EL0.toNat <b EL2.toNat) = true := rfl
  have less3 : (EL0.toNat <b EL3.toNat) = true := rfl
  cases hv : featureAt s.regs .FEAT_VHE <;>
    rcases opCases op1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first
    | exact (ne rfl).elim
    | simp (config := {decide := true}) only [immediateRest, bind, EStateM.bind, occLabel_run, ArmFull.occLabel,
        PreSail.undefined_bitvector_at, PreSail.chooseAt, PreSail.readReg_apply, pstate_get,
        bump_regs, el0, less1, less2, less3, pure, EStateM.pure, get, getThe,
        MonadStateOf.get, EStateM.get, sailThrow, PreSail.sailThrow, throw, throwThe,
        MonadExceptOf.throw, EStateM.throw, HaveVirtHostExt, feature_run, hv,
        Bool.true_eq, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, ite_false] <;> rfl

private def writePState (field : PSTATEField) (operand : BitVec 4) : Prog :=
  .call (fun _ => .sys (.writePState field operand)) (fun _ => .done)

private def undefined : Prog := .raise (fun _ => .Error_Undefined ())

private def umaTrap (r : Regs) : Bool := _get_SCTLR_EL1_Type_UMA (Register.SCTLR_EL1.get r) == 0#1

private def trapThen (el : BitVec 2) (k : Prog) : Prog :=
  .call (fun _ => .exc (.systemAccessTrap el 24)) (fun _ => k)

private def daifTrap (field : PSTATEField) (operand : BitVec 4) : Prog :=
  let k := writePState field operand
  askEL2 fun el2 =>
    if el2 then testRegs hcrTge (trapThen EL2 k) (trapThen EL1 k)
    else trapThen EL1 k

private def daif (field : PSTATEField) (operand : BitVec 4) : Prog :=
  let trap := daifTrap field operand
  askHost fun host => if host then trap else testRegs umaTrap trap (writePState field operand)

private noncomputable def daifSail (field : PSTATEField) (operand : BitVec 4) : SailM Unit := do
  daifRouteSail
  execute_aarch64_instrs_system_register_cpsr field operand

private theorem writePState_run (field : PSTATEField) (operand : BitVec 4) (s : State) :
    (writePState field operand).run s = execute_aarch64_instrs_system_register_cpsr field operand s := by
  change ((Forms.System.callBody (fun _ : Unit => .sys (.writePState field operand))).prog ()).run s = _
  exact Forms.System.callBody_run _ () s

private theorem trapThen_run (el : BitVec 2) (field : PSTATEField) (operand : BitVec 4) (s : State) :
    (trapThen el (writePState field operand)).run s =
      (do AArch64_SystemAccessTrap el 24; execute_aarch64_instrs_system_register_cpsr field operand : SailM Unit) s := by
  simp only [trapThen, Prog.run_call, Call.run, Exc.run, bind, EStateM.bind, writePState_run]
  cases AArch64_SystemAccessTrap el 24 s <;> rfl

private theorem daifTrap_run (field : PSTATEField) (operand : BitVec 4) (s : State)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    (do daifTrapSail; execute_aarch64_instrs_system_register_cpsr field operand : SailM Unit) s =
      (daifTrap field operand).run s := by
  let t := BtiStep.bumpsState (el2Sites s.regs) s
  have he := el2Query_run s h32 h64
  change EL2Enabled () s = .ok (el2At s.regs) t at he
  have tge (r : Regs) : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) == 1#1) = hcrTge r := rfl
  cases en : el2At s.regs <;> cases ht : hcrTge t.regs <;>
    simp only [daifTrapSail, daifTrap, bind_assoc, askEL2_run, he, en, PreSail.readReg_apply, bind, EStateM.bind,
      pure, EStateM.pure, Bool.true_eq, Bool.false_eq_true, ↓reduceIte, ite_false, testRegs, Prog.run_test,
      show BtiStep.bumpsState (el2Sites s.regs) s = t from rfl, tge, ht, trapThen_run] <;> rfl

private theorem daif_run (field : PSTATEField) (operand : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    daifSail field operand s = (daif field operand).run s := by
  let t := BtiStep.bumpsState (hostSites s.regs) s
  have ht : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have hh := isInHost_run s el0 h32 h64
  have htrap := daifTrap_run field operand t (by rwa [ht]) (by rwa [ht])
  change IsInHost () s = .ok (hostAt s.regs) t at hh
  have umaEq (r : Regs) : (_get_SCTLR_EL1_Type_UMA (Register.SCTLR_EL1.get r) == 0#1) = umaTrap r := rfl
  cases host : hostAt s.regs <;> cases uma : umaTrap t.regs <;>
    simp only [daifSail, daifRouteSail, daif, bind_assoc, askHost_run, host, hh, PreSail.readReg_apply, bind, EStateM.bind,
      pure, EStateM.pure, Bool.true_eq, Bool.false_eq_true, ↓reduceIte, ite_false, testRegs, Prog.run_test,
      show BtiStep.bumpsState (hostSites s.regs) s = t from rfl, umaEq, uma, writePState_run] <;>
    first | exact htrap | rfl

private noncomputable def permitSail (op2 : BitVec 3) (crm : BitVec 4) : SailM Unit := do
  let _ ← undefined_PSTATEField (← occLabel 4663) ()
  let field ← immediateField 3#3 op2 crm
  immediateFinish field crm

private theorem permit_run (op2 : BitVec 3) (crm : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) :
    immediateRest op2 crm 3#3 s = permitSail op2 crm (bumpState 4662 s) := by
  have equal : (EL0.toNat <b EL0.toNat) = false := rfl
  simp (config := {decide := true}) only [immediateRest, bind, EStateM.bind, occLabel_run, ArmFull.occLabel,
    PreSail.undefined_bitvector_at, PreSail.chooseAt, PreSail.readReg_apply, pstate_get, bump_regs,
    el0, equal, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
    Bool.true_eq, Bool.false_eq_true, ↓reduceIte, ite_false]
  rfl

private def isDaif (field : PSTATEField) : Bool :=
  field == .PSTATEField_DAIFSet || field == .PSTATEField_DAIFClr

private def finishProg (field : PSTATEField) (operand : BitVec 4) : Prog :=
  if isDaif field then daif field operand else writePState field operand

private theorem finishSail_eq (field : PSTATEField) (operand : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) :
    immediateFinish field operand s =
      (if isDaif field then daifSail field operand s
       else execute_aarch64_instrs_system_register_cpsr field operand s) := by
  simp only [immediateFinish, daifSail, bind, EStateM.bind, PreSail.readReg_apply, pstate_get,
    el0, show (EL0 == EL0) = true from rfl, Bool.true_and, isDaif, pure, EStateM.pure]
  split <;> rename_i h <;> simp only [h, Bool.false_eq_true, ite_true, ite_false, EStateM.bind]

private theorem finishProg_run (field : PSTATEField) (operand : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    immediateFinish field operand s = (finishProg field operand).run s := by
  rw [finishSail_eq _ _ _ el0]
  unfold finishProg
  split <;> first | exact daif_run _ _ _ el0 h32 h64 | exact (writePState_run _ _ _).symm

private def smeSelector (crm : BitVec 4) : BitVec 3 :=
  Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb crm 3 1)

private def featureGate (feat : Feature) (field : PSTATEField) (crm : BitVec 4) : Prog :=
  testRegs (fun r => featureAt r feat) (writePState field crm) undefined

private def selected (op2 : BitVec 3) (crm : BitVec 4) : Prog :=
  match op2 with
  | 1#3 => featureGate .FEAT_SSBS .PSTATEField_SSBS crm
  | 2#3 => featureGate .FEAT_DIT .PSTATEField_DIT crm
  | 3#3 =>
    if smeSelector crm == 1#3 then featureGate .FEAT_SME .PSTATEField_SVCRSM crm
    else if smeSelector crm == 2#3 then featureGate .FEAT_SME .PSTATEField_SVCRZA crm
    else if smeSelector crm == 3#3 then featureGate .FEAT_SME .PSTATEField_SVCRSMZA crm
    else undefined
  | 4#3 => featureGate .FEAT_MTE .PSTATEField_TCO crm
  | 6#3 => daif .PSTATEField_DAIFSet crm
  | 7#3 => daif .PSTATEField_DAIFClr crm
  | _ => undefined

private theorem selectedFull_run (op2 : BitVec 3) (crm : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    (do let field ← immediateField 3#3 op2 crm; immediateFinish field crm : SailM Unit) s =
      (selected op2 crm).run s := by
  have evaluate {m : SailM PSTATEField} (v : PSTATEField) (h : m s = .ok v s) :
      (do let field ← m; immediateFinish field crm : SailM Unit) s = (finishProg v crm).run s := by
    rw [Regime.bind_okS h, finishProg_run _ _ _ el0 h32 h64]
  have reject {m : SailM PSTATEField} (h : m s = .error (.User (.Error_Undefined ())) s) :
      (do let field ← m; immediateFinish field crm : SailM Unit) s = undefined.run s := by
    simp only [bind, EStateM.bind, h, undefined, Prog.run_raise]
  rcases opCases op2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reject rfl
  · cases hf : featureAt s.regs .FEAT_SSBS
    · rw [show (selected 1#3 crm).run s = undefined.run s by
        simp only [selected, featureGate, testRegs, Prog.run_test, hf, Bool.false_eq_true, ite_false]]
      apply reject
      simp only [immediateField, BitVec.setWidth_eq, show (3#3 +++ 1#3) = 25#6 from rfl]
      change (do let b ← HaveSSBSExt (); if !b then sailThrow (.Error_Undefined ());
                 pure PSTATEField.PSTATEField_SSBS : SailM PSTATEField) s = _
      simp only [HaveSSBSExt, feature_run, hf, bind, EStateM.bind, pure, EStateM.pure,
        Bool.not_false, Bool.true_eq, ↓reduceIte, sailThrow, PreSail.sailThrow, throw, throwThe,
        MonadExceptOf.throw, EStateM.throw]
    · rw [show (selected 1#3 crm).run s = (finishProg .PSTATEField_SSBS crm).run s by
        simp only [selected, featureGate, testRegs, Prog.run_test, hf, Bool.true_eq, ↓reduceIte]
        rfl]
      apply evaluate
      simp only [immediateField, BitVec.setWidth_eq, show (3#3 +++ 1#3) = 25#6 from rfl]
      change (do let b ← HaveSSBSExt (); if !b then sailThrow (.Error_Undefined ());
                 pure PSTATEField.PSTATEField_SSBS : SailM PSTATEField) s = _
      simp only [HaveSSBSExt, feature_run, hf, bind, EStateM.bind, pure, EStateM.pure,
        Bool.not_true, Bool.false_eq_true, ite_false]
  · cases hf : featureAt s.regs .FEAT_DIT
    · rw [show (selected 2#3 crm).run s = undefined.run s by
        simp only [selected, featureGate, testRegs, Prog.run_test, hf, Bool.false_eq_true, ite_false]]
      apply reject
      simp only [immediateField, BitVec.setWidth_eq, show (3#3 +++ 2#3) = 26#6 from rfl]
      change (do let b ← HaveDITExt (); if !b then sailThrow (.Error_Undefined ());
                 pure PSTATEField.PSTATEField_DIT : SailM PSTATEField) s = _
      simp only [HaveDITExt, feature_run, hf, bind, EStateM.bind, pure, EStateM.pure,
        Bool.not_false, Bool.true_eq, ↓reduceIte, sailThrow, PreSail.sailThrow, throw, throwThe,
        MonadExceptOf.throw, EStateM.throw]
    · rw [show (selected 2#3 crm).run s = (finishProg .PSTATEField_DIT crm).run s by
        simp only [selected, featureGate, testRegs, Prog.run_test, hf, Bool.true_eq, ↓reduceIte]
        rfl]
      apply evaluate
      simp only [immediateField, BitVec.setWidth_eq, show (3#3 +++ 2#3) = 26#6 from rfl]
      change (do let b ← HaveDITExt (); if !b then sailThrow (.Error_Undefined ());
                 pure PSTATEField.PSTATEField_DIT : SailM PSTATEField) s = _
      simp only [HaveDITExt, feature_run, hf, bind, EStateM.bind, pure, EStateM.pure,
        Bool.not_true, Bool.false_eq_true, ite_false]
  · have concat : (3#3 +++ 3#3) = 27#6 := rfl
    have high : (Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb crm 3 1)) = smeSelector crm := rfl
    by_cases one : (smeSelector crm == 1#3) = true
    · simp only [immediateField, BitVec.setWidth_eq, concat, high, one, ite_true, selected]
      all_goals cases hf : featureAt s.regs .FEAT_SME
      all_goals simp only [HaveSME, feature_run, hf, featureGate, testRegs, Prog.run_test, bind, EStateM.bind,
        pure, EStateM.pure, Bool.not_false, Bool.not_true, Bool.true_eq, Bool.false_eq_true, ite_false, ↓reduceIte,
        sailThrow, PreSail.sailThrow, throw, throwThe, MonadExceptOf.throw, EStateM.throw,
        undefined, Prog.run_raise, finishProg_run _ _ s el0 h32 h64] <;> rfl
    · by_cases two : (smeSelector crm == 2#3) = true
      · simp only [immediateField, BitVec.setWidth_eq, concat, high, one, two, ite_true, ite_false, selected]
        all_goals cases hf : featureAt s.regs .FEAT_SME
        all_goals simp only [HaveSME, feature_run, hf, featureGate, testRegs, Prog.run_test, bind, EStateM.bind,
          pure, EStateM.pure, Bool.not_false, Bool.not_true, Bool.true_eq, Bool.false_eq_true, ite_false, ↓reduceIte,
          sailThrow, PreSail.sailThrow, throw, throwThe, MonadExceptOf.throw, EStateM.throw,
          undefined, Prog.run_raise, finishProg_run _ _ s el0 h32 h64] <;> rfl
      · by_cases three : (smeSelector crm == 3#3) = true
        · simp only [immediateField, BitVec.setWidth_eq, concat, high, one, two, three, ite_true, ite_false, selected]
          all_goals cases hf : featureAt s.regs .FEAT_SME
          all_goals simp only [HaveSME, feature_run, hf, featureGate, testRegs, Prog.run_test, bind, EStateM.bind,
            pure, EStateM.pure, Bool.not_false, Bool.not_true, Bool.true_eq, Bool.false_eq_true, ite_false, ↓reduceIte,
            sailThrow, PreSail.sailThrow, throw, throwThe, MonadExceptOf.throw, EStateM.throw,
            undefined, Prog.run_raise, finishProg_run _ _ s el0 h32 h64] <;> rfl
        · simp only [selected, one, two, three, ite_false]
          apply reject
          simp only [immediateField, BitVec.setWidth_eq, concat, high, one, two, three, Bool.false_eq_true, ite_false]
          rfl
  · cases hf : featureAt s.regs .FEAT_MTE
    · rw [show (selected 4#3 crm).run s = undefined.run s by
        simp only [selected, featureGate, testRegs, Prog.run_test, hf, Bool.false_eq_true, ite_false]]
      apply reject
      simp only [immediateField, BitVec.setWidth_eq, show (3#3 +++ 4#3) = 28#6 from rfl]
      change (do let b ← HaveMTEExt (); if !b then sailThrow (.Error_Undefined ());
                 pure PSTATEField.PSTATEField_TCO : SailM PSTATEField) s = _
      simp only [HaveMTEExt, feature_run, hf, bind, EStateM.bind, pure, EStateM.pure,
        Bool.not_false, Bool.true_eq, ↓reduceIte, sailThrow, PreSail.sailThrow, throw, throwThe,
        MonadExceptOf.throw, EStateM.throw]
    · rw [show (selected 4#3 crm).run s = (finishProg .PSTATEField_TCO crm).run s by
        simp only [selected, featureGate, testRegs, Prog.run_test, hf, Bool.true_eq, ↓reduceIte]
        rfl]
      apply evaluate
      simp only [immediateField, BitVec.setWidth_eq, show (3#3 +++ 4#3) = 28#6 from rfl]
      change (do let b ← HaveMTEExt (); if !b then sailThrow (.Error_Undefined ());
                 pure PSTATEField.PSTATEField_TCO : SailM PSTATEField) s = _
      simp only [HaveMTEExt, feature_run, hf, bind, EStateM.bind, pure, EStateM.pure,
        Bool.not_true, Bool.false_eq_true, ite_false]
  · exact reject rfl
  · exact evaluate _ rfl
  · exact evaluate _ rfl

private def continuation (op1 op2 : BitVec 3) (crm : BitVec 4) : Prog :=
  .bump 4662 (if op1 = 3#3 then .bump 4663 (selected op2 crm) else undefined)

private theorem continuation_run (op1 op2 : BitVec 3) (crm : BitVec 4) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    immediateRest op2 crm op1 s = (continuation op1 op2 crm).run s := by
  by_cases h : op1 = 3#3
  · subst op1
    rw [permit_run _ _ _ el0]
    let t := bumpState 4662 s
    let u := bumpState 4663 t
    have draw : ∃ v, undefined_PSTATEField (nextLabel 4663 t) () u = .ok v u := ⟨_, rfl⟩
    obtain ⟨_, hd⟩ := draw
    have hr : u.regs = s.regs := rfl
    have hs := selectedFull_run op2 crm u (by rwa [hr]) (by rwa [hr]) (by rwa [hr])
    simp only [continuation, ite_true, Prog.run_bump, permitSail, bind_assoc, ArmFull.occLabel,
      occLabel_run, t, u, Regime.bind_okS, hd]
    exact hs
  · rw [deny_run _ _ _ _ el0 h]
    simp only [continuation, h, ite_false, Prog.run_bump, undefined, Prog.run_raise]

private def wholeState (s : State) : State := s

source_success_projection_frame checkSystemAccess_frame :
  (fun (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5)
       (dir : BitVec 1) => AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir) using wholeState

private def accessCall (x : Fields) : Call Unit :=
  .sys (.accessCheck 0#2 x.op1 4#4 x.crm x.op2 31#5 0#1)

private def complete (x : Fields) : Prog :=
  .call (fun _ => accessCall x) (fun _ => continuation x.op1 x.op2 x.crm)

private theorem complete_run (x : Fields) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    body x s = (complete x).run s := by
  change (do (accessCall x).run; immediateRest x.op2 x.crm x.op1 : SailM Unit) s = _
  rw [complete, Prog.run_call]
  simp only [bind, EStateM.bind]
  cases h : (accessCall x).run s with
  | error _ _ => rfl
  | ok v t =>
    cases v
    have he := checkSystemAccess_frame 0#2 x.op1 4#4 x.crm x.op2 31#5 0#1 s () t h
    change t = s at he
    subst t
    exact continuation_run _ _ _ _ el0 h32 h64

def fullBody (bti : Bool) (x : Fields) : Prog :=
  match routingError x with
  | some next => .raise (fun _ => .Error_See next)
  | none => EodCases.eodW bti (complete x)

private theorem fullDecodeEq : EodCases.DecodeEq form encode fullBody [] := by
  intro b real _ x pc s ready hb
  rw [decode_eq real x pc s ready]
  let t : State := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change routedBody x t = (fullBody b x).run t
  cases h : routingError x <;> simp only [routedBody, fullBody, h]
  · exact EodCases.eod_bind b (body x) (complete x) t hb ready.aarch64 ready.aa64el0
      (complete_run x t ready.el0 ready.noAArch32Above ready.aa64el0)
  · rfl

private theorem writePState_reads (field : PSTATEField) (crm : BitVec 4) : (writePState field crm).Reads fullReads :=
  .call (fun _ _ _ => rfl) (fun _ => .done)

private theorem trapThen_reads (el : BitVec 2) {k : Prog} (h : k.Reads fullReads) : (trapThen el k).Reads fullReads :=
  .call (fun _ _ _ => rfl) (fun _ => h)

private theorem daif_reads (field : PSTATEField) (crm : BitVec 4) : (daif field crm).Reads fullReads := by
  have member (l : Loc) (h : l ∈ accessReads) : l ∈ fullReads :=
    List.mem_append_left _ (List.mem_append_right _ h)
  unfold daif
  apply askHost_reads member
  have base := writePState_reads field crm
  have trapReads : (daifTrap field crm).Reads fullReads := by
    unfold daifTrap
    apply askEL2_reads member
    intro b
    cases b
    · exact trapThen_reads _ base
    · apply testRegs_reads (by simd_reads member) <;> exact trapThen_reads _ base
  intro b
  cases b
  · apply testRegs_reads _ trapReads base
    intro r r' agree
    unfold umaTrap
    rw [show Register.SCTLR_EL1.get r = Register.SCTLR_EL1.get r' from agree_b64 agree _ (by decide)]
  · exact trapReads

private theorem featureGate_reads (feat : Feature) (field : PSTATEField) (crm : BitVec 4) :
    (featureGate feat field crm).Reads fullReads := by
  apply testRegs_reads _ (writePState_reads _ _) (.raise (fun _ _ _ => rfl))
  intro r r' agree
  exact featureAt_congr (agree_features agree (by decide)) _

private theorem selected_reads (op2 : BitVec 3) (crm : BitVec 4) : (selected op2 crm).Reads fullReads := by
  rcases opCases op2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [selected] <;> try exact featureGate_reads _ _ _ <;> try exact daif_reads _ _ <;>
    try exact Prog.Reads.raise (fun _ _ _ => rfl)
  repeat' first | exact featureGate_reads _ _ _ | exact daif_reads _ _ | exact Prog.Reads.raise (fun _ _ _ => rfl) | split

private theorem fullBody_reads (b : Bool) (x : Fields) : (fullBody b x).Reads fullReads := by
  unfold fullBody
  split
  · exact .raise (fun _ _ _ => rfl)
  · apply EodCases.eodW_reads (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
    apply Prog.Reads.call (fun _ _ _ => rfl)
    intro _
    apply Prog.Reads.bump
    split
    · exact .bump (selected_reads _ _)
    · exact .raise (fun _ _ _ => rfl)

@[expose] noncomputable def fullSpec : FormSpec form :=
  EodCases.spec fullBody [] fullReads (by exact fullBody_reads) encode encode_mask encode_inj
    encode_onto (by decide) rfl

theorem fullStep : StepTheorem fullSpec := EodCases.spec_step fullDecodeEq

private def Bounded (p : Prog) : Prop :=
  p.Writes [.bInt .SEE] ∧ p.Calls systemCalls ∧ p.ChoiceSites []

private theorem boundedControl : SimdControlFacts.ControlClosed Bounded :=
  ⟨fun t f => ⟨.test t.1 f.1, .test t.2.1 f.2.1, .test t.2.2 f.2.2⟩,
   fun k => ⟨.bump k.1, .bump k.2.1, .bump k.2.2⟩⟩

private theorem boundedCall {α : Type} {c : State → Call α} {k : α → Prog}
    (call : ∀ s, (c s).kind ∈ systemCalls) (tail : ∀ v, Bounded (k v)) :
    Bounded (.call c k) :=
  ⟨.call (fun v => (tail v).1), .call call (fun v => (tail v).2.1), .call (fun v => (tail v).2.2)⟩

private theorem boundedWrite (field : PSTATEField) (operand : BitVec 4) :
    Bounded (writePState field operand) :=
  boundedCall (fun _ => by change CallKind.sys ∈ systemCalls; decide) (fun _ => ⟨.done, .done, .done⟩)

private theorem boundedRaise (e : State → exception) : Bounded (.raise e) :=
  ⟨.raise, .raise, .raise⟩

private theorem boundedDaif (field : PSTATEField) (operand : BitVec 4) : Bounded (daif field operand) := by
  have base := boundedWrite field operand
  have trap (el : BitVec 2) : Bounded (trapThen el (writePState field operand)) :=
    boundedCall (fun _ => by change CallKind.systemAccessTrap ∈ systemCalls; decide) (fun _ => base)
  have allTraps : Bounded (daifTrap field operand) := by
    unfold daifTrap
    apply SimdControlFacts.askEL2 boundedControl
    intro enabled
    cases enabled
    · exact trap EL1
    · exact boundedControl.test (trap EL2) (trap EL1)
  unfold daif
  apply SimdControlFacts.askHost boundedControl
  intro host
  cases host
  · exact boundedControl.test allTraps base
  · exact allTraps

private theorem boundedSelected (op2 : BitVec 3) (operand : BitVec 4) :
    Bounded (selected op2 operand) := by
  have gated (feat : Feature) (f : PSTATEField) : Bounded (featureGate feat f operand) :=
    boundedControl.test (boundedWrite _ _) (boundedRaise _)
  rcases opCases op2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [selected] <;>
    repeat' first | exact gated _ _ | exact boundedRaise _ | exact boundedDaif _ _ | split

private theorem boundedContinuation (op1 op2 : BitVec 3) (operand : BitVec 4) :
    Bounded (continuation op1 op2 operand) := by
  unfold continuation
  apply boundedControl.bump
  split
  · exact boundedControl.bump (boundedSelected _ _)
  · exact boundedRaise _

private theorem boundedBody (b : Bool) (x : Fields) : Bounded (fullBody b x) := by
  unfold fullBody
  split
  · exact boundedRaise _
  · have base : Bounded (complete x) :=
      boundedCall (fun _ => by change CallKind.sys ∈ systemCalls; decide) (fun _ => boundedContinuation _ _ _)
    cases b
    · exact base
    · exact boundedControl.test (boundedCall (fun _ => by change CallKind.branchTargetException ∈ systemCalls; decide) (fun _ => base)) base

private theorem boundedCase (c : Case Fields) (hc : c ∈ fullSpec.cases)
    (real : Type) [SailReal real] (x : Fields) : Bounded (c.prog real x) := by
  have run (b : Bool) : Bounded ((EodCases.caseB fullBody form.seeIndex [] b).prog real x) := by
    have body := boundedBody b x
    exact ⟨.setRegs (fun _ h => h) body.1, .setRegs body.2.1, .setRegs body.2.2⟩
  change c ∈ EodCases.cases fullBody form.seeIndex [] at hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact run false
  · rw [List.mem_singleton] at hc
    subst c
    exact run true

@[expose] noncomputable def fullEffects : FormEffects fullSpec where
  writes := [.bInt .SEE]
  writes_ok := by
    intro c hc real _ x
    exact (boundedCase c hc real x).1
  calls := systemCalls
  calls_ok := by
    intro c hc real _ x
    exact (boundedCase c hc real x).2.1
  choices := []
  choices_ok := by
    intro c hc real _ x
    exact (boundedCase c hc real x).2.2
  raises := true
  raises_ok := by intro h; cases h

@[expose] noncomputable def fullWitness : FormWitness form :=
  ⟨fullSpec, fullStep, fullEffects⟩

#isaw_lint fullSpec

private def ImmediateResult (result : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  ∃ final, result = .ok () final ∨
    result = .error (.User (.Error_Undefined ())) final ∨
    result = .error (.User (.Error_ExceptionTaken ())) final

private theorem simpleWrite (field : PSTATEField) (operand : BitVec 4) (s : State)
    (allowed : field = .PSTATEField_SSBS ∨ field = .PSTATEField_DIT ∨
      field = .PSTATEField_TCO ∨ field = .PSTATEField_DAIFSet ∨ field = .PSTATEField_DAIFClr) :
    ImmediateResult ((writePState field operand).run s) := by
  rw [writePState_run]
  rcases allowed with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, Or.inl rfl⟩

private theorem immediateRejected (s : State) : ImmediateResult (undefined.run s) :=
  ⟨s, Or.inr (Or.inl rfl)⟩

private theorem immediateDAIF (field : PSTATEField) (operand : BitVec 4) (s : State)
    (allowed : field = .PSTATEField_DAIFSet ∨ field = .PSTATEField_DAIFClr)
    (trap : ∀ (target : BitVec 2) t, t.regs = s.regs → (target = EL1 ∨ target = EL2) →
      (target = EL2 → el2At t.regs = true) →
      ∃ final, AArch64_SystemAccessTrap target 24 t = .error (.User (.Error_ExceptionTaken ())) final) :
    ImmediateResult ((daif field operand).run s) := by
  have simple (t : State) : ImmediateResult ((writePState field operand).run t) :=
    simpleWrite field operand t (Or.inr (Or.inr (Or.inr allowed)))
  have enter (target : BitVec 2) (t : State) (same : t.regs = s.regs)
      (level : target = EL1 ∨ target = EL2) (enabled : target = EL2 → el2At t.regs = true) :
      ImmediateResult ((trapThen target (writePState field operand)).run t) := by
    obtain ⟨final, taken⟩ := trap target t same level enabled
    refine ⟨final, Or.inr (Or.inr ?_)⟩
    simp only [trapThen, Prog.run_call, Call.run, Exc.run, taken]
  have trapRoute (t : State) (same : t.regs = s.regs) : ImmediateResult ((daifTrap field operand).run t) := by
    unfold daifTrap
    rw [askEL2_run]
    let u := BtiStep.bumpsState (el2Sites t.regs) t
    have regs : u.regs = t.regs := BtiStep.bumpsState_regs _ _
    have at1 : EL1 ≠ EL2 := by decide
    cases enabled : el2At t.regs
    · exact enter EL1 u (regs.trans same) (Or.inl rfl) (fun eq => False.elim (at1 eq))
    · simp only [↓reduceIte, testRegs, Prog.run_test]
      split
      · exact enter EL2 u (regs.trans same) (Or.inr rfl) (fun _ => regs ▸ enabled)
      · exact enter EL1 u (regs.trans same) (Or.inl rfl) (fun eq => False.elim (at1 eq))
  unfold daif
  rw [askHost_run]
  let t := BtiStep.bumpsState (hostSites s.regs) s
  have regs : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  cases host : hostAt s.regs
  · simp only [Bool.false_eq_true, ↓reduceIte, testRegs, Prog.run_test]
    split
    · exact trapRoute t regs
    · exact simple t
  · exact trapRoute t regs

private theorem ordinarySelected (op2 : BitVec 3) (crm : BitVec 4) (s : State)
    (noSme : featureAt s.regs .FEAT_SME = false)
    (trap : ∀ (target : BitVec 2) t, t.regs = s.regs → (target = EL1 ∨ target = EL2) →
      (target = EL2 → el2At t.regs = true) →
      ∃ final, AArch64_SystemAccessTrap target 24 t = .error (.User (.Error_ExceptionTaken ())) final) :
    ImmediateResult ((selected op2 crm).run s) := by
  rcases opCases op2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact immediateRejected s
  · simp only [selected, featureGate, testRegs, Prog.run_test]
    split
    · exact simpleWrite _ _ s (Or.inl rfl)
    · exact immediateRejected s
  · simp only [selected, featureGate, testRegs, Prog.run_test]
    split
    · exact simpleWrite _ _ s (Or.inr (Or.inl rfl))
    · exact immediateRejected s
  · simp only [selected]
    split <;> try (split <;> try split)
    all_goals
      try simp only [featureGate, testRegs, Prog.run_test, noSme, Bool.false_eq_true, ↓reduceIte]
      exact immediateRejected s
  · simp only [selected, featureGate, testRegs, Prog.run_test]
    split
    · exact simpleWrite _ _ s (Or.inr (Or.inr (Or.inl rfl)))
    · exact immediateRejected s
  · exact immediateRejected s
  · exact immediateDAIF _ _ s (Or.inl rfl) trap
  · exact immediateDAIF _ _ s (Or.inr rfl) trap

/-- The ordinary MSR-immediate body either writes the EL0-selected PSTATE
field or follows its architectural Undefined or system-register trap route. -/
theorem ordinaryBody_outcomes (x : Fields) (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (no32 : noAArch32Above s.regs)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (noTme : featureAt s.regs .FEAT_TME = false) (noSme : featureAt s.regs .FEAT_SME = false)
    (trap : ∀ (target : BitVec 2) t, t.regs = s.regs → (target = EL1 ∨ target = EL2) →
      (target = EL2 → el2At t.regs = true) →
      ∃ final, AArch64_SystemAccessTrap target 24 t = .error (.User (.Error_ExceptionTaken ())) final) :
    ∃ final, body x s = .ok () final ∨
      body x s = .error (.User (.Error_Undefined ())) final ∨
      body x s = .error (.User (.Error_ExceptionTaken ())) final := by
  change ImmediateResult (body x s)
  rw [complete_run x s el0 no32 aa64]
  have check : (accessCall x).run s = .ok () s := by
    change AArch64_CheckSystemAccess 0#2 x.op1 4#4 x.crm x.op2 31#5 0#1 s = .ok () s
    simp only [AArch64_CheckSystemAccess, HaveTME, feature_run, noTme,
      Bind.bind, EStateM.bind, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
  have executed : (complete x).run s = (continuation x.op1 x.op2 x.crm).run s := by
    simp only [complete, Prog.run_call, check]
  rw [executed]
  unfold continuation
  simp only [Prog.run_bump]
  split
  · simp only [Prog.run_bump]
    let u := bumpState 4663 (bumpState 4662 s)
    have regs : u.regs = s.regs := rfl
    exact ordinarySelected _ _ u (regs.symm ▸ noSme)
      (fun target t same level enabled => trap target t (same.trans regs) level enabled)
  · exact immediateRejected _


end IsaWitness.Std.Forms.System.MsrImmediate
