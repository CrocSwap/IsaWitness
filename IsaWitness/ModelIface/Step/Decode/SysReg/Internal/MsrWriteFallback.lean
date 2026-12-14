/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
  IsaWitness.Std.SysTable
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

theorem unallocatedSysRegWrite_noTidcp (op0 : BitVec 2) (op1 op2 : BitVec 3) (crn crm : BitVec 4)
    (t : Int) (s : State) (user : Debug.UserCtx s) (feature : featureAt s.regs .FEAT_TIDCP1 = false)
    (untrapped : _get_HCR_EL2_Type_TIDCP (Register.HCR_EL2.get s.regs) = 0#1) :
    AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm false t s =
      .error (.User (if ((op0 == 1#2 || op0 == 3#2) && (crn == 11#4 || crn == 15#4)) then
        .Error_ImplementationDefined "" else .Error_Undefined ())) (BtiStep.bumpsState (el2Sites
          s.regs) (bumpState 2888 s)) := by
  let u := bumpState 2888 s
  obtain ⟨b, hb⟩ := undef_pure .bool trivial (nextLabel 2888 s) u
  simp only [Undef.run] at hb
  have el2 := el2Query_run u user.noAArch32Above user.aa64el0
  have lvl : (Register.PSTATE.get u.regs).EL = 0#2 := user.el0
  dsimp only [u] at hb el2 lvl
  have opCast : ∀ o : BitVec 2, Sail.BitVec.castWidth (m := 2) (Sail.BitVec.slice o 0 2) = o := by
    decide
  have crnCast : ∀ n : BitVec 4, Sail.BitVec.castWidth (m := 4) (Sail.BitVec.slice n 0 4) = n := by
    decide
  have featureAtCut : featureAt u.regs .FEAT_TIDCP1 = false := feature
  have hcrAtQuery : _get_HCR_EL2_Type_TIDCP (Register.HCR_EL2.get (BtiStep.bumpsState (el2Sites
    u.regs) u).regs) = 0#1 := by
    rw [BtiStep.bumpsState_regs]
    exact untrapped
  dsimp only [u] at featureAtCut hcrAtQuery
  cases enabled : el2At (bumpState 2888 s).regs <;>
    cases custom : ((op0 == 1#2 || op0 == 3#2) && (crn == 11#4 || crn == 15#4)) <;>
    simp only [AArch64_UnallocatedSysRegAccess, ArmFull.SailME.run, PreSail.PreSailME.run,
      liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.bindCont,
      ExceptT.run, ExceptT.mk, bind, EStateM.bind, Functor.map, EStateM.map, pure,
      EStateM.pure, ExceptT.pure, PreSail.readReg_apply, occLabel_run, hb, lvl, EL0, EL1, EL2, EL3,
      HaveIDSExt, HaveFeatTIDCP1, feature_run, feature, enabled, el2, hcrAtQuery, featureAtCut,
        opCast op0, crnCast crn, custom, BitVec.reduceBEq,
      Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_true, Bool.false_or,
      Bool.or_false, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals rfl
end IsaWitness.Std.UserView.Decode
end
