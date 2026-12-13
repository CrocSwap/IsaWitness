/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableCore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTable
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
    IsaWitness.Std.SysTable
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-- Outside the two implementation-defined CRn spaces, an unallocated EL0 access outside ID-register
    reads
advances its initial choice and the EL2 query, then returns Undefined. -/
theorem unallocatedSysRegAccess_ordinary (read : Bool) (op0 : BitVec 2) (op1 op2 : BitVec 3)
    (crn crm : BitVec 4)
    (t : Int) (s : State) (user : Debug.UserCtx s) (noId : read = false ∨ op0 ≠ 3#2 ∨ crn ≠ 0#4)
    (outside11 : crn ≠ 11#4) (outside15 : crn ≠ 15#4) :
    AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm read t s =
      .error (.User (.Error_Undefined ())) (BtiStep.bumpsState (el2Sites s.regs) (bumpState 2888 s))
          :=
        by
  let u := bumpState 2888 s
  obtain ⟨b, hb⟩ := undef_pure .bool trivial (nextLabel 2888 s) u
  simp only [Undef.run] at hb
  have el2 := el2Query_run u user.noAArch32Above user.aa64el0
  have lvl : (Register.PSTATE.get u.regs).EL = 0#2 := user.el0
  dsimp only [u] at hb el2 lvl
  have maskFacts : ∀ n : BitVec 4, n ≠ 11#4 → n ≠ 15#4 →
      ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb n 3 3) == 1#1) &&
       (Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb n 1 0) == 3#2)) = false ∧
      ((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.slice n 0 4) == 11#4) ||
       (Sail.BitVec.castWidth (m := 4) (Sail.BitVec.slice n 0 4) == 15#4)) = false := by decide
  obtain ⟨reserved, custom⟩ := maskFacts crn outside11 outside15
  rcases noId with skip | noId | noId
  all_goals first | have skip := beq_eq_false_iff_ne.mpr noId | skip
  all_goals
    cases feature : featureAt u.regs .FEAT_TIDCP1 <;> cases enabled : el2At u.regs <;>
        dsimp only [u] at feature enabled <;>
    simp only [AArch64_UnallocatedSysRegAccess, ArmFull.SailME.run, PreSail.PreSailME.run,
      liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.bindCont,
      ExceptT.run, ExceptT.mk, bind, EStateM.bind, Functor.map, EStateM.map, pure, skip,
      EStateM.pure, ExceptT.pure, PreSail.readReg_apply, occLabel_run, hb, lvl, EL0, EL1, EL2, EL3,
      HaveIDSExt, HaveFeatTIDCP1, feature_run, feature, enabled, el2, reserved, custom,
          show ((crn == 11#4) || (crn == 15#4)) = false by simp [outside11, outside15],
              BitVec.reduceBEq,
      Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_true, Bool.false_or,
      Bool.or_false, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals rfl
theorem unallocatedSysRegWrite_el0 (op0 : BitVec 2) (op1 op2 : BitVec 3) (crn crm : BitVec 4)
    (t : Int) (s : State) (user : Debug.UserCtx s) (outside11 : crn ≠ 11#4) (outside15 : crn ≠ 15#4)
        :
    AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm false t s =
      .error (.User (.Error_Undefined ())) (BtiStep.bumpsState (el2Sites s.regs) (bumpState 2888 s))
          :=
  unallocatedSysRegAccess_ordinary false _ _ _ _ _ _ _ user (.inl rfl) outside11 outside15

end IsaWitness.Std.UserView.Decode
end
