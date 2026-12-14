/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteInterpAgreement
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemCallAgreement
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView ConcreteInterpAgreement
set_option autoImplicit false
set_option maxHeartbeats 2200000
public section

def callReads (sys : SysOp → List Loc) (user : UserSysOp → List Loc)
    (profile : ProfOp → List Loc) (pac : PacOp → List Loc) : {α : Type} → Call α → List Loc
  | _, .mem _ => ConcreteMemoryDataScope.reads
  | _, .exc e => exceptionReads e
  | _, .barrier _ | _, .barrierExt _ => []
  | _, .sys op => sys op
  | _, .userSys op => user op
  | _, .profile op => profile op
  | _, .pac op => pac op
  | _, .query q => q.reads
  | _, .debug _ | _, .failDsbTransaction | _, .defect _ => []

theorem callReads_eq (sys : SysOp → List Loc) (user : UserSysOp → List Loc)
    (profile : ProfOp → List Loc) (pac : PacOp → List Loc) {α : Type} (c : Call α) :
    callReads sys user profile pac c = (match c with
      | .mem _ => ConcreteMemoryDataScope.reads
      | .exc e => exceptionReads e
      | .barrier _ | .barrierExt _ => []
      | .sys op => sys op
      | .userSys op => user op
      | .profile op => profile op
      | .pac op => pac op
      | .query q => q.reads
      | .debug _ | .failDsbTransaction | .defect _ => []) := by rfl

private theorem memoryKindOfSystem {α : Type} (c : Mem.Call α) (h : c.kind ∈ systemProfile.calls) :
    c.kind ∈ v1Calls := by
  cases c <;> simp [systemProfile, v1Profile, v1Calls, Mem.Call.kind] at *

theorem systemCallAction
    (sys : SysOp → List Loc) (user : UserSysOp → List Loc)
    (profile : ProfOp → List Loc) (pac : PacOp → List Loc)
    (systemAgrees : ∀ op, (Call.sys op).kind ∈ systemProfile.calls → ActionRequires (sys op) op.run)
    (userAgrees : ∀ op, (Call.userSys op).kind ∈ systemProfile.calls → ActionRequires (user op)
     op.run)
    (profileAgrees : ∀ op, ActionRequires (profile op) op.run)
    (pacAgrees : ∀ op, ActionRequires (pac op) op.run)
    {α : Type} (c : Call α) (h : c.kind ∈ systemProfile.calls) :
    ActionRequires (callReads sys user profile pac c) c.run := by
  cases c with
  | mem op => exact ConcreteMemoryCallGlue.memoryAction op (memoryKindOfSystem op h)
  | exc e => exact exceptionAction e
  | barrier b => exact barrierAction b
  | barrierExt b => exact barrierExtAction b
  | sys op => exact systemAgrees op h
  | userSys op => exact userAgrees op h
  | profile op => exact profileAgrees op
  | pac op => exact pacAgrees op
  | query q => exact False.elim ((by decide : CallKind.query ∉ systemProfile.calls) h)
  | debug _ => exact False.elim ((by decide : CallKind.debug ∉ systemProfile.calls) h)
  | failDsbTransaction => exact False.elim ((by decide : CallKind.failDsbTransaction ∉
                                             systemProfile.calls) h)
  | defect d =>
    cases d <;> simp [Call.kind, systemProfile, v1Profile, v1Calls] at h

end
end IsaWitness.Std.UserView.ConcreteSystemCallAgreement
