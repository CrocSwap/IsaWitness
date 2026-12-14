/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAgreement
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemUnallocatedAgreement
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
public section

theorem Leaf.ArmFull.Functions.AArch64_UnallocatedSysRegAccess {direct : List Loc}
    (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (read : Bool) (t : Int) :
    Agreement direct
        (_root_.ArmFull.Functions.AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm read t) :=
      by
  unfold _root_.ArmFull.Functions.AArch64_UnallocatedSysRegAccess
  repeat' scoped_system_step direct leaf
      IsaWitness.Std.UserView.ConcreteSystemUnallocatedAgreement.Leaf member
    (fail "the unallocated action reads from the shared system scope")


end
end IsaWitness.Std.UserView.ConcreteSystemUnallocatedAgreement
