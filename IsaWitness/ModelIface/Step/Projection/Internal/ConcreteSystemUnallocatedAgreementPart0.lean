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

theorem Leaf.ArmFull.Functions.HaveFGTExt {direct : List Loc} (u : Unit) :
    Agreement direct (_root_.ArmFull.Functions.HaveFGTExt u) := by
  unfold _root_.ArmFull.Functions.HaveFGTExt
  repeat' scoped_system_step direct leaf
      IsaWitness.Std.UserView.ConcreteSystemUnallocatedAgreement.Leaf member
    (fail "HaveFGTExt reads from the shared system scope")

theorem Leaf.ArmFull.Functions.HaveIDSExt {direct : List Loc} (u : Unit) :
    Agreement direct (_root_.ArmFull.Functions.HaveIDSExt u) := by
  unfold _root_.ArmFull.Functions.HaveIDSExt
  repeat' scoped_system_step direct leaf
      IsaWitness.Std.UserView.ConcreteSystemUnallocatedAgreement.Leaf member
    (fail "HaveIDSExt reads from the shared system scope")

end
end IsaWitness.Std.UserView.ConcreteSystemUnallocatedAgreement
