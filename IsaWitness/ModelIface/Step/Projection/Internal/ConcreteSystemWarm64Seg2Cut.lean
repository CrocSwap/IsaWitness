/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64Seg2CutPart0
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64Seg2CutPart1
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64Seg2CutPart2
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64Seg2CutPart3
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.UserView.ConcreteSystemWrite.Seg2Parts
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000
public section

theorem
    _root_.IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg2
    :
    prop_stmt% @_root_.ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg2 (@InScope) := by
  intro cold
  exact seg2_part0 cold _ (seg2_part1 cold _ (seg2_part2 cold _ (seg2_part3 cold)))

end
