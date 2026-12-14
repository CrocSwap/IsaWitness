/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64Seg1CutPart0
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64Seg1CutPart1
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64Seg1CutPart2
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64Seg1CutPart3
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.UserView.ConcreteSystemWrite.Seg1Parts
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000
public section

theorem
    _root_.IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg1
    (cold : Bool) : InScope (AArch64_AutoGen_ArchitectureReset__seg1 cold) :=
  seg1_part0 cold _ (seg1_part1 cold _ (seg1_part2 cold _ (seg1_part3 cold)))

end
