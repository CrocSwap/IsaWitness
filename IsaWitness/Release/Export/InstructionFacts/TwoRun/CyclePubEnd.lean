/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CyclePubEnd
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail ArmFull IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 20000

export _root_.IsaWitness.Release.TwoRun (cyclePub_sub_E)

theorem pcInCycle : ∃ l, l ∈ cyclePub := ⟨.field ._PC, by decide⟩

export _root_.IsaWitness.Release.TwoRun (cyclePubE_joint)

end IsaWitness.Release.Export.InstructionFacts.TwoRun
