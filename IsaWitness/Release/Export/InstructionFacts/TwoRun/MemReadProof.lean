/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemReadProof
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail ArmFull IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 20000

export _root_.IsaWitness.Release.TwoRun (faultPostRel_of_slow)

theorem lowPc : ∃ (pub : List Loc) (mem : Nat → Prop) (I : Regs → Prop)
    (P : State → Prop) (s t : State), SLow ⟨⟨pub, mem, I⟩, P⟩ s t := by
  refine ⟨[.field ._PC], fun _ => True, fun _ => True, fun t => t = start, start, start,
    ⟨?_, rfl, rfl, fun _ _ => rfl, trivial, trivial⟩, rfl, rfl⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  rfl

end IsaWitness.Release.Export.InstructionFacts.TwoRun
