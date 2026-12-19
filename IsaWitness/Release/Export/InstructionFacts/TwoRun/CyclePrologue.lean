/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CyclePrologue
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 20000

export _root_.IsaWitness.Release.TwoRun (cycleDraws_spair)
export _root_.IsaWitness.Release.TwoRun (resetCheck_spair)

theorem drawFacts : ModelFacts.Model.EndOfDecode.Facts := inferInstance

theorem resetLabel : ∃ (_ : Event → Event) (S : SLab) (_ : SLab),
    ∀ s, S.sinv s → BttNotReset s.regs := by
  let S : SLab := ⟨⟨[.field ._PC], fun _ => True, fun _ => True⟩, fun s => s = start⟩
  refine ⟨id, S, S, fun s hs => ?_⟩
  change s = start at hs
  subst s
  intro h
  cases h

end IsaWitness.Release.Export.InstructionFacts.TwoRun
