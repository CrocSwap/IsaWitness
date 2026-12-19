/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunEntryFetch
import IsaWitness.Release.Instruction.Atomic.Synthetic.Fetch

public section
namespace IsaWitness.Release.Export.TwoRunEntryFetch
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false

/-- Both premises hold for the same model state, PC and descriptor. -/
theorem fetchInputs : ∃ (s : State) (c : Cfg) (acc : AccessDescriptor),
    ifetchAcc s = some acc ∧ InScope s s.regs._PC acc c := by
  obtain ⟨c, a, h, _⟩ := mappedFetch
  refine ⟨st, c, a, h.hacc, ?_⟩
  cases h.tr <;> assumption

theorem widthInputs : ∃ (s : State) (va : BitVec 64) (c : Cfg), cfgAt s va = some c := by
  obtain ⟨s,c,_,_,scope⟩ := fetchInputs
  exact ⟨s,s.regs._PC,c,scope.cfg⟩

end IsaWitness.Release.Export.TwoRunEntryFetch
end
