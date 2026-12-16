/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.ProgramRunUser
public import IsaWitness.Cycle.Proof.L6.L1.ResetRun
/-!
# User-step program-run statements and the generic run theorems (D1746)

Exports `Cycle.Interface.ProgramRunUser` and proves its generic statements: `entryToReturnG`
(strong induction on the rank, as `entryToReturn`) and `stepSplitG` (as `stepSplitGivesFacts`).
-/

public section
namespace IsaWitness.Std.Cycle
set_option autoImplicit false

/-- `seeReset` is D306's boundary reset. -/
theorem seeReset_eq_resetSeeState (s : State) :
    seeReset s = IsaWitness.Cycle.Proof.L6.L1.resetSeeState s := rfl

theorem entryToReturnG : EntryToReturnG := by
  intro step I inRegion rank ret s hsf
  suffices h : ∀ n (s : State), rank s.regs._PC s = n → inRegion s.regs._PC → I s.regs._PC s →
      ∃ k t, RunG step k s t ∧ t.regs._PC = ret ∧ I ret t from
    fun hreg hI => h _ s rfl hreg hI
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s hn hreg hI
    obtain ⟨t, hc, hIt, hor⟩ := hsf _ s hreg rfl hI
    rcases hor with hret | ⟨hreg', hlt⟩
    · exact ⟨1, t, .succ hc (.zero t), hret, hret ▸ hIt⟩
    · obtain ⟨k, t', hrun, hpc, hI'⟩ := ih _ (hn ▸ hlt) t rfl hreg' hIt
      exact ⟨k + 1, t', .succ hc hrun, hpc, hI'⟩

theorem stepSplitG : StepSplitG := by
  intro step I inRegion rank ret Q hS hP hK pc s hreg hpc hIQ
  obtain ⟨hI, hQ⟩ := hIQ
  obtain ⟨t, ht⟩ := hP pc s hreg hpc hI hQ
  obtain ⟨hIt, hor⟩ := hS pc s t hreg hpc hI ht
  exact ⟨t, ht, ⟨hIt, hK s t ht hQ⟩, hor⟩

end IsaWitness.Std.Cycle
