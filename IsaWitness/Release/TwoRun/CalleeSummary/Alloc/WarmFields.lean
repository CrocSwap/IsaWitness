/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.EntryFields
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.FinalFields
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.V2

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Std IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle
open IsaWitness.Release.Export.UserCallView
set_option autoImplicit false

/-- The allocation BL at index 25 returns to word 26 of isCanonical, outside every
warm PC, including the zero-step case. The common load base cancels modulo 2^64. -/
theorem alloc_site_outside (lb : VA) :
    ¬ (summaryV2 Unit lb).Region (lb + 0x1de4d8#64) := by
  rintro ⟨k, hk, he⟩
  change lb + 0x1de4d8#64 = (summaryV2 Unit lb).entry + BitVec.ofNat 64 (4*k) at he
  rw [summaryV2_entry, BitVec.add_assoc] at he
  unfold warmLen at hk
  unfold entryV2 at he
  bv_omega

/-- A represented direct page with a nonzero head determines the machine's result and
updated fields. The no-wrap and separation bounds follow from the entry page itself. -/
theorem result_at [IsaWitness.ModelIface.Step.StepFacts]
    (lb : VA) (s t : State) {heap a nx : VA} {q : Meta.PageS}
    (size : (userCallView s).gpr 0 = 40#64)
    (tls : Meta.rd64 (userCallView s).toView (addr (userCallView s).tpidr 40) = some heap)
    (slot : Meta.rd64 (userCallView s).toView (addr heap 320) = some q.g.base)
    (page : Meta.PageMeta (userCallView s).toView q.g q.free q.loc q.alloc)
    (head : Meta.rd64 (userCallView s).toView (addr q.g.base 8) = some a)
    (nz : a ≠ 0#64) (link : Meta.rd64 (userCallView s).toView a = some nx)
    (ok : (chosen lb s).Ok) (last : Inv (chosen lb s) s 27 t) :
    (∃ tail, q.free = a :: tail) ∧ (userCallView t).gpr 0 = a ∧
    Meta.rd64 (userCallView t).toView (addr q.g.base 8) = some nx ∧
    IsaWitness.Std.UserView.Abi.readLE (userCallView t).toView (addr q.g.base 16) 4 =
      some (q.alloc.length + 1) ∧
    IsaWitness.Std.UserView.Abi.readLE (userCallView t).toView (addr a 4) 2 = some 40 := by
  obtain ⟨hs, _, pg, base, next, count⟩ := chosen_fields lb s size tls slot page head nz link
  obtain ⟨active, sep⟩ := page.active_head nz head
  have bound := page.used_bound
  have fields := finalFields ok last (by rw [pg, base]; omega) hs (by rw [count]; omega)
  rw [pg, base, next, count] at fields
  exact ⟨active, fields⟩

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
end
