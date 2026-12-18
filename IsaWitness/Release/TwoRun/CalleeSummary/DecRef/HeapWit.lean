/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.ExampleOk
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.ExampleRel
/-!
# `Release.TwoRun.CalleeSummary.DecRef.HeapWit`: heap-level joint witness (D2049, C2 parity)

At one concrete instance, all of the following hold together:
- the Spec's `Local` guard (Entry, owner = `TLS`, another allocated block), with `LowVAs`;
- every field of `Ent.Ok` and `Ent.RetOk` for the trace reading `e`;
- the post `ReleasedX` concludes. The freed heap is related at `mAt` (`released_mach`) and stays
  low, and the return view mirrors it.

So `summary`'s `Ok ∧ RetOk` conjuncts and `ReleasedX`'s antecedent are jointly satisfiable. The
State-level conjuncts are not covered here (`EL0`, `EntryFetch`, `Inv … 0` and a Sail state
whose translation yields this reading). That is the open row N-W1 in
`docs/callee-summary/C3-OPEN.md`, which blocks citation.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export.CalleeSummary.DecRef (Local freed)
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Example
set_option autoImplicit false

theorem heapWit :
    Local Unit geom page [] target [other] () owner [otherRoot] M SP (B + mapSlot) TLS ∧
    LowVAs (bytesOf' geom) ∧ e.Ok ∧ e.RetOk ∧
    let after := freed geom page [] target [other] [otherRoot]
    after.Related ⟨e.mAt M.mem, e.gAt 46⟩ ∧ LowVAs (bytesOf' after) ∧
    (∀ x, bytesOf' after x → e.viewAt 46 x = some (e.mAt M.mem x)) := by
  refine ⟨local_, lowW, ok, ret,
    released_mach ok entry (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
      (by decide +kernel) _, fun x hx => lowW x ?_, fun _ _ => e.viewAt46_mAt ok (fun _ => rfl)⟩
  rcases hx with ⟨c, hc, hr⟩ | ⟨p, hp, hr | ⟨b, hb, hr⟩⟩ | ⟨r, hr', hr⟩
  · simp only [freed, List.mem_singleton] at hc
    subst hc
    exact Or.inl ⟨other, by simp [geom], hr⟩
  · simp only [freed, List.mem_singleton] at hp
    subst hp
    exact Or.inr (Or.inl ⟨page, by simp [geom], Or.inl hr⟩)
  · simp only [freed, List.mem_singleton] at hp
    subst hp
    exact Or.inr (Or.inl ⟨page, by simp [geom], Or.inr ⟨b, hb, hr⟩⟩)
  · exact Or.inr (Or.inr ⟨r, hr', hr⟩)

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Example
