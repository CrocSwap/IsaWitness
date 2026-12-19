module
public import IsaWitness.Cycle.Proof.User.Effects.TrailingInvalidation
public import IsaWitness.Cycle.Proof.User.Effects.Tlb

@[expose] public section

/-!
# Invalidation completion under errata

A broadcast invalidation may require a further invalidation after the first
completion barrier. The second event must also complete under the base model.
`repeatTlbiModel` requires a repeat of the same operation. `broadcastTrailer`
accepts any inner-shareable invalidation from the same issuer.

`archTlbBounded_trailing` proves the weaker hardware bound for any trailer relation.
The choice of relation remains an input.
-/

namespace IsaWitness.Std.Tlb

set_option autoImplicit false

theorem hasCompletedCovering_of_trailing {base : InvalidationModel}
    {trails : TlbiEvent → TlbiEvent → Prop} {H : TlbHistory} {pe : PeId} {r : TlbWalkRecord}
    {lvl : TlbLevel} {t n : TlbTime} (h : (trailingTlbiModel base trails).hasCompletedCovering H pe
    r lvl t n) :
    base.hasCompletedCovering H pe r lvl t n := by
  obtain ⟨ev, hm, hc, hb, -⟩ := h
  exact ⟨ev, hm, hc, hb⟩

/-- A completed (event, trailer) pair is a completed invalidation of the erratum model. -/
theorem completed_trailing_of_pair {base : InvalidationModel}
    {trails : TlbiEvent → TlbiEvent → Prop} {H : TlbHistory} {pe : PeId} {ev ev2 : TlbiEvent}
    {t n c : TlbTime} (h2 : ev2 ∈ H.tlbiEvents) (hs : trails ev ev2) (hc : ev.dsbCompleteTime = some
    c)
    (hle : c ≤ ev2.issueTime) (h1 : base.completedBetween H pe ev t n) (h2c : base.completedBetween
    H pe ev2 t n) :
    (trailingTlbiModel base trails).completedBetween H pe ev t n :=
  ⟨h1, ev2, h2, hs, ⟨c, hc, hle⟩, h2c⟩

theorem tableDiscipline_of_trailing {base : InvalidationModel}
    {trails : TlbiEvent → TlbiEvent → Prop} {H : TlbHistory}
    (h : TableDiscipline (trailingTlbiModel base trails) H) : TableDiscipline base H where
  breakBeforeMake := by
    intro t1 t2 tag va e1 e2 hlt h1 h2 hne
    obtain ⟨tBrk, a, b, c, d⟩ := h.breakBeforeMake t1 t2 tag va e1 e2 hlt h1 h2 hne
    exact ⟨tBrk, a, b, c, fun p r leaf hp hs hm hl ht => hasCompletedCovering_of_trailing (d p r
    leaf hp hs hm hl ht)⟩
  consistentContiguous := h.consistentContiguous
  contextSyncAfterTtbrAsid := h.contextSyncAfterTtbrAsid

theorem provenance_trailing {base : InvalidationModel}
    {trails : TlbiEvent → TlbiEvent → Prop} {H : TlbHistory} {n : TlbTime} {p : PeId}
    {va : BitVec 64}
    {r : TlbWalkRecord} (h : Provenance base H n p va r) :
    Provenance (trailingTlbiModel base trails) H n p va r := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  exact ⟨a, b, c, d, e, f, fun lr hlr hc => g lr hlr (hasCompletedCovering_of_trailing hc)⟩

/-- The erratum model assumes less of the hardware. -/
theorem archTlbBounded_trailing {base : InvalidationModel}
    {trails : TlbiEvent → TlbiEvent → Prop} {H : TlbHistory} (h : ArchTlbBounded base H) :
    ArchTlbBounded (trailingTlbiModel base trails) H := by
  intro hd
  obtain ⟨hu, hb⟩ := h (tableDiscipline_of_trailing hd)
  exact ⟨hu, fun n p kind va r hr =>
    let ⟨hp, hk⟩ := hb n p kind va r hr; ⟨provenance_trailing hp, hk⟩⟩

end IsaWitness.Std.Tlb
