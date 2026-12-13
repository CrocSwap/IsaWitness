module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Tlb

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# IsaWitness.Std.TlbErrata (L1, ct-1 os-tlb-r3)

TLBI-completion errata as an `InvalidationModel` transformer (Arm ARM content plus the erratum
shape; no OS, no
chip). On an affected core a broadcast TLBI may not have taken full effect at its completing DSB,
and a workaround
issues a further TLBI after that DSB, followed by its own DSB. `trailingTlbiModel base trails`
counts an invalidation
as completed only when it completed under `base` AND an event `ev2` with `trails ev ev2`, issued at
or after `ev`'s
completing DSB, also completed under `base`. Two instances:
* `repeatTlbiModel`: the trailer is the SAME operation (the older Linux `__tlbi` ALTERNATIVE `dsb
ish; tlbi op`);
* `broadcastTrailer`: ANY inner-shareable TLBI by the same issuer (Linux 7.0: `tlbi vale1is, xzr;
dsb ish` after each
  completing `dsb ish`, capability "Broken broadcast TLBI completion").
For every `trails`, the erratum model assumes LESS of the hardware (`archTlbBounded_trailing`) and
asks more of the OS.
-/

namespace IsaWitness.Std.Tlb

set_option autoImplicit false

omit hMF in
/-- The same TLBI operation (everything but the issue and completion times). -/
def TlbiEvent.sameOp (a b : TlbiEvent) : Prop :=
  a.issuer = b.issuer ∧ a.innerShareable = b.innerShareable ∧ a.lastLevelOnly = b.lastLevelOnly ∧
      a.ttl = b.ttl ∧
  a.asid = b.asid ∧ a.vmid = b.vmid ∧ a.vaStart = b.vaStart ∧ a.vaLen = b.vaLen

omit hMF in
/-- **Trailing-TLBI erratum model.** -/
def trailingTlbiModel (base : InvalidationModel) (trails : TlbiEvent → TlbiEvent → Prop) :
    InvalidationModel where
  covers := base.covers
  completedBetween H pe ev t n :=
    base.completedBetween H pe ev t n ∧
    ∃ ev2 ∈ H.tlbiEvents, trails ev ev2 ∧ (∃ c, ev.dsbCompleteTime = some c ∧ c ≤ ev2.issueTime) ∧
      base.completedBetween H pe ev2 t n

omit hMF in
/-- The same operation repeated. -/
def repeatTlbiModel (base : InvalidationModel) : InvalidationModel :=
  trailingTlbiModel base (fun ev ev2 => ev2.sameOp ev)

omit hMF in
/-- Any inner-shareable TLBI by the same issuer. -/
def broadcastTrailer (ev ev2 : TlbiEvent) : Prop := ev2.issuer = ev.issuer ∧ ev2.innerShareable =
    true

theorem hasCompletedCovering_of_trailing {base : InvalidationModel} {trails : TlbiEvent → TlbiEvent
    → Prop} {H : TlbHistory} {pe : PeId} {r : TlbWalkRecord}
    {lvl : TlbLevel} {t n : TlbTime} (h : (trailingTlbiModel base trails).hasCompletedCovering H pe
        r lvl t n) :
    base.hasCompletedCovering H pe r lvl t n := by
  obtain ⟨ev, hm, hc, hb, -⟩ := h
  exact ⟨ev, hm, hc, hb⟩

/-- A completed (event, trailer) pair is a completed invalidation of the erratum model. -/
theorem completed_trailing_of_pair {base : InvalidationModel} {trails : TlbiEvent → TlbiEvent →
    Prop} {H : TlbHistory} {pe : PeId} {ev ev2 : TlbiEvent}
    {t n c : TlbTime} (h2 : ev2 ∈ H.tlbiEvents) (hs : trails ev ev2) (hc : ev.dsbCompleteTime = some
        c)
    (hle : c ≤ ev2.issueTime) (h1 : base.completedBetween H pe ev t n) (h2c : base.completedBetween
        H pe ev2 t n) :
    (trailingTlbiModel base trails).completedBetween H pe ev t n :=
  ⟨h1, ev2, h2, hs, ⟨c, hc, hle⟩, h2c⟩

theorem tableDiscipline_of_trailing {base : InvalidationModel} {trails : TlbiEvent → TlbiEvent →
    Prop} {H : TlbHistory}
    (h : TableDiscipline (trailingTlbiModel base trails) H) : TableDiscipline base H where
  breakBeforeMake := by
    intro t1 t2 tag va e1 e2 hlt h1 h2 hne
    obtain ⟨tBrk, a, b, c, d⟩ := h.breakBeforeMake t1 t2 tag va e1 e2 hlt h1 h2 hne
    exact ⟨tBrk, a, b, c, fun p r leaf hp hs hm hl ht =>
        hasCompletedCovering_of_trailing (d p r leaf hp hs hm hl ht)⟩
  consistentContiguous := h.consistentContiguous
  contextSyncAfterTtbrAsid := h.contextSyncAfterTtbrAsid

theorem provenance_trailing {base : InvalidationModel} {trails : TlbiEvent → TlbiEvent → Prop} {H :
    TlbHistory} {n : TlbTime} {p : PeId} {va : BitVec 64}
    {r : TlbWalkRecord} (h : Provenance base H n p va r) : Provenance (trailingTlbiModel base
        trails) H n p va r := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  exact ⟨a, b, c, d, e, f, fun lr hlr hc => g lr hlr (hasCompletedCovering_of_trailing hc)⟩

/-- The erratum model assumes less of the hardware. -/
theorem archTlbBounded_trailing {base : InvalidationModel} {trails : TlbiEvent → TlbiEvent → Prop}
    {H : TlbHistory} (h : ArchTlbBounded base H) :
    ArchTlbBounded (trailingTlbiModel base trails) H := by
  intro hd
  obtain ⟨hu, hb⟩ := h (tableDiscipline_of_trailing hd)
  exact ⟨hu, fun n p kind va r hr =>
      let ⟨hp, hk⟩ := hb n p kind va r hr; ⟨provenance_trailing hp, hk⟩⟩

end IsaWitness.Std.Tlb
