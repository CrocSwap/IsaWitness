/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Result
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Trace
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Agreement
/-! Logical heap permissions for the data addresses used by the warm trace. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export.CalleeSummary.Alloc Rep
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
open IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

private theorem inside {P : BitVec 64 → Prop} {r : Region}
    (wf : r.WellFormed) (ok : ∀ j < r.bytes, P (r.base + BitVec.ofNat 64 j))
    {a : BitVec 64} {n : Nat} (le : r.base.toNat ≤ a.toNat)
    (endAt : a.toNat + n ≤ r.base.toNat + r.bytes) :
    ∀ j < n, P (a + BitVec.ofNat 64 j) := by
  intro j hj
  unfold Region.WellFormed at wf
  have he : a + BitVec.ofNat 64 j =
      r.base + BitVec.ofNat 64 (a.toNat + j - r.base.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
    omega
  rw [he]
  exact ok _ (by omega)

theorem accesses {α : Type} {H : Heap α} {root : Root} {caller : List Root}
    {p : Page} {rest : List Page} {spec : ScalarCtor α} {m : ByteMap} {s : State}
    {lb : BitVec 64} (entry : Entry H root caller p rest spec (machOf s m) s.regs.SP_EL0 (tpidr s))
    (mir : Mirrors s m (bytesOf' H)) (ok : (chosen lb s).Ok) :
    ∀ r ∈ (chosen lb s).loads ++ (chosen lb s).stores, ∀ i < r.2,
      H.permissions.readable (r.1 + BitVec.ofNat 64 i) ∧
      H.permissions.writable (r.1 + BitVec.ofNat 64 i) := by
  let e := chosen lb s
  have eq : e = reading (machOf s m) s.regs.SP_EL0 (tpidr s) (el0ReadByte? s) lb := by
    apply reading_agree entry
    intro x hx
    simp only [mir x hx]
    rfl
  obtain ⟨rel, -, -, pages, -, -, -, -, sel, ⟨u, hu, -, cu⟩, ⟨v, hv, -, cv⟩,
    ⟨w, hw, -, cw⟩, -⟩ := entry
  have pm : p ∈ H.pages := by rw [pages]; exact List.mem_cons_self
  have old := rel.pages p pm
  have pg : e.pg = p.base := by rw [eq]; exact sel
  have hd : e.base = p.active.headD 0#64 := by
    rw [eq]
    simp only [reading, sel, old.activeHead]
  have bm : e.base ∈ p.blocks := by
    apply old.partition.mem_iff.mp
    have nz : e.base ≠ 0#64 := ok.warm
    cases h : p.active with
    | nil => rw [h] at hd; exact False.elim (nz hd)
    | cons b bs => rw [h, List.headD_cons] at hd; simp [hd]
  let P := fun x => H.permissions.readable x ∧ H.permissions.writable x
  have priv (a : PrivateRegion) (ha : a ∈ H.privateRegions) :=
    @inside P a.region (rel.privateBounds a ha) (fun i hi =>
      ⟨rel.privateReadable a ha i hi, rel.privateWritable a ha i hi⟩)
  have md := @inside P p.metadata old.metadataBounds (fun i hi =>
    ⟨old.metadataReadable i hi, old.metadataWritable i hi⟩)
  have blk := @inside P (p.block e.base) (old.geometry _ bm).2.2.2 (fun i hi =>
    ⟨old.blockReadable _ bm i hi, old.blockWritable _ bm i hi⟩)
  have sa : u.region.Contains ⟨e.sp - 32#64, 32⟩ := cu
  have ta : v.region.Contains ⟨e.tls + 32#64, 16⟩ := cv
  have ca : w.region.Contains ⟨e.slot, 8⟩ := by rw [eq]; exact cw
  have sp : 32 ≤ e.sp.toNat := ok.spLo.1
  have s16 : (e.sp - 16#64).toNat = (e.sp - 32#64).toNat + 16 := by
    bv_omega
  have p8 := toNat_add_ofNat (a := p.base) (j := 8)
    (by rw [← pg]; have : e.pg.toNat + 20 ≤ 2^55 := ok.pgLo; omega)
  have p16 := toNat_add_ofNat (a := p.base) (j := 16)
    (by rw [← pg]; have : e.pg.toNat + 20 ≤ 2^55 := ok.pgLo; omega)
  have b4 := toNat_add_ofNat (a := e.base) (j := 4)
    (by have : e.base.toNat + 8 ≤ 2^55 := ok.baseLo; omega)
  have := old.metadataFits
  have := old.usableHeader
  simp only [Region.Contains] at sa ta ca
  intro r hr
  change r ∈ e.loads ++ e.stores at hr
  simp only [Ent.loads, Ent.stores, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, pg] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact priv v hv ta.1 ta.2
  · exact priv w hw ca.1 ca.2
  · apply md <;> simp only [Page.metadata] <;> omega
  · apply blk <;> simp only [Page.block] <;> omega
  · apply md <;> simp only [Page.metadata] <;> omega
  · apply priv u hu <;> simp only <;> omega
  · apply priv u hu <;> simp only <;> omega
  · apply priv u hu <;> simp only <;> omega
  · apply priv u hu <;> simp only <;> omega
  · apply priv v hv <;> simp only <;> omega
  · apply blk <;> simp only [Page.block] <;> omega
  · apply md <;> simp only [Page.metadata] <;> omega
  · apply md <;> simp only [Page.metadata] <;> omega
  · apply blk <;> simp only [Page.block] <;> omega

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
