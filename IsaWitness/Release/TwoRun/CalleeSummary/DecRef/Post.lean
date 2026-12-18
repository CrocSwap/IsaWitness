/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Reading
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Rooted
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.TraceMem
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HeapMirror
public import IsaWitness.Release.Export.SeeResetView
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Post`: the Local path meets `ReleasedX` (D2309 C3)

At the return the EL0 view is `mAt m` on every heap byte (`viewAt46_mAt`), and the seven stores
are the saved-register frame (private stack) and the local-free push of the target's block
(`[pg + 24] := a`, `[a] := head`, `[pg + 16] := used - 1`), so `released` gives the freed heap
(`released_at`). The trace's data equal the heap's through `reading_agree`.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Release.Export
open IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export.CalleeSummary.DecRef
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
set_option autoImplicit false

namespace Ent
variable (e : Ent)

theorem viewAt46_eq : e.viewAt 46 =
    Push.Ent.wr (Push.Ent.wr (Push.Ent.wr (Push.Ent.wr (Push.Ent.wr (Push.Ent.wr (Push.Ent.wr e.V
      (e.sp - 64#64) 16 (Push.Ent.le (e.g0[30] ++ e.g0[29])))
      (e.sp - 48#64) 16 (Push.Ent.le (e.g0[23] ++ e.g0[24])))
      (e.sp - 32#64) 16 (Push.Ent.le (e.g0[21] ++ e.g0[22])))
      (e.sp - 16#64) 16 (Push.Ent.le (e.g0[19] ++ e.g0[20])))
      (e.pg + 24#64) 8 (Push.Ent.le e.a))
      e.a 8 (Push.Ent.le e.head))
      (e.pg + 16#64) 4 (Push.Ent.le (e.used - 1#32)) := rfl

/-- **At the return the view is `mAt m`** wherever the entry view mirrors `m` outside `foot`. -/
theorem viewAt46_mAt (h : e.Ok) {m : ByteMap} {x : BitVec 64}
    (hm : ¬ e.foot x → e.V x = some (m x)) : e.viewAt 46 x = some (e.mAt m x) := by
  have sl := h.spLo
  have al := h.aLo
  have pl := h.pgLo
  have nf : ∀ {va : BitVec 64} {k : Nat}, k ≤ 2 ^ 64 → ¬ (x - va).toNat < k →
      ¬ KitMem.InFootX va k x := fun hk h hf => h ((Push.Ent.lt_iff_inFoot hk).2 hf)
  rw [viewAt46_eq, mAt, mStack]
  refine Push.wr_writeLE (by bv_omega) (fun j _ => rfl) (fun hA => ?_)
  refine Push.wr_writeLE (by bv_omega) (fun j _ => rfl) (fun hB => ?_)
  refine Push.wr_writeLE (by bv_omega) (fun j _ => rfl) (fun hC => ?_)
  refine Push.wr_writeLE (by bv_omega) (fun j _ => rfl) (fun hD => ?_)
  refine Push.wr_writeLE (by bv_omega) (fun j _ => rfl) (fun hE => ?_)
  refine Push.wr_writeLE (by bv_omega) (fun j _ => rfl) (fun hF => ?_)
  refine Push.wr_writeLE (by bv_omega) (fun j _ => rfl) (fun hG => ?_)
  apply hm
  rintro ⟨r, hr, hf⟩
  simp only [Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nf (by decide) hG hf
  · exact nf (by decide) hF hf
  · exact nf (by decide) hE hf
  · exact nf (by decide) hD hf
  · exact nf (by decide) hC hf
  · exact nf (by decide) hB hf
  · exact nf (by decide) hA hf

end Ent

/-- **The released heap at `mAt`**, from the trace data's agreement with an `Entry` reading. -/
theorem released_mach {α : Type} {e : Ent} (hok : e.Ok) {heap : Heap α} {pg : Page}
    {rest : List Page} {target : Cell α} {restCells : List (Cell α)} {value : α} {owner : Root}
    {tail : List Root} {M : Mach} {sp mapSlot : BitVec 64}
    (he : Entry heap pg rest target restCells value owner tail M sp mapSlot)
    (hA : e.a = target.base) (hP : e.pg = pg.base) (hS : e.sp = sp)
    (hH : e.head = pg.localFree.headD 0#64)
    (hU : e.used.toNat = (pg.allocated restCells).length + 1) (g : Vector (BitVec 64) 31) :
    (freed heap pg rest target restCells tail).Related ⟨e.mAt M.mem, g⟩ := by
  have tm : target ∈ heap.cells := by rw [he.2.2.1]; exact List.mem_cons_self
  have he0 := he
  obtain ⟨rel, pages, -⟩ := he
  have pm : pg ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have old := rel.pages pg pm
  have fits := target.spec.request.fits
  have hdr := target.spec.request.layout.headerFits
  have mf := old.metadataFits
  obtain ⟨r, hr, -, req⟩ := rel.pageMetadata pg pm
  have dis := rel.cellsPrivate target tm r hr
  rw [req] at dis
  simp only [Region.Disjoint, Heap.cellRegion, Page.metadata] at dis
  obtain ⟨sl1, sl2⟩ := hok.spLo
  have al := hok.aLo
  have pl := hok.pgLo
  refine released he0 (e.mStack M.mem) (fun x away => ?_) ?_
  · have h := away _ List.mem_cons_self
    simp only [InRegion] at h
    rw [← hS] at h
    show e.mStack M.mem x = M.mem x
    have t64 : (e.sp - 64#64).toNat = e.sp.toNat - 64 := by bv_omega
    have t48 : (e.sp - 48#64).toNat = e.sp.toNat - 48 := by bv_omega
    have t32 : (e.sp - 32#64).toNat = e.sp.toNat - 32 := by bv_omega
    have t16 : (e.sp - 16#64).toNat = e.sp.toNat - 16 := by bv_omega
    unfold Ent.mStack
    rw [writeLE_out _ _ _ _ (by omega), writeLE_out _ _ _ _ (by omega),
      writeLE_out _ _ _ _ (by omega), writeLE_out _ _ _ _ (by omega)]
  · have p16 : (e.pg + 16#64).toNat = e.pg.toNat + 16 := by bv_omega
    have p24 : (e.pg + 24#64).toNat = e.pg.toNat + 24 := by bv_omega
    rw [← hA, ← hP] at dis
    have ha8 : e.a.toNat + 8 ≤ e.pg.toNat ∨ e.pg.toNat + 32 ≤ e.a.toNat := by omega
    rw [← hA, ← hP, ← hH]
    refine ⟨?_, ?_, ?_, fun x away => ?_⟩
    · show readLE (e.mAt M.mem) (e.pg + 24#64) 8 = e.a
      unfold Ent.mAt
      rw [readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega),
        readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega),
        readLE_writeLE _ _ _ _ (by omega)]
    · show readLE (e.mAt M.mem) e.a 8 = e.head
      unfold Ent.mAt
      rw [readLE_writeLE_disjoint _ _ _ _ _ _ (by omega) (by omega),
        readLE_writeLE _ _ _ _ (by omega)]
    · show (readLE (e.mAt M.mem) (e.pg + 16#64) 4).toNat = _
      unfold Ent.mAt
      rw [readLE_writeLE _ _ _ _ (by omega)]
      bv_omega
    · have h1 := away _ List.mem_cons_self
      have h2 := away _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h3 := away _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [InRegion] at h1 h2 h3
      show e.mAt M.mem x = e.mStack M.mem x
      unfold Ent.mAt
      rw [writeLE_out _ _ _ _ (by omega), writeLE_out _ _ _ _ (by omega),
        writeLE_out _ _ _ _ (by omega)]


/-- **The Local path's post**: every low entry reading is released at the return. -/
theorem released_at [IsaWitness.ModelIface.Step.StepFacts] (α : Type) {b : BitVec 64} {s t : State}
    (hok : (chosen b s).Ok)
    (h46 : Inv (chosen b s) s 46 t) : ReleasedX α (b + mapSlot) s t := by
  intro heap pg rest target restCells value owner tail m low mir he
  have eq : chosen b s = reading b (machOf s m) s.regs.SP_EL0
      (IsaWitness.Release.Export.CalleeSummary.Alloc.tpidr s) (el0ReadByte? s) := by
    show reading b ⟨fun x => (el0ReadByte? s x).getD 0#8, (machOf s m).gpr⟩ _ _ _ = _
    refine reading_agree b he _ _ (fun x hx => ?_)
    show (el0ReadByte? s x).getD 0#8 = m x
    rw [mir x hx]
    rfl
  have x0 := x0Base he
  have he0 := he
  have tm : target ∈ heap.cells := by rw [he.2.2.1]; exact List.mem_cons_self
  obtain ⟨rel, pages, cells, onPage, -, -, -, -, -, -, -, -, -, -, sel, -⟩ := he
  have pm : pg ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have old := rel.pages pg pm
  have hA : (chosen b s).a = target.base := by rw [eq]; exact x0
  have hP : (chosen b s).pg = pg.base := by rw [eq]; exact sel
  have hS : (chosen b s).sp = s.regs.SP_EL0 := by rw [eq]; rfl
  have hH : (chosen b s).head = pg.localFree.headD 0#64 := by
    rw [eq]
    show readLE m (selectedPage (machOf s m) (b + mapSlot) + 24#64) 8 = _
    rw [sel]
    exact old.localHead
  have hU : (chosen b s).used.toNat = (pg.allocated restCells).length + 1 := by
    rw [eq]
    show (readLE m (selectedPage (machOf s m) (b + mapSlot) + 16#64) 4).toNat = _
    rw [sel]
    have u := old.used
    rw [cells] at u
    refine u.trans ?_
    simp only [Page.allocated, List.filter_cons, onPage, beq_self_eq_true, ite_true,
      List.length_cons]
  have hV : (chosen b s).V = el0ReadByte? s := rfl
  generalize chosen b s = e at hok h46 hA hP hS hH hU hV
  refine ⟨e.mAt m, fun x hx => ?_, ?_⟩
  · rw [← SeeResetView.el0ReadByte?_seeReset, h46.view x (low x hx)]
    exact e.viewAt46_mAt hok (fun _ => by rw [hV]; exact mir x hx)
  exact released_mach hok he0 hA hP hS hH hU t.regs.gpr

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
