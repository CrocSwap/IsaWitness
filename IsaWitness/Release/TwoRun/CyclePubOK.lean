/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CyclePubEnd

/-!
# `Release.TwoRun.CyclePubOK`: public sets for the label-changing instruction step (CT0 A5a)

`CyclePubOK pub`: every per-location premise of `instructionExecute_spair_step` on a label's
public set `pub` (EDSCR, fetch address, ambient, condition flags, mid footprint, end footprint,
no SIMD low half; PC, the end and step reads and `ShouldAdvanceSS` public).

* `cyclePubOK_cyclePubE`: `cyclePubE` (which has every general-purpose register public).
* `CyclePubOK.drop_xFp`, `CyclePubOK.slab_drop`: dropping a written register footprint `xFp d`
  keeps `CyclePubOK` (no register overlaps a location the step needs public).

So every label of a straight-line run that starts at `cyclePubE` and drops each written register
is `CyclePubOK`. Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun (fetchAddrFp condFp midRestFp endFp endReads ssReads)
set_option autoImplicit false

/-- The per-location premises of the instruction step on a public set. -/
structure CyclePubOK (pub : List Loc) : Prop where
  no : ∀ l ∈ pub, (Loc.bBitVec_32 ._EDSCR).overlaps l = false
  fpA : ∀ l ∈ pub, l ∈ fetchAddrFp ∨ ∀ w ∈ fetchAddrFp, w.overlaps l = false
  amb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false
  cond : ∀ l ∈ pub, ∀ v ∈ condFp, v.overlaps l = false
  rest : ∀ l ∈ pub, l ∈ midRestFp ∨ ∀ v ∈ midRestFp, v.overlaps l = false
  vlow : ∀ l ∈ pub, Forms.TwoRun.isVlow l = false
  fpE : ∀ l ∈ pub, l ∈ endFp ∨ ∀ w ∈ endFp, w.overlaps l = false
  pc : Loc.field ._PC ∈ pub
  reads : ∀ l ∈ endReads, l ∈ pub
  en : ∀ l ∈ ssReads, l ∈ pub
  ss : Loc.field .ShouldAdvanceSS ∈ pub

/-- `cyclePubE` (every general-purpose register public) meets the premises. -/
theorem cyclePubOK_cyclePubE : CyclePubOK cyclePubE := by
  obtain ⟨hno, hfpA, hamb, hcond, hrest, hvl, hfpE, hreads, hen, hss, -⟩ := cyclePubE_joint
  exact ⟨hno, hfpA, hamb, hcond, hrest, hvl, hfpE, by decide, hreads, hen, hss⟩

/-- No general-purpose register overlaps a location the step requires public. -/
theorem gpr_misses_required : ∀ i : Fin 31,
    (Loc.gpr i).overlaps (Loc.field ._PC) = false ∧
    (∀ l ∈ endReads, (Loc.gpr i).overlaps l = false) ∧
    (∀ l ∈ ssReads, (Loc.gpr i).overlaps l = false) ∧
    (Loc.gpr i).overlaps (Loc.field .ShouldAdvanceSS) = false := by
  decide

/-- A location no general-purpose register overlaps survives dropping a register footprint. -/
theorem mem_drop_xFp {pub : List Loc} (d : BitVec 5) {l : Loc}
    (hl : ∀ i : Fin 31, (Loc.gpr i).overlaps l = false) (hp : l ∈ pub) :
    l ∈ pub.filter (fun l => (LdstKit.xFp d).all (fun w => !w.overlaps l)) := by
  refine List.mem_filter.2 ⟨hp, ?_⟩
  unfold LdstKit.xFp
  split
  · simp [hl]
  · rfl

/-- Dropping a written register footprint keeps `CyclePubOK`. -/
theorem CyclePubOK.drop_xFp {pub : List Loc} (h : CyclePubOK pub) (d : BitVec 5) :
    CyclePubOK (pub.filter (fun l => (LdstKit.xFp d).all (fun w => !w.overlaps l))) := by
  have hs : ∀ l, l ∈ pub.filter (fun l => (LdstKit.xFp d).all (fun w => !w.overlaps l)) →
      l ∈ pub := fun l hl => (List.mem_filter.1 hl).1
  exact ⟨fun l hl => h.no l (hs l hl), fun l hl => h.fpA l (hs l hl),
    fun l hl => h.amb l (hs l hl), fun l hl => h.cond l (hs l hl),
    fun l hl => h.rest l (hs l hl), fun l hl => h.vlow l (hs l hl),
    fun l hl => h.fpE l (hs l hl),
    mem_drop_xFp d (fun i => (gpr_misses_required i).1) h.pc,
    fun l hl => mem_drop_xFp d (fun i => (gpr_misses_required i).2.1 l hl) (h.reads l hl),
    fun l hl => mem_drop_xFp d (fun i => (gpr_misses_required i).2.2.1 l hl) (h.en l hl),
    mem_drop_xFp d (fun i => (gpr_misses_required i).2.2.2) h.ss⟩

/-- The same for a label: `S.drop (xFp d)` keeps `CyclePubOK` of the public set. -/
theorem CyclePubOK.slab_drop {S : SLab} (h : CyclePubOK S.lab.pub) (d : BitVec 5) :
    CyclePubOK (S.drop (LdstKit.xFp d)).lab.pub :=
  h.drop_xFp d

end IsaWitness.Release.TwoRun
