/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Run
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Reading
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.ChosenView
/-!
# `Release.TwoRun.CalleeSummary.DecRef.ChosenView`: `chosen` from a machine image (C3 N-W1)

This is the DecRef analogue of `Alloc.ChosenView` and `Alloc.OkView`.
- `Ent.withV`: `Ok` and `RetOk` transfer to any entry view that agrees on the load windows.
- `ReadingView`: the reading's eight reads (header, the three map-chain slots, owner, head,
  used) see a machine image's bytes. Then `chosen b s` is that image's reading over `s`'s EL0
  view (`chosen_eq_of_view`).
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Translate
open IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export.CalleeSummary.DecRef
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (ViewHolds readLE_of_view)
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open Push.Ent (wr le)
set_option autoImplicit false

namespace Ent

/-- `e` with its entry view replaced by `V'`. -/
abbrev withV (e : Ent) (V' : BitVec 64 → Option (BitVec 8)) : Ent := { e with V := V' }

@[simp] theorem stores_withV (e : Ent) (V' : BitVec 64 → Option (BitVec 8)) :
    (e.withV V').stores = e.stores := rfl

@[simp] theorem loads_withV (e : Ent) (V' : BitVec 64 → Option (BitVec 8)) :
    (e.withV V').loads = e.loads := rfl

/-- One trace step's view update is pointwise. -/
theorem stepV_congr (e : Ent) (k : Nat) {W W' : BitVec 64 → Option (BitVec 8)} {x : BitVec 64}
    (h : W x = W' x) : e.stepV k W x = e.stepV k W' x := by
  unfold stepV
  split <;> first | exact h | (simp only [wr]; split <;> first | rfl | exact h)

/-- The views of `e` and `e.withV V'` agree at every step where the entry views agree. -/
theorem viewAt_withV (e : Ent) (V' : BitVec 64 → Option (BitVec 8)) {x : BitVec 64}
    (h : e.V x = V' x) : ∀ k, e.viewAt k x = (e.withV V').viewAt k x
  | 0 => h
  | k + 1 => stepV_congr e k (viewAt_withV e V' h k)

/-- Agreement of two views on the load windows. -/
def ViewAgree (e : Ent) (V' : BitVec 64 → Option (BitVec 8)) : Prop :=
  ∀ r ∈ e.loads, ∀ j < r.2, e.V (r.1 + BitVec.ofNat 64 j) = V' (r.1 + BitVec.ofNat 64 j)

private theorem reads_withV {e : Ent} {V' : BitVec 64 → Option (BitVec 8)} (hv : e.ViewAgree V')
    {n : Nat} {k : Nat} {a : BitVec 64} {val : BitVec n} (r : BitVec 64 × Nat) (hr : r ∈ e.loads)
    (off : Nat) (hoff : off + n / 8 ≤ r.2)
    (ha : ∀ j < n / 8, a + BitVec.ofNat 64 j = r.1 + BitVec.ofNat 64 (off + j))
    (h : e.Reads k a val) : (e.withV V').Reads k a val := by
  intro j hj
  rw [← viewAt_withV e V' (by rw [ha j hj]; exact hv r hr _ (by omega))]
  exact h j hj

private theorem hi8 (x : BitVec 64) (c d : BitVec 64) (hc : c = d + 8#64) (j : Nat) :
    x - c + BitVec.ofNat 64 j = x - (d + 16#64) + BitVec.ofNat 64 (8 + j) := by
  subst hc
  rw [← BitVec.ofNat_add_ofNat]
  bv_omega

/-- **`Ok` transfers** to a view agreeing on the load windows. -/
theorem ok_withV {e : Ent} {V' : BitVec 64 → Option (BitVec 8)} (h : e.Ok) (hv : e.ViewAgree V') :
    (e.withV V').Ok where
  rc1 := h.rc1
  tag := h.tag
  noObjs := h.noObjs
  pgNz := h.pgNz
  owner := h.owner
  used2 := h.used2
  bAl := h.bAl
  bLo := h.bLo
  spAl := h.spAl
  spLo := h.spLo
  aAl := h.aAl
  aLo := h.aLo
  pgAl := h.pgAl
  pgLo := h.pgLo
  l1Al := h.l1Al
  l1Lo := h.l1Lo
  l2Al := h.l2Al
  l2Lo := h.l2Lo
  codeDec := h.codeDec
  codeMf := h.codeMf
  rcR := reads_withV hv (e.a, 4) (by simp [loads]) 0 (by simp) (fun j _ => by simp) h.rcR
  hiR := reads_withV hv (e.a + 4#64, 4) (by simp [loads]) 0 (by simp) (fun j _ => by simp) h.hiR
  mapR := reads_withV hv (e.b + mapSlot, 8) (by simp [loads]) 0 (by simp) (fun j _ => by simp)
    h.mapR
  l1R := reads_withV hv (e.l1Slot, 8) (by simp [loads]) 0 (by simp) (fun j _ => by simp) h.l1R
  l2R := reads_withV hv (e.l2Slot, 8) (by simp [loads]) 0 (by simp) (fun j _ => by simp) h.l2R
  ownR := reads_withV hv (e.pg, 8) (by simp [loads]) 0 (by simp) (fun j _ => by simp) h.ownR
  headR := reads_withV hv (e.pg + 24#64, 8) (by simp [loads]) 0 (by simp) (fun j _ => by simp)
    h.headR
  usedR := reads_withV hv (e.pg + 16#64, 4) (by simp [loads]) 0 (by simp) (fun j _ => by simp)
    h.usedR
  r20 := reads_withV hv (e.sp - 16#64, 16) (by simp [loads]) 0 (by simp) (fun j _ => by simp)
    h.r20
  r19 := reads_withV hv (e.sp - 16#64, 16) (by simp [loads]) 8 (by simp)
    (fun j _ => hi8 e.sp 8#64 0#64 rfl j) h.r19
  r22 := reads_withV hv (e.sp - 32#64, 16) (by simp [loads]) 0 (by simp) (fun j _ => by simp)
    h.r22
  r21 := reads_withV hv (e.sp - 32#64, 16) (by simp [loads]) 8 (by simp)
    (fun j _ => hi8 e.sp 24#64 16#64 rfl j) h.r21
  r24 := reads_withV hv (e.sp - 48#64, 16) (by simp [loads]) 0 (by simp) (fun j _ => by simp)
    h.r24
  r23 := reads_withV hv (e.sp - 48#64, 16) (by simp [loads]) 8 (by simp)
    (fun j _ => hi8 e.sp 40#64 32#64 rfl j) h.r23
  fp := reads_withV hv (e.sp - 64#64, 16) (by simp [loads]) 0 (by simp) (fun j _ => by simp)
    h.fp
  lr := reads_withV hv (e.sp - 64#64, 16) (by simp [loads]) 8 (by simp)
    (fun j _ => hi8 e.sp 56#64 48#64 rfl j) h.lr

/-- `RetOk` does not read the view. -/
theorem retOk_withV {e : Ent} (V' : BitVec 64 → Option (BitVec 8)) (h : e.RetOk) :
    (e.withV V').RetOk := h

end Ent

/-- The reading's reads see `M`'s bytes in `V`: the header's two words, the map chain's three
slots, and the selected page's owner, local-free head and `used`. -/
structure ReadingView (V : BitVec 64 → Option (BitVec 8)) (M : Mach) (ms : BitVec 64) :
    Prop where
  rc : ViewHolds V M (object M) 4
  hi : ViewHolds V M (object M + 4#64) 4
  map : ViewHolds V M ms 8
  seg : ViewHolds V M (segmentSlot M ms) 8
  pslot : ViewHolds V M (pageSlot M ms) 8
  own : ViewHolds V M (selectedPage M ms) 8
  head : ViewHolds V M (selectedPage M ms + 24#64) 8
  used : ViewHolds V M (selectedPage M ms + 16#64) 4

/-- The reading of the byte map a view induces is `M`'s reading. -/
theorem reading_of_view {M : Mach} {g : Vector (BitVec 64) 31} {sp tls b : BitVec 64}
    {V : BitVec 64 → Option (BitVec 8)} (hg : g = M.gpr) (h : ReadingView V M (b + mapSlot)) :
    reading b ⟨fun x => (V x).getD 0#8, g⟩ sp tls V = reading b M sp tls V := by
  subst hg
  generalize hM' : (⟨fun x => (V x).getD 0#8, M.gpr⟩ : Mach) = M'
  have ho : object M' = object M := by rw [← hM']; rfl
  have hm : mapPointer M' (b + mapSlot) = mapPointer M (b + mapSlot) := by
    rw [← hM']; exact readLE_of_view h.map
  have hss : segmentSlot M' (b + mapSlot) = segmentSlot M (b + mapSlot) := by
    unfold segmentSlot segmentOffset; rw [hm, ho]
  have hsp : segmentPointer M' (b + mapSlot) = segmentPointer M (b + mapSlot) := by
    unfold segmentPointer; rw [hss, ← hM']; exact readLE_of_view h.seg
  have hps : pageSlot M' (b + mapSlot) = pageSlot M (b + mapSlot) := by
    unfold pageSlot pageIndex; rw [hsp, ho]
  have hp : selectedPage M' (b + mapSlot) = selectedPage M (b + mapSlot) := by
    unfold selectedPage; rw [hps, ← hM']; exact readLE_of_view h.pslot
  have rd : ∀ {a : BitVec 64} {n : Nat}, ViewHolds V M a n → readLE M'.mem a n = readLE M.mem a n :=
    fun hv => by rw [← hM']; exact readLE_of_view hv
  have hg' : M'.gpr = M.gpr := by rw [← hM']
  unfold reading
  simp only [hp, hm, hsp, ho, hg', rd h.rc, rd h.hi, rd h.own, rd h.head, rd h.used]

/-- **`chosen` from a machine image**: with `s`'s GPRs `M`'s and the reading's reads seeing
`M`'s bytes, `chosen b s` is `M`'s reading over `s`'s EL0 view. -/
theorem chosen_eq_of_view (b : BitVec 64) (s : State) (M : Mach) (hg : s.regs.gpr = M.gpr)
    (h : ReadingView (el0ReadByte? s) M (b + mapSlot)) :
    chosen b s = reading b M s.regs.SP_EL0
      (IsaWitness.Release.Export.CalleeSummary.Alloc.tpidr s) (el0ReadByte? s) :=
  reading_of_view hg h

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
