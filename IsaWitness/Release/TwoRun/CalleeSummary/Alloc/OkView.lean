/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Return
/-! N-W1 for C2 (boss D2471/D2472, ct0): a reading's `Ok` transfers to any view that agrees with its
own on the load windows `Ent.loads`; `RetOk` never reads the view. Used to carry `Example.ok`/`ret`
(decided on `some ∘ Example.mem`) to the reading of a concrete `State`, whose view is
`el0ReadByte?`. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open Push.Ent (wr le)
set_option autoImplicit false

namespace Ent

/-- `e` with its entry view replaced by `V'`. -/
abbrev withV (e : Ent) (V' : BitVec 64 → Option (BitVec 8)) : Ent := { e with V := V' }

@[simp] theorem stores_withV (e : Ent) (V' : BitVec 64 → Option (BitVec 8)) :
    (e.withV V').stores = e.stores := rfl

@[simp] theorem loads_withV (e : Ent) (V' : BitVec 64 → Option (BitVec 8)) :
    (e.withV V').loads = e.loads := rfl

@[simp] theorem pc0_withV (e : Ent) (V' : BitVec 64 → Option (BitVec 8)) :
    (e.withV V').pc0 = e.pc0 := rfl

/-- One trace step's view update is pointwise. -/
theorem stepV_congr (e : Ent) (k : Nat) {W W' : BitVec 64 → Option (BitVec 8)} {x : BitVec 64}
    (h : W x = W' x) : e.stepV k W x = e.stepV k W' x := by
  unfold stepV
  split <;> first | exact h | (simp only [wr]; split <;> first | rfl | exact h)

/-- The views of `e` and `e.withV V'` agree at every step at an address where the entry views
agree. -/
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

private theorem shift8 (a : BitVec 64) (j : Nat) :
    a + 8#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (8 + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- **`Ok` transfers** to a view agreeing on the load windows. -/
theorem ok_withV {e : Ent} {V' : BitVec 64 → Option (BitVec 8)} (h : e.Ok) (hv : e.ViewAgree V') :
    (e.withV V').Ok where
  warm := h.warm
  spAl := h.spAl
  spLo := h.spLo
  tlsAl := h.tlsAl
  tlsLo := h.tlsLo
  slotAl := h.slotAl
  slotLo := h.slotLo
  pgAl := h.pgAl
  pgLo := h.pgLo
  baseAl := h.baseAl
  baseLo := h.baseLo
  code := h.code
  pairLo := reads_withV hv (e.tls + 32#64, 16)
    (by simp [loads]) 0 (by simp) (fun j _ => by simp) h.pairLo
  pairHi := reads_withV hv (e.tls + 32#64, 16)
    (by simp [loads]) 8 (by simp) (fun j _ => shift8 _ j) h.pairHi
  page := reads_withV hv (e.slot, 8) (by simp [loads]) 0 (by simp) (fun j _ => by simp) h.page
  head := reads_withV hv (e.pg + 8#64, 8) (by simp [loads]) 0 (by simp) (fun j _ => by simp) h.head
  link := reads_withV hv (e.base, 8) (by simp [loads]) 0 (by simp) (fun j _ => by simp) h.link
  count := reads_withV hv (e.pg + 16#64, 4)
    (by simp [loads]) 0 (by simp) (fun j _ => by simp) h.count
  saved := reads_withV hv (e.sp - 16#64, 8)
    (by simp [loads]) 0 (by simp) (fun j _ => by simp) h.saved
  fp := reads_withV hv (e.sp - 32#64, 16) (by simp [loads]) 0 (by simp) (fun j _ => by simp) h.fp
  lr := reads_withV hv (e.sp - 32#64, 16) (by simp [loads]) 8 (by simp) (fun j _ => shift8 _ j) h.lr
  hb := h.hb
  hl := h.hl

/-- `RetOk` does not read the view. -/
theorem retOk_withV {e : Ent} (V' : BitVec 64 → Option (BitVec 8)) (h : e.RetOk) :
    (e.withV V').RetOk := h

end Ent

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
