/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Result
/-! `chosen b s` from a machine image (D2472). When the EL0 byte view of `s` holds a machine
image `M`'s bytes at the reading's loads (`ReadingView`) and `s`'s GPRs are `M`'s, the entry
data read from `s` is `reading M` over `s`'s view (`chosen_eq_of_view`). Model-free: only
`el0ReadByte?`, the GPRs, `SP_EL0` and `tpidr` of `s` appear. -/
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Translate
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export.CalleeSummary.Alloc Rep
set_option autoImplicit false

/-- The view `V` holds `M`'s bytes on `[a, a + n)`. -/
def ViewHolds (V : BitVec 64 → Option (BitVec 8)) (M : Mach) (a : BitVec 64) (n : Nat) :
    Prop :=
  ∀ j < n, V (a + BitVec.ofNat 64 j) = some (M.mem (a + BitVec.ofNat 64 j))

/-- The reading's loads see `M`'s bytes in `V`: the thread pair, the page slot, the page's
free-list head and used count, and (for a nonempty free list) the head block's next pointer. -/
structure ReadingView (V : BitVec 64 → Option (BitVec 8)) (M : Mach) (tls : BitVec 64) :
    Prop where
  pair : ViewHolds V M (tls + 32#64) 16
  slot : ViewHolds V M (pageSlot M tls) 8
  head : ViewHolds V M (page M tls + 8#64) 8
  count : ViewHolds V M (page M tls + 16#64) 4
  next : readLE M.mem (page M tls + 8#64) 8 ≠ 0#64 →
    ViewHolds V M (readLE M.mem (page M tls + 8#64) 8) 8

theorem readLE_of_view {V : BitVec 64 → Option (BitVec 8)} {M : Mach} {a : BitVec 64}
    {n : Nat} (h : ViewHolds V M a n) :
    readLE (fun x => (V x).getD 0#8) a n = readLE M.mem a n :=
  readLE_congr fun j hj => by rw [h j hj]; rfl

/-- The reading of the byte map a view induces is `M`'s reading. -/
theorem reading_of_view {M : Mach} {g : Vector (BitVec 64) 31} {sp tls lb : BitVec 64}
    {V : BitVec 64 → Option (BitVec 8)} (hg : g = M.gpr) (h : ReadingView V M tls) :
    reading ⟨fun x => (V x).getD 0#8, g⟩ sp tls V lb = reading M sp tls V lb := by
  subst hg
  have pair : threadPair ⟨fun x => (V x).getD 0#8, M.gpr⟩ tls = threadPair M tls :=
    readLE_of_view h.pair
  have slot : pageSlot ⟨fun x => (V x).getD 0#8, M.gpr⟩ tls = pageSlot M tls := by
    unfold pageSlot heapBase
    rw [pair]
    rfl
  have p : page ⟨fun x => (V x).getD 0#8, M.gpr⟩ tls = page M tls := by
    unfold page
    rw [slot]
    exact readLE_of_view h.slot
  have hd := readLE_of_view h.head
  have used := readLE_of_view h.count
  simp only [reading, pair, p]
  change _ = (⟨M.gpr, sp, tls, threadPair M tls, page M tls,
    readLE M.mem (page M tls + 8#64) 8, _, readLE M.mem (page M tls + 16#64) 4, V, lb⟩ : Ent)
  rw [hd, used]
  by_cases h0 : readLE M.mem (page M tls + 8#64) 8 = 0#64
  · simp [h0]
  · simp only [h0, ↓reduceIte, readLE_of_view (h.next h0)]

/-- **`chosen` from a machine image** (D2472): with `s`'s GPRs `M`'s and the reading's loads
seeing `M`'s bytes, `chosen b s` is `M`'s reading over `s`'s EL0 view, at load base `b`. -/
theorem chosen_eq_of_view (b : BitVec 64) (s : State) (M : Mach) (hg : s.regs.gpr = M.gpr)
    (h : ReadingView (el0ReadByte? s) M (tpidr s)) :
    chosen b s = reading M s.regs.SP_EL0 (tpidr s) (el0ReadByte? s) b :=
  reading_of_view hg h

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
