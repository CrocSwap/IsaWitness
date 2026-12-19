/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Cache.ZeroRangeCut

@[expose] public section

/-! # User Lane L3B (`M7 DcZvaV3`): `ZeroPrefixImage` + `ZeroRangeAppend` -/

namespace IsaWitness.Cycle.Proof.User.Cache
open IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

/-- Two zero-value write logs with identical address sequences are equal. -/
theorem eq_of_map_zero : ∀ (W V : List (BitVec 64 × BitVec 8)),
    (∀ x ∈ W, x.2 = 0) → (∀ x ∈ V, x.2 = 0) →
    W.map (fun x => x.1) = V.map (fun x => x.1) → W = V
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: W, b :: V, hW, hV, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ha := hW a List.mem_cons_self
    have hb := hV b List.mem_cons_self
    have e : a = b := Prod.ext h.1 (ha.trans hb.symm)
    rw [e, eq_of_map_zero W V (fun x hx => hW x (List.mem_cons_of_mem _ hx))
      (fun x hx => hV x (List.mem_cons_of_mem _ hx)) h.2]

/-- A prefix cut over `storeRanges start ns` committing only zeros equals `byteWrites _ 0 n`. -/
theorem zeroCut_writesG {M : Nat} (start n : Nat) (ns : List Nat) (hn : n ≤ ns.sum)
    (W : List (BitVec 64 × BitVec 8)) (hz : ∀ x ∈ W, x.2 = 0)
    (hord : W.map (fun x => (true, x.1)) = (flatAccessBytes (storeRanges start ns)).take n) :
    W = byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) n := by
  apply eq_of_map_zero W _ hz (fun _ hx => mem_byteWrites_zero hx)
  have h1 : W.map (fun x => x.1) = (W.map (fun x => (true, x.1))).map Prod.snd := by
    simp [List.map_map]
  rw [h1, hord, ← zeroLog_orderG (M := M) start ns, ← List.map_take, List.map_map]
  rw [byteWrites_zero_eq, byteWrites_zero_eq, ← List.map_take, List.take_range,
    Nat.min_eq_left hn]
  simp only [List.map_map, Function.comp_def]

/-- Two contiguous zero logs concatenate into a single zero log. -/
theorem zeroLog_append {M : Nat} (start n1 n2 : Nat) :
    byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) n1 ++
      byteWrites (BitVec.ofNat 64 (start + n1)) (0 : BitVec M) n2 =
        byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) (n1 + n2) := by
  simp only [byteWrites_zero_eq, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.ofNat_add, BitVec.add_assoc]

/-- Two contiguous zero ranges have disjoint access byte sets. -/
theorem zeroRange_append_disjoint (start k1 w1 k2 w2 : Nat)
    (fit : start + k1 * w1 + k2 * w2 ≤ 2 ^ 64) :
    ∀ b ∈ flatAccessBytes (storeRanges start (List.replicate k1 w1)),
      b ∉ flatAccessBytes (storeRanges (start + k1 * w1) (List.replicate k2 w2)) := by
  intro b h1 h2
  rw [zeroRange_bytes, List.mem_map] at h1 h2
  obtain ⟨i, hi, rfl⟩ := h1
  obtain ⟨j, hj, heq⟩ := h2
  rw [List.mem_range] at hi hj
  have hnat := congrArg BitVec.toNat (Prod.mk.inj heq).2
  simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

end IsaWitness.Cycle.Proof.User.Cache
