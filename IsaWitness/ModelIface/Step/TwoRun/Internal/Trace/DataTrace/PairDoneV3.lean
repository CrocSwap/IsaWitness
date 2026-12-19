/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CutComposeV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ByteWrites

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

theorem accBytes_halves (w : Bool) (va : BitVec 64) (a b : Nat) :
    accBytes [(w, va, a), (w, va + BitVec.ofNat 64 a, b)] = accBytes [(w, va, a + b)] := by
  simp only [accBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.range_add,
    List.map_append,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, BitVec.ofNat_add]

theorem MemFaultCut.of_accBytes {s t : State} {L K : List (Bool × BitVec 64 × Nat)} {n : Nat}
    {W : List (BitVec 64 × BitVec 8)} (e : accBytes L = accBytes K) (c : MemFaultCut s t L n W) :
    MemFaultCut s t K n W :=
  ⟨c.events, by rw [← e]; exact c.len, by rw [← e]; exact c.bytes, by rw [← e]; exact c.order,
    c.frame⟩

theorem MemFaultCutV3.of_accBytes {s t : State} {L K : List (Bool × BitVec 64 × Nat)} {n : Nat}
    {W : List (BitVec 64 × BitVec 8)} (e : accBytes L = accBytes K) (c : MemFaultCutV3 s t L n W) :
    MemFaultCutV3 s t K n W :=
  ⟨c.1.of_accBytes e, by rw [← e]; exact c.2⟩

theorem extractLsb'_byte_of_half {m : Nat} (v : BitVec m) (a b i : Nat) (hi : i < b) :
    (v.extractLsb' (8 * a) (8 * b)).extractLsb' (8 * i) 8 = v.extractLsb' (8 * (a + i)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb']
  have h1 : 8 * i + j < 8 * b := by omega
  rw [show 8 * (a + i) + j = 8 * a + (8 * i + j) by omega]
  simp [hj, h1]

theorem byteWrites_halves {m : Nat} (va : BitVec 64) (v : BitVec m) (a b : Nat) :
    byteWrites va v a ++ byteWrites (va + BitVec.ofNat 64 a) (v.extractLsb' (8 * a) (8 * b)) b =
      byteWrites va v (a + b) := by
  simp only [byteWrites, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply, BitVec.add_assoc, BitVec.ofNat_add,
    extractLsb'_byte_of_half v a b i (List.mem_range.mp hi)]

theorem MemFaultCutV3.pair_done {s m t : State} {w : Bool} {va : BitVec 64} {a b : Nat}
    {W1 W2 : List (BitVec 64 × BitVec 8)}
    (h1 : MemFaultCutV3 s m [(w, va, a)] (accBytes [(w, va, a)]).length W1)
    (h2 : MemFaultCutV3 m t [(w, va + BitVec.ofNat 64 a, b)]
      (accBytes [(w, va + BitVec.ofNat 64 a, b)]).length W2) :
    MemFaultCutV3 s t [(w, va, a + b)] (accBytes [(w, va, a + b)]).length (W1 ++ W2) := by
  have c := h1.after_done h2
  have e : accBytes ([(w, va, a)] ++ [(w, va + BitVec.ofNat 64 a, b)]) = accBytes [(w, va, a + b)]
    :=
    accBytes_halves w va a b
  have hl : (accBytes [(w, va, a)]).length + (accBytes [(w, va + BitVec.ofNat 64 a, b)]).length =
      (accBytes [(w, va, a + b)]).length := by
    rw [← e, accBytes_split, List.length_append]
  rw [hl] at c
  exact c.of_accBytes e

theorem MemFaultCutV3.pair_store_done {s m t : State} {va : BitVec 64} {a b mw : Nat} {v : BitVec
  mw}
    (h1 : MemFaultCutV3 s m [(true, va, a)] (accBytes [(true, va, a)]).length (byteWrites va v a))
    (h2 : MemFaultCutV3 m t [(true, va + BitVec.ofNat 64 a, b)]
      (accBytes [(true, va + BitVec.ofNat 64 a, b)]).length
      (byteWrites (va + BitVec.ofNat 64 a) (v.extractLsb' (8 * a) (8 * b)) b)) :
    MemFaultCutV3 s t [(true, va, a + b)] (accBytes [(true, va, a + b)]).length (byteWrites va v (a
      + b)) := by
  have c := h1.pair_done h2
  rw [byteWrites_halves] at c
  exact c

end IsaWitness.Std.Leak
