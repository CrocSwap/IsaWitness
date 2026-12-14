/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.S.Plan

public section
namespace IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions Bytes
set_option autoImplicit false

private theorem slice {n w : Nat} (x : BitVec n) (hi lo : Nat) (width : hi - lo + 1 = w) :
    (Sail.BitVec.castWidth (Sail.BitVec.extractLsb x hi lo) : BitVec w) =
      x.extractLsb' lo w := by
  subst w
  rw [Sail.BitVec.castWidth_eq]
  rfl

theorem storeLowByte {vl : Nat} (src : BitVec vl) (w i : Nat) (wide : 8 ≤ w) :
    lowByte src w i = src.extractLsb' (w * i) 8 := by
  have off : (i : Int) * w = (↑(w * i) : Int) := by rw [Int.natCast_mul, Int.mul_comm]
  have hi : Sail.Int.toNatChecked (((i : Int) * w + w) - 1) = w * i + w - 1 := by
    rw [off, Sail.Int.toNatChecked_of_nonneg _ (by omega)]
    omega
  unfold lowByte
  dsimp only
  rw [hi, off, Sail.Int.toNatChecked_of_nonneg _ (Int.natCast_nonneg _), Int.toNat_natCast]
  rw [slice src _ _ (show w * i + w - 1 - w * i + 1 = w by omega)]
  rw [slice _ 7 0 (show 7 - 0 + 1 = 8 by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add,
    show decide (j < w) = true from decide_eq_true (by omega), Bool.true_and]

theorem storeSource (r : Regs) (zt : Fin 32) (vl w i : Nat)
    (wide : 8 ≤ w) (bound : i < vl / w) :
    lowByte (zValue zt vl r) w i = r._Z[zt].extractLsb' (w * i) 8 := by
  have lim := Nat.le_trans (Nat.mul_le_mul_left w bound) (Nat.mul_div_le vl w)
  rw [Nat.mul_succ] at lim
  have hi : Sail.Int.toNatChecked ((vl : Int) - 1) = vl - 1 := by
    rw [Sail.Int.toNatChecked_of_nonneg _ (by omega)]
    omega
  rw [storeLowByte _ _ _ wide]
  unfold zValue
  dsimp only
  rw [hi, slice _ _ _ (show vl - 1 - 0 + 1 = vl by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add,
    show decide (w * i + j < vl) = true from decide_eq_true (by omega), Bool.true_and]

theorem storePlanSource (view : UserView.SveViewFacts) (s : State) (w : BitVec 32)
    (imm : Bool) (i : Nat) (active : i ∈ (planOf s w true imm).lanes) :
    let p := planOf s w true imm
    lowByte (zValue (w.extractLsb' 0 5).toFin p.vlBits s.regs) (8 * p.stride) i =
      sourceByte s w p i := by
  intro p
  have bound := List.mem_range.mp (List.mem_filter.mp active).1
  have positive : 0 < p.stride := Nat.pow_pos (by decide)
  rw [storeSource s.regs (w.extractLsb' 0 5).toFin p.vlBits (8 * p.stride) i
    (by omega) bound, sourceByte, view.vector]

end IsaWitness.Std.SveV1
