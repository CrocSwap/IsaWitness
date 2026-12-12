/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCntdOutcome
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.Base.Draw
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
private theorem clear_byte {vl : Nat} (x : BitVec vl) (i j : Nat) (hj : j < vl)
    (h : x.getLsbD j = false ∨ (8 * i ≤ j ∧ j < 8*(i + 1))) :
    (Fill.put i 0#8 x).getLsbD j = false := by
  have lo : Sail.Int.toNatChecked ((i : Int) * ((8 : Nat) : Int)) = 8 * i := by
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (by omega)]
    omega
  have hi : Sail.Int.toNatChecked (((i : Int) + 1) * ((8 : Nat) : Int) - 1) = 8 * i + 7 := by
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (by omega)]
    omega
  have size : 8 * i + 7 - 8 * i + 1 = 8 := by omega
  have erase (a b : Nat) (eq : b - a + 1 = 8) :
      (Sail.BitVec.castWidth (m := b - a + 1) 0#8) = 0 := by
    rw [eq, Sail.BitVec.castWidth_eq]
    rfl
  unfold Fill.put Sail.BitVec.updateSubrange
  rw [erase _ _ (by rw [lo,hi,size])]
  simp only [Sail.BitVec.updateSubrange', lo, Sail.BitVec.castWidth_eq, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  rcases h with h | ⟨a,b⟩
  · simp [h]
  · have h8 : j - 8 * i < 8 := by omega
    have hv : j - 8 * i < vl := by omega
    simp [hj, Nat.not_lt.mpr a, hv]
    unfold Sail.Int.toNatChecked
    split <;> split <;> omega

public theorem clear_all {vl : Nat} (x : BitVec vl) (n : Nat) (covers : vl ≤ 8 * n) :
    (List.range' 0 n).foldl (fun r i => Fill.put i 0#8 r) x = 0 := by
  have aux (m k : Nat) (a : BitVec vl)
      (initial : ∀ j, j < vl → j < 8 * k → a.getLsbD j = false)
      (bound : vl ≤ 8 * (k + m)) :
      (List.range' k m).foldl (fun r i => Fill.put i 0#8 r) a = 0 := by
    induction m generalizing k a with
    | zero =>
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      exact (initial j hj (by omega)).trans (by simp)
    | succ m ih =>
      rw [List.range',List.foldl_cons]
      apply ih _ _ _ (by omega)
      intro j hj hs
      exact clear_byte _ _ _ hj (if h : j < 8 * k then .inl (initial j hj h) else .inr ⟨by omega,hs⟩)
  exact aux n 0 x (by simp) (by omega)

end IsaWitness.Chip.GB10.Ld1bRegistry
