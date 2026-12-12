/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bOneLane
import all IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Fill.Defs
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Base.Run.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 450000

private theorem inactive_byte (a : BitVec 128) (i : Nat) (lo : 1 ≤ i) (hi : i < 16) :
    (Fill.put i 0#8 a).extractLsb' 0 8 = a.extractLsb' 0 8 := by
  unfold Fill.put
  rw [Sail.BitVec.castWidth_eq]
  have h : Sail.Int.toNatChecked ((((i : Int) +i 1) *i (8 : Nat)) -i 1) = 8 * i + 7 := by
    change Sail.Int.toNatChecked (((i : Int) + 1) * 8 - 1) = _
    rw [SimdReg.toNatChecked_nonneg _ (by omega)]
    omega
  have l : Sail.Int.toNatChecked ((i : Int) *i (8 : Nat)) = 8 * i := by
    change Sail.Int.toNatChecked ((i : Int) * 8) = _
    rw [SimdReg.toNatChecked_nonneg _ (by omega)]
    omega
  exact (Mem.Store.updateSubrange_byte' a _ _ i 0 _ h l (by omega) (by decide)).trans
    (ite_eq_right (by omega))

private theorem inactive_tail (is : List Nat) (a : BitVec 128)
    (h : ∀ i ∈ is, 1 ≤ i ∧ i < 16) :
    (is.foldl (fun v i => Fill.put i 0#8 v) a).extractLsb' 0 8 = a.extractLsb' 0 8 := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨lo,hi⟩ := h i (by simp)
    rw [List.foldl_cons,ih _ (fun j hj => h j (List.mem_cons_of_mem i hj)),inactive_byte a i lo hi]

private theorem write_low (v : BitVec 128) (r t : State)
    (ok : (Write.writeZ 0 v).run r = .ok () t) :
    (t.regs._Z[0]).extractLsb' 0 128 = v := by
  have store (u : State) (ran : (SimdReg.store 0 (fun _ => v) 128).run u = .ok () t) :
      (t.regs._Z[0]).extractLsb' 0 128 = v := by
    obtain ⟨t',hr,low⟩ := SimdReg.storeWith_vlow 0 (fun _ => v) (fun _ => 128) u (by decide)
    cases ran.symm.trans hr
    simpa using low 0
  simp only [Write.writeZ,testRegs,Prog.run_test] at ok
  split at ok <;> rw [lengthSetup_run] at ok <;> exact store _ ok

public theorem ld1b_first_low (init : BitVec 128) (value : BitVec 8) (r t : State)
    (ok : (Write.writeZ 0 ((List.range' 1 15).foldl (fun a i => Fill.put i 0#8 a)
      (Fill.put 0 value init))).run r = .ok () t) :
    SimdReg.readV 0 8 t.regs = value := by
  refine (SimdReg.readV_vlow 0 t.regs (.inl rfl)).trans ?_
  refine (congrArg (fun x : BitVec 128 => x.extractLsb' 0 8) (write_low _ _ _ ok)).trans ?_
  exact (inactive_tail (List.range' 1 15) (Fill.put 0 value init) (by decide +kernel)).trans <| by
    exact (Mem.Store.updateSubrange_byte init 0 0 value (by decide) (by decide)).trans (by rfl)

end IsaWitness.Chip.GB10
