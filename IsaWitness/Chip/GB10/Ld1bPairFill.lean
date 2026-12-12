/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.LoadCompleted
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Memory.Call
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery

public import IsaWitness.Chip.GB10.Ld1bBrActive
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.LoadCompleted
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes
namespace IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

private theorem zero_step (i : Nat) (hi : i < 16) (x : BitVec 128) :
    Fill.put i 0#8 x = Fill.put i 0#8 (BitVec.allOnes 128) &&& x := by
  have h : Fill.put i 0#8 0#128 = 0#128 :=
    (by decide +kernel : ∀ j : Fin 16, Fill.put j.val 0#8 0#128 = 0#128) ⟨i,hi⟩
  simp only [Fill.put, Sail.BitVec.castWidth_eq, Sail.BitVec.updateSubrange,
    Sail.BitVec.updateSubrange', BitVec.and_zero, BitVec.zero_or] at h ⊢
  rw [h, BitVec.or_zero, BitVec.or_zero, BitVec.and_allOnes]

public theorem pair_fill (v w : BitVec 8) (x : BitVec 128) :
    (List.range' 3 13).foldl (fun r i => Fill.put i 0#8 r)
      (Fill.put 2 w (Fill.put 1 0#8 (Fill.put 0 v x))) =
      v.zeroExtend 128 ||| (w.zeroExtend 128 <<< 16) := by
  have factor (js : List Nat) (small : ∀ i ∈ js, i < 16) (a : BitVec 128) :
      js.foldl (fun r i => Fill.put i 0#8 r) a =
        js.foldl (fun r i => Fill.put i 0#8 r) (BitVec.allOnes 128) &&& a := by
    induction js generalizing a with
    | nil => simp only [List.foldl_nil, BitVec.allOnes_and]
    | cons i js ih =>
      have sm := small i List.mem_cons_self
      have tail := ih (fun j hj => small j (List.mem_cons_of_mem _ hj))
      rw [List.foldl_cons, List.foldl_cons, tail, tail (Fill.put i 0#8 (BitVec.allOnes 128)),
        zero_step i sm a, BitVec.and_assoc]
  have base : (List.range' 3 13).foldl (fun r i => Fill.put i 0#8 r) (BitVec.allOnes 128) =
      0xffffff#128 := by decide +kernel
  rw [factor _ (by decide +kernel), base, zero_step 1 (by decide)]
  have gap : Fill.put 1 0#8 (BitVec.allOnes 128) = 0xffffffffffffffffffffffffffff00ff#128 := by decide +kernel
  rw [gap]
  simp only [Fill.put, Sail.BitVec.castWidth_eq, Sail.BitVec.updateSubrange,
    Sail.BitVec.updateSubrange', BitVec.and_or_distrib_left, ← BitVec.and_assoc]
  change (0#128 &&& x ||| (255#128 &&& (v.zeroExtend 128 <<< 0))) |||
    (0xffffff#128 &&& (w.zeroExtend 128 <<< 16)) = _
  rw [BitVec.zero_and,BitVec.zero_or]
  rw [((by decide +kernel : ∀ b : BitVec 8, 255#128 &&& (b.zeroExtend 128 <<< 0) = b.zeroExtend 128) v),
    ((by decide +kernel : ∀ b : BitVec 8, 0xffffff#128 &&& (b.zeroExtend 128 <<< 16) =
      b.zeroExtend 128 <<< 16) w)]

end IsaWitness.Chip.GB10.Ld1bBrRegistry
