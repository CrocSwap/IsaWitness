/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.S.Rows

public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.St1bBi
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1
open IsaWitness.Std
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1.St1bBi
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.SimdLength
open IsaWitness.Std.UserView IsaWitness.Std.Leak Exception.SvcDecode Bytes
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

theorem fieldsAt (s : State) (x : Fields) :
    let p := planOf s (encode x) true true
    let vl := (lengthAt s.regs).toNat
    let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
    let addr := address x.imm4.toInt (lanes x vl) (base x.rn s.regs)
    p.lanes = ((List.range' 0 (lanes x vl)).filter fun i : Nat => Mask.active m (width x) i) ∧
      ∀ i : Nat, p.va i = addr i := by
  constructor
  · have h := storePlanLanes s (encode x) true
    simp only [field_size, field_pg] at h
    exact h.symm
  · intro i
    have h := storePlanBi s (encode x) i
    simp only [field_imm4, field_rn] at h
    unfold lanes width
    rw [storeWidth, storeCheckedDiv]
    have stride : (planOf s (encode x) true true).stride = 2 ^ x.size.toNat := by
      simp only [BytePlan.stride, planOf, ite_true, field_size]
      rfl
    rw [stride] at h
    exact h.symm

end IsaWitness.Std.SveV1.St1bBi
