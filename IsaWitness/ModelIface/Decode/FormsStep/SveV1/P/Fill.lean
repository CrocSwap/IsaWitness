/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Vector
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Fill
open IsaWitness.ModelIface.Decode.FormsStep
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]

theorem put_run {n size : Nat} (i : Nat) (v : BitVec size) (acc : BitVec n) (s : State)
    (bound : (i + 1) * size ≤ n) :
    Elem_set acc i size v s = .ok (put i v acc) s := by
  have h : ((i : Int) + 1) * size ≤ (n : Int) := by exact_mod_cast bound
  simp [Elem_set, Sail.BitVec.length, h, ArmFull.assert, PreSail.assert, bind, EStateM.bind,
    pure, EStateM.pure, put]

theorem fill_run {n size : Nat} (elements : Nat) (value : Int → BitVec size) (init : BitVec n)
    (s : State) (bound : elements * size ≤ n) :
    (forIn (m := SailM) (RangeFold.bounds elements) init (fun i acc => do
      let out ← Elem_set acc i size (value i)
      pure (.yield out))) s = .ok (fill elements value init) s := by
  apply SimdKit.rangeFold_run elements _ (fun i acc => put i (value i) acc)
  intro i hi acc
  have h := Nat.le_trans (Nat.mul_le_mul_right size hi) bound
  simp only [bind, EStateM.bind, put_run i _ _ _ h]
  rfl

end IsaWitness.Std.SveV1.Fill
