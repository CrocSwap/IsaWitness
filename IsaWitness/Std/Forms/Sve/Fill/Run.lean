/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Fill.Defs
import all IsaWitness.Std.Forms.Sve.Fill.Defs
public import IsaWitness.Std.Kit.RangeFold

public section
namespace IsaWitness.Std.Forms.Sve.Fill
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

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
  apply RangeFold.run elements _ (fun i acc => put i (value i) acc)
  intro i hi acc t
  have h := Nat.le_trans (Nat.mul_le_mul_right size hi) bound
  simp only [bind, EStateM.bind, put_run i _ _ _ h]
  rfl

end IsaWitness.Std.Forms.Sve.Fill
end
