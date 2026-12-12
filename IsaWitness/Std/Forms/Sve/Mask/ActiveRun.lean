/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Mask.Active
import all IsaWitness.Std.Forms.Sve.Mask.Active
import IsaWitness.Std.Forms.Sve.Mask.ScanRun
import IsaWitness.Std.Forms.Sve.Mask.Predicate
import IsaWitness.Std.Model.SimdAccess

public section
namespace IsaWitness.Std.Forms.Sve.Mask
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

theorem anyActive_run {p : Nat} (mask : BitVec p) (w : Int) (s : State)
    (valid : w ∈ [8,16,32,64]) :
    AnyActiveElement mask w s = .ok (anyActive mask w) s := by
  obtain ⟨n, hn, lim⟩ := geometry p w valid
  unfold AnyActiveElement LastActiveElement SailME.run PreSail.PreSailME.run
  simp only [anyActive, Sail.BitVec.length, hn, Int.toNat_natCast]
  simp only [bind, EStateM.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  erw [scan_run n true (activeIndex mask w)]
  · cases h : scan (activeIndex mask w) (direction n true).step n (direction n true).start <;> rfl
  intro i hi hi'
  have hm := SimdAccess.lift_ok (β := Int) _ _ _ _ (predicate_run mask w i s valid (lim i hi hi')).1
  cases m : (atBit mask w i == 1#1) <;>
    simp only [EStateM.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
      EStateM.pure, hm, activeIndex, active, m, ite_true, Bool.false_eq_true, ite_false] <;> rfl

end IsaWitness.Std.Forms.Sve.Mask
end
