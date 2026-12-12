/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Whilelo.Scan
import all IsaWitness.Std.Forms.Sve.Whilelo.Scan
import IsaWitness.Std.Forms.Sve.Mask.ScanRun
import IsaWitness.Std.Forms.Sve.Mask.Predicate
import IsaWitness.Std.Model.SimdAccess

public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open Mask

private theorem FirstActive_run {p : Nat} (mask x : BitVec p) (w : Int) (s : State)
    (valid : w ∈ [8,16,32,64]) :
    FirstActive mask x w s =
      .ok (findBit (select mask x w) (fdiv_int (Sail.BitVec.length x) (fdiv_int w 8)).toNat false 0#1) s := by
  obtain ⟨n, hn, lim⟩ := geometry p w valid
  unfold FirstActive SailME.run PreSail.PreSailME.run
  simp only [Sail.BitVec.length, hn, Int.toNat_natCast]
  simp only [bind, EStateM.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  erw [scan_run n false (select mask x w)]
  · simp only [findBit]
    cases h : scan (select mask x w) (direction n false).step n (direction n false).start <;> rfl
  intro i hi hi'
  have hm := SimdAccess.lift_ok (β := BitVec 1) _ _ _ _ (predicate_run mask w i s valid (lim i hi hi')).1
  have hx := SimdAccess.lift_ok (β := BitVec 1) _ _ _ _ (predicate_run x w i s valid (lim i hi hi')).2
  cases m : (atBit mask w i == 1#1) <;>
    simp only [EStateM.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
      EStateM.pure, hm, hx, select, m, ite_true, Bool.false_eq_true, ite_false] <;> rfl

private theorem LastActive_run {p : Nat} (mask x : BitVec p) (w : Int) (s : State)
    (valid : w ∈ [8,16,32,64]) :
    LastActive mask x w s =
      .ok (findBit (select mask x w) (fdiv_int (Sail.BitVec.length x) (fdiv_int w 8)).toNat true 0#1) s := by
  obtain ⟨n, hn, lim⟩ := geometry p w valid
  unfold LastActive SailME.run PreSail.PreSailME.run
  simp only [Sail.BitVec.length, hn, Int.toNat_natCast]
  simp only [bind, EStateM.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  erw [scan_run n true (select mask x w)]
  · simp only [findBit]
    cases h : scan (select mask x w) (direction n true).step n (direction n true).start <;> rfl
  intro i hi hi'
  have hm := SimdAccess.lift_ok (β := BitVec 1) _ _ _ _ (predicate_run mask w i s valid (lim i hi hi')).1
  have hx := SimdAccess.lift_ok (β := BitVec 1) _ _ _ _ (predicate_run x w i s valid (lim i hi hi')).2
  cases m : (atBit mask w i == 1#1) <;>
    simp only [EStateM.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
      EStateM.pure, hm, hx, select, m, ite_true, Bool.false_eq_true, ite_false] <;> rfl

private theorem NoneActive_run {p : Nat} (mask x : BitVec p) (w : Int) (s : State)
    (valid : w ∈ [8,16,32,64]) :
    NoneActive mask x w s =
      .ok (findBit (nonzero mask x w) (fdiv_int (Sail.BitVec.length x) (fdiv_int w 8)).toNat false 1#1) s := by
  obtain ⟨n, hn, lim⟩ := geometry p w valid
  unfold NoneActive SailME.run PreSail.PreSailME.run
  simp only [Sail.BitVec.length, hn, Int.toNat_natCast]
  simp only [bind, EStateM.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  erw [scan_run n false (nonzero mask x w)]
  · simp only [findBit]
    cases h : scan (nonzero mask x w) (direction n false).step n (direction n false).start <;> rfl
  intro i hi hi'
  have hm := SimdAccess.lift_ok (β := BitVec 1) _ _ _ _ (predicate_run mask w i s valid (lim i hi hi')).1
  have hx := SimdAccess.lift_ok (β := BitVec 1) _ _ _ _ (predicate_run x w i s valid (lim i hi hi')).1
  cases m : (atBit mask w i == 1#1) <;> cases v : (atBit x w i == 1#1) <;>
    simp only [EStateM.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
      EStateM.pure, hm, hx, nonzero, m, v, ite_true, Bool.false_eq_true, ite_false] <;> rfl

theorem flags_run {p : Nat} (mask x : BitVec p) (w : Int) (s : State)
    (valid : w ∈ [8,16,32,64]) :
    PredTest mask x w s = .ok (flags mask x w) s := by
  simp only [PredTest, bind, EStateM.bind, FirstActive_run mask x w s valid,
    NoneActive_run mask x w s valid, LastActive_run mask x w s valid]
  rfl

end IsaWitness.Std.Forms.Sve.Whilelo
end
