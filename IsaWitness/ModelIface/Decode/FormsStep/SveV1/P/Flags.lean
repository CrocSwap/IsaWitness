/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Whilelo
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Mask
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Access

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Whilelo
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hRun : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hTrap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]
variable [hLen : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]

variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

open Mask

private theorem FirstActive_run {p : Nat} (mask x : BitVec p) (w : Int) (s : State)
    (valid : w ∈ [8,16,32,64]) :
    FirstActive mask x w s =
      .ok (findBit (select mask x w)
        (fdiv_int (Sail.BitVec.length x) (fdiv_int w 8)).toNat false 0#1) s := by
  obtain ⟨n, hn, lim⟩ := geometry p w valid
  unfold FirstActive SailME.run PreSail.PreSailME.run
  simp only [Sail.BitVec.length, hn, Int.toNat_natCast]
  simp only [bind, EStateM.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  erw [scan_run n false (select mask x w)]
  · simp only [findBit]
    cases h : scan (select mask x w) (direction n false).step n (direction n false).start <;> rfl
  intro i hi hi'
  have hm := hSimd.lift_ok (β := BitVec 1) _ _ _ _ (predicate_run mask w i s valid (lim i hi hi')).1
  have hx := hSimd.lift_ok (β := BitVec 1) _ _ _ _ (predicate_run x w i s valid (lim i hi hi')).2
  cases m : (atBit mask w i == 1#1) <;>
    simp only [EStateM.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
      EStateM.pure, hm, hx, select, m, ite_true, Bool.false_eq_true, ite_false] <;> rfl

private theorem LastActive_run {p : Nat} (mask x : BitVec p) (w : Int) (s : State)
    (valid : w ∈ [8,16,32,64]) :
    LastActive mask x w s =
      .ok (findBit (select mask x w)
        (fdiv_int (Sail.BitVec.length x) (fdiv_int w 8)).toNat true 0#1) s := by
  obtain ⟨n, hn, lim⟩ := geometry p w valid
  unfold LastActive SailME.run PreSail.PreSailME.run
  simp only [Sail.BitVec.length, hn, Int.toNat_natCast]
  simp only [bind, EStateM.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  erw [scan_run n true (select mask x w)]
  · simp only [findBit]
    cases h : scan (select mask x w) (direction n true).step n (direction n true).start <;> rfl
  intro i hi hi'
  have hm := hSimd.lift_ok (β := BitVec 1) _ _ _ _ (predicate_run mask w i s valid (lim i hi hi')).1
  have hx := hSimd.lift_ok (β := BitVec 1) _ _ _ _ (predicate_run x w i s valid (lim i hi hi')).2
  cases m : (atBit mask w i == 1#1) <;>
    simp only [EStateM.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
      EStateM.pure, hm, hx, select, m, ite_true, Bool.false_eq_true, ite_false] <;> rfl

private theorem NoneActive_run {p : Nat} (mask x : BitVec p) (w : Int) (s : State)
    (valid : w ∈ [8,16,32,64]) :
    NoneActive mask x w s =
      .ok (findBit (nonzero mask x w)
        (fdiv_int (Sail.BitVec.length x) (fdiv_int w 8)).toNat false 1#1) s := by
  obtain ⟨n, hn, lim⟩ := geometry p w valid
  unfold NoneActive SailME.run PreSail.PreSailME.run
  simp only [Sail.BitVec.length, hn, Int.toNat_natCast]
  simp only [bind, EStateM.bind, ExceptT.bind, ExceptT.mk, ExceptT.run]
  erw [scan_run n false (nonzero mask x w)]
  · simp only [findBit]
    cases h : scan (nonzero mask x w) (direction n false).step n (direction n false).start <;> rfl
  intro i hi hi'
  have hm := hSimd.lift_ok (β := BitVec 1) _ _ _ _ (predicate_run mask w i s valid (lim i hi hi')).1
  have hx := hSimd.lift_ok (β := BitVec 1) _ _ _ _ (predicate_run x w i s valid (lim i hi hi')).1
  cases m : (atBit mask w i == 1#1) <;> cases v : (atBit x w i == 1#1) <;>
    simp only [EStateM.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
      EStateM.pure, hm, hx, nonzero, m, v, ite_true, Bool.false_eq_true, ite_false] <;> rfl

theorem flags_run {p : Nat} (mask x : BitVec p) (w : Int) (s : State)
    (valid : w ∈ [8,16,32,64]) :
    PredTest mask x w s = .ok (flags mask x w) s := by
  simp only [PredTest, bind, EStateM.bind, FirstActive_run mask x w s valid,
    NoneActive_run mask x w s valid, LastActive_run mask x w s valid]
  rfl

end IsaWitness.Std.SveV1.Whilelo
