/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Walk
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Read

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Mask
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable [hZ : IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts]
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
  have hm := hSimd.lift_ok (β := Int) _ _ _ _ (predicate_run mask w i s valid (lim i hi hi')).1
  cases m : (atBit mask w i == 1#1) <;>
    simp only [EStateM.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
      EStateM.pure, hm, activeIndex, active, m, ite_true, Bool.false_eq_true, ite_false] <;> rfl

end IsaWitness.Std.SveV1.Mask
