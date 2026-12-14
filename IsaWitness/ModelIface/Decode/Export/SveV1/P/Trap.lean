/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.BodyPath

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1
open SimdAccess SimdLength Regime
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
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
open SveAccess

def VectorEntry (s : State) (result : EStateM.Result (Sail.Error exception) State Unit) :=
  ∃ (t : State) (el : BitVec 2) (rec : ExceptionRecord), t.regs = s.regs ∧ SupportsEl t el ∧
    rec.exceptype = .Exception_SVEAccessTrap ∧ rec.pavalid = false ∧
    result = AArch64_TakeException el rec t.regs._PC 0 t

theorem vectorEnter (s t : State) (same : t.regs = s.regs)
    (el : BitVec 2) (support : SupportsEl t el) :
    VectorEntry s ((enterTrap .Exception_SVEAccessTrap 0#25 el).run t) := by
  rw [hTrap.enterTrap_run]
  simp only [Bind.bind, EStateM.bind, hSimd.exceptionSyndrome_run, hEnd.thisInstrAddr_run]
  refine ⟨(syndrome t).2, el, _, (hSimd.syndrome_regs t).trans same, ?_, ?_, ?_, rfl⟩
  · unfold SupportsEl at *
    rw [hSimd.syndrome_regs]
    exact support
  · rfl
  · rfl

theorem vectorEntry (s : State) (el : BitVec 2) (support : SupportsEl s el) :
    VectorEntry s ((sveTrap el).run s) := by
  unfold sveTrap routeTrap
  split
  · subst el
    let t := BtiStep.bumpsState (el2Sites s.regs) s
    have same : t.regs = s.regs := hBti.bumpsState_regs _ _
    rw [hSimd.askEL2_run]
    by_cases h : el2At s.regs = true
    · simp only [h, ite_true, testRegs, hProg.run_test]
      split
      · exact vectorEnter s t same EL2 (.inr (.inl ⟨rfl, same ▸ h⟩))
      · exact vectorEnter s t same EL1 (.inl rfl)
    · simp only [h]
      exact vectorEnter s t same EL1 (.inl rfl)
  · exact vectorEnter s s rfl el support

theorem fpEntry (s : State) (el : BitVec 2) :
    (fpTrap el).run s = AArch64_AdvSIMDFPAccessTrap el s := hSimd.fpTrap_result el s

end IsaWitness.Std.SveV1
