/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.AccessPath

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1
open SimdAccess SimdLength BtiStep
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

theorem gateSuccess (p : Prog) (b : Bool) (s z : State)
    (on : featureAt s.regs .FEAT_SVE = true) (off : featureAt s.regs .FEAT_SME = false)
    (run : (gate b (EodCases.eodW b (checkSVE p))).run s = .ok () z) :
    ∃ t, GateFrame s t ∧ p.run t = .ok () z := by
  have hr : (checkSVE p).run s = .ok () z := by
    have ht : enabled s.regs = true := by simp [enabled, on]
    simp only [gate, testRegs, hProg.run_test, ht, ite_true, EodCases.eodW] at run
    split at run
    · rw [hProg.run_test] at run
      split at run
      · obtain ⟨e, u, eq⟩ := (hAe.ae_bte (pcBits s)).err s
        have err : (Call.exc (.branchTargetException (pcBits s))).run s = .error e u := eq
        unfold EodCases.bteCall at run
        rw [hProg.run_call, err] at run
        cases run
      · exact run
    · exact run
  cases framedAccessPath p s off with
  | normal t same eq => exact ⟨t, same, eq.symm.trans hr⟩
  | undef t _ eq => rw [eq] at hr; cases hr
  | vector t _ el _ eq =>
    obtain ⟨e, u, err⟩ := ae_sveTrap_u el t
    rw [eq, err] at hr
    cases hr
  | fp t _ el _ eq =>
    obtain ⟨e, u, err⟩ := ae_fpTrap_u el t
    rw [eq, hSimd.fpTrap_result, err] at hr
    cases hr

theorem lengthSuccess (k : Nat → Prog) (b : Bool) (s z : State)
    (on : featureAt s.regs .FEAT_SVE = true) (off : featureAt s.regs .FEAT_SME = false)
    (run : (withVL fun vl => gate b (EodCases.eodW b (checkSVE (k vl)))).run s = .ok () z) :
    ∃ t, GateFrame s t ∧ (k (lengthAt s.regs).toNat).run t = .ok () z := by
  let u := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  have frame : GateFrame s u := GateFrame.bumps _ _
  have atU : (gate b (EodCases.eodW b (checkSVE (k (lengthAt s.regs).toNat)))).run u =
      .ok () z := by
    cases hs : streaming s.regs <;>
      simpa only [withVL, testRegs, hProg.run_test, hs, Bool.false_eq_true, ite_false, ite_true,
        hLen.lengthSetup_run, hProg.run_peek, hBti.bumpsState_regs, u] using run
  obtain ⟨t, same, eq⟩ := gateSuccess _ b u z (frame.1 ▸ on) (frame.1 ▸ off) atU
  exact ⟨t, frame.trans same, eq⟩

end IsaWitness.Std.SveV1
