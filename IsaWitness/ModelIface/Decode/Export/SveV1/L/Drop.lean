/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.AccessPath
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.FinishCycle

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

theorem gateDropBI (p : Prog) (b : Bool) (s z : State) (ex : exception)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (on : featureAt s.regs .FEAT_SVE = true)
    (avoid : ∀ t, GateFrame s t → p.run t ≠ .error (.User ex) z)
    (noSme : featureAt s.regs .FEAT_SME = false)
    (run : (gate b (EodCases.eodW b (checkSVE p))).run s = .error (.User ex) z) :
    (gate b (EodCases.eodW b (checkSVE .done))).run s = .error (.User ex) z := by
  have access : (checkSVE p).run s = .error (.User ex) z →
      (checkSVE .done).run s = .error (.User ex) z := by
    have avail : (featureAt s.regs .FEAT_SVE || featureAt s.regs .FEAT_SME) = true := by
      simp [on]
    rw [← checkSVE_run p s cfg avail, ← checkSVE_run .done s cfg avail]
    simp only [Bind.bind, EStateM.bind]
    cases hc : CheckSVEEnabled () s with
    | error => exact id
    | ok _ t =>
      have yes : (checkSVE .done).run s = .ok () t := by
        rw [← checkSVE_run .done s cfg avail]
        simp only [bind, EStateM.bind, hc]
        rfl
      have same : GateFrame s t := by
        cases framedAccessPath .done s noSme with
        | normal u fr eq =>
          rw [yes, hProg.run_done] at eq
          cases eq
          exact fr
        | undef _ _ eq => rw [yes] at eq; cases eq
        | vector u _ el _ eq =>
          obtain ⟨_, _, bad⟩ := ae_sveTrap_u el u
          rw [yes, bad] at eq
          cases eq
        | fp u _ el _ eq =>
          obtain ⟨_, _, bad⟩ := ae_fpTrap_u el u
          rw [yes, hSimd.fpTrap_result, bad] at eq
          cases eq
      exact fun bad => (avoid t same bad).elim
  have ht : enabled s.regs = true := by simp [enabled, on]
  cases b <;> simp only [gate, testRegs, hProg.run_test, ht, ite_true, EodCases.eodW,
    Bool.false_eq_true, ite_false] at run ⊢
  · exact access run
  split at run <;> rename_i h <;> simp only [h, ↓reduceIte]
  · obtain ⟨e, u, eq⟩ := (hAe.ae_bte (pcBits s)).err s
    have err : (Call.exc (.branchTargetException (pcBits s))).run s = .error e u := eq
    unfold EodCases.bteCall at run ⊢
    rw [hProg.run_call, err] at run ⊢
    exact run
  · exact access run

theorem lengthDropBI (k : Nat → Prog) (b : Bool) (s z : State) (ex : exception)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (on : featureAt s.regs .FEAT_SVE = true)
    (noSme : featureAt s.regs .FEAT_SME = false)
    (avoid : ∀ t, GateFrame s t →
      (k (lengthAt s.regs).toNat).run t ≠ .error (.User ex) z)
    (run : (withVL fun vl => gate b (EodCases.eodW b (checkSVE (k vl)))).run s =
      .error (.User ex) z) :
    (withVL fun _ => gate b (EodCases.eodW b (checkSVE .done))).run s =
      .error (.User ex) z := by
  let u := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  have frame : GateFrame s u := GateFrame.bumps _ _
  have atU : (gate b (EodCases.eodW b (checkSVE (k (lengthAt s.regs).toNat)))).run u =
      .error (.User ex) z := by
    cases hs : streaming s.regs <;>
      simpa only [withVL, testRegs, hProg.run_test, hs, Bool.false_eq_true, ite_false, ite_true,
        hLen.lengthSetup_run, hProg.run_peek, hBti.bumpsState_regs, u] using run
  have dropped := gateDropBI _ b u z ex (frame.1 ▸ cfg) (frame.1 ▸ on)
    (fun t fr => avoid t (frame.trans fr)) (frame.1 ▸ noSme) atU
  cases hs : streaming s.regs <;>
    simpa only [withVL, testRegs, hProg.run_test, hs, Bool.false_eq_true, ite_false, ite_true,
      hLen.lengthSetup_run, hProg.run_peek, hBti.bumpsState_regs, u] using dropped

end IsaWitness.Std.SveV1

