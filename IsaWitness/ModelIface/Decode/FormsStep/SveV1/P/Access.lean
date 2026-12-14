/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Cntb
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Vector

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1
open SimdAccess SimdLength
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

def withVL (k : Nat → Prog) : Prog :=
  let next := Prog.peek (fun r => (lengthAt r).toNat) k
  testRegs streaming (lengthSetup true next) (lengthSetup false next)
def enabled (r : Regs) : Bool := featureAt r .FEAT_SVE || featureAt r .FEAT_SME

def undefinedBody : Prog := .raise (fun _ => .Error_Undefined ())

def gate (bti : Bool) (next : Prog) : Prog :=
  testRegs enabled next (EodCases.eodW bti undefinedBody)

noncomputable def gateModel (next : SailM Unit) : SailM Unit := do
  let unavailable ← (do
    if (← do let sve ← HaveSVE (); pure (!sve)) then
      let sme ← HaveSME ()
      pure (!sme)
    else pure false)
  if unavailable then
    __ArmCertEndOfDecode ()
    sailThrow (.Error_Undefined ())
  else next
theorem withVL_run (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (m : Int → SailM Unit) (p : Nat → Prog)
    (run : ∀ (vl : Nat) (t : State), vl ∈ [128,256,512,1024,2048] →
      lengthAt s.regs = vl → t.regs = s.regs → m vl t = (p vl).run t) :
    (CurrentVL_read () >>= m) s = (withVL p).run s := by
  have len := hLen.currentLength_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0
      cfg.implementationParameters
  have valid : ValidImplementedVectorLength (lengthAt s.regs) := hLen.roundedLength_valid _ _
  have hv : (lengthAt s.regs).toNat ∈ [128,256,512,1024,2048] ∧
      lengthAt s.regs = ((lengthAt s.regs).toNat : Int) := by
    simp [ValidImplementedVectorLength] at valid ⊢
    omega
  let t := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  have h := run _ t hv.1 hv.2 (hBti.bumpsState_regs _ _)
  rw [← hv.2] at h
  cases hs : streaming s.regs <;>
    simp only [withVL, testRegs, hProg.run_test, hs, Bool.false_eq_true, ite_false, ite_true,
      hLen.lengthSetup_run, hProg.run_peek, hBti.bumpsState_regs, bind, EStateM.bind, len] <;>
    simpa only [t, hs] using h
theorem gate_run (bti : Bool) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (hb : featureAt s.regs .FEAT_BTI = bti) (m : SailM Unit) (p : Prog)
    (go : enabled s.regs = true → m s = p.run s) :
    gateModel m s = (gate bti p).run s := by
  cases hs : featureAt s.regs .FEAT_SVE <;> cases hm : featureAt s.regs .FEAT_SME
  · simp only [gateModel, HaveSVE, HaveSME, hEnd.feature_run, hs, hm, Bool.not_false,
      Bool.false_or, Bool.false_eq_true, ite_false, ite_true, bind, EStateM.bind, hReg.pure_apply,
      gate, testRegs, hProg.run_test, enabled]
    exact hEod.eod_bind bti (sailThrow (.Error_Undefined ())) undefinedBody s hb cfg.aarch64
      cfg.aa64el0 rfl
  all_goals
    have on : enabled s.regs = true := by simp [enabled, hs, hm]
    simp only [gateModel, HaveSVE, HaveSME, hEnd.feature_run, hs, hm, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, bind, EStateM.bind, hReg.pure_apply, gate, testRegs,
      hProg.run_test, on, go on]
theorem afterAccess (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (on : (featureAt s.regs .FEAT_SVE || featureAt s.regs .FEAT_SME) = true)
    (body : SailM Unit) (p : Prog)
    (h : ∀ t : State, t.regs = s.regs → body t = p.run t) :
    (CheckSVEEnabled () >>= fun _ => body) s = (checkSVE p).run s := by
  have access := fun q => checkSVE_run q s cfg on
  rw [← access p]
  simp only [bind, EStateM.bind]
  cases hc : CheckSVEEnabled () s with
  | error => rfl
  | ok v t =>
    have done := (access .done).symm
    simp only [bind, EStateM.bind, hc, hProg.run_done] at done
    exact h t (checkSVE_preserves s t done)

end IsaWitness.Std.SveV1
