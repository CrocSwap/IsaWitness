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
open SimdAccess SimdLength UserView BtiStep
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

/-- Before exception entry, only register equality and the normal branch type matter.
This version also applies when SCR_EL3.NS is clear. -/
inductive BeforeEntry (s : State) (result : EStateM.Result (Sail.Error exception) State Unit) : Prop
  | normal (t : State) (ran : result = .ok () t)
      (bt : t.regs.Branchtypetaken = s.regs.Branchtypetaken)
  | undef (t : State) (same : t.regs = s.regs)
      (ran : result = .error (.User (.Error_Undefined ())) t)
  | vector (t : State) (same : t.regs = s.regs) (level : BitVec 2)
      (supported : SupportsEl t level) (ran : result = (sveTrap level).run t)
  | fp (t : State) (same : t.regs = s.regs) (level : BitVec 2)
      (supported : SupportsEl t level) (ran : result = (fpTrap level).run t)
  | bti (t : State) (same : t.regs = s.regs)
      (ran : result = AArch64_BranchTargetException (pcBits t) t)

theorem gateBeforeEntry (s t : State) (same : t.regs = s.regs) (p : Prog) (b : Bool)
    (on : featureAt s.regs .FEAT_SVE = true)
    (off : featureAt s.regs .FEAT_SME = false) (normal : ∀ u, Finish.Returns p u) :
    BeforeEntry s ((gate b (EodCases.eodW b (checkSVE p))).run t) := by
  have ht : enabled t.regs = true := by simp [enabled, same, on]
  have access : BeforeEntry s ((checkSVE p).run t) := by
    cases sve_prog_access_path p t (by rw [same, off]) with
    | normal u h eq =>
      obtain ⟨v, ok, bt, _, _⟩ := normal u
      exact .normal v (eq.trans ok) (by rw [bt, h, same])
    | undef u h eq => exact .undef u (h.trans same) eq
    | vector u h el pos eq => exact .vector u (h.trans same) el pos eq
    | fp u h el pos eq => exact .fp u (h.trans same) el pos eq
  simp only [gate, testRegs, hProg.run_test, ht, ite_true, EodCases.eodW]
  split
  · rw [hProg.run_test]
    split
    · refine .bti t same ?_
      obtain ⟨e, u, eq⟩ := (hAe.ae_bte (pcBits t)).err t
      unfold EodCases.bteCall
      rw [hProg.run_call]
      have err : (Call.exc (.branchTargetException (pcBits t))).run t = .error e u := eq
      rw [err, eq]
    · exact access
  · exact access

theorem lengthBeforeEntry (k : Nat → Prog) (b : Bool) (s : State)
    (on : featureAt s.regs .FEAT_SVE = true) (off : featureAt s.regs .FEAT_SME = false)
    (normal : ∀ vl u, Finish.Returns (k vl) u) :
    BeforeEntry s ((withVL fun vl => gate b (EodCases.eodW b (checkSVE (k vl)))).run s) := by
  cases hs : streaming s.regs <;>
    simp only [withVL, testRegs, hProg.run_test, hs, Bool.false_eq_true, ite_false, ite_true,
      hLen.lengthSetup_run, hProg.run_peek] <;>
    exact gateBeforeEntry s _ (hBti.bumpsState_regs _ _) _ b on off (normal _)

end IsaWitness.Std.SveV1
