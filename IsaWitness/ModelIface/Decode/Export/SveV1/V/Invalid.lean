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
open SimdAccess SimdLength UserView BtiStep
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
variable [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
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

private theorem invalidAt (s t : State) (same : t.regs = s.regs) (b : Bool)
    (on : featureAt s.regs .FEAT_SVE = true) :
    BodyPath s ((gate b (EodCases.eodW b undefinedBody)).run t) := by
  have tail : BodyPath s (undefinedBody.run t) := .undef t same rfl
  have ht : enabled t.regs = true := by simp [enabled, same, on]
  simp only [gate, testRegs, hProg.run_test, ht, ite_true, EodCases.eodW]
  split
  · rw [hProg.run_test]
    split
    · rename_i fault
      refine .bti t same fault ?_
      obtain ⟨e, u, eq⟩ := (hAe.ae_bte (pcBits t)).err t
      unfold EodCases.bteCall
      rw [hProg.run_call]
      have err : (Call.exc (.branchTargetException (pcBits t))).run t = .error e u := eq
      rw [err, eq]
    · exact tail
  · exact tail

theorem invalidPath (b : Bool) (s : State) (on : featureAt s.regs .FEAT_SVE = true) :
    BodyPath s ((withVL fun _ => gate b (EodCases.eodW b undefinedBody)).run s) := by
  cases hs : streaming s.regs <;>
    simp only [withVL, testRegs, hProg.run_test, hs, Bool.false_eq_true, ite_false, ite_true,
      hLen.lengthSetup_run, hProg.run_peek] <;>
    exact invalidAt s _ (hBti.bumpsState_regs _ _) b on

end IsaWitness.Std.SveV1
