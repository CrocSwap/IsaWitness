/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.ObsKeepFacts
public import IsaWitness.Release.Export.LtbCt0Witness
/-!
# `Release.Export.ObsKeepFactsWitness`: D2049 joint witnesses of `Export.ObsKeepFacts`

At a NON-identity pair: `s = stK true` and `t = tB`, `stK true` after the fetch's bookkeeping
writes (`fetchInstrRegs … (some b)`) with `InGuardedPage` flipped. `tB`'s registers differ from
`s`'s (`tB_ne`) only in `fetchInstrFp`, inside the cycle's bookkeeping footprint, so
`ObsKeep (stK true) tB` holds (`obsKeep_fetchInstr`, for any state).
-/

@[expose] public section
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.CycleRegFrame
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs)
open IsaWitness.Release.Export.LtbCt0Witness (stK regs_stK regsK)
namespace IsaWitness.Release.Export.ObsKeepFactsWitness
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

/-- The fetch's bookkeeping footprint is in the cycle's bookkeeping footprint. -/
private theorem fetchInstrFp_sub : ∀ w ∈ fetchInstrFp, w ∈ bookFp ++ CycleAmbient := by
  decide +kernel

/-- The locations `BrbeOffR` reads (`RetOffLtb.brbeLocs`, whose body is not exposed). -/
private def brbeLocsV : List Loc := [.pstate .EL, .field .FeatureImpl, .bBitVec_64 .MDCR_EL3]

/-- `BrbeOffR` depends only on `brbeLocsV` (a copy of `CT0T6`'s private lemma). -/
private theorem brbeOffR_agreeV {r r' : Regs}
    (h : IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR r) (hag : Agree brbeLocsV r r') :
    IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR r' := by
  obtain ⟨h0, h32, h3, hoff⟩ := h
  have hfi : r.FeatureImpl = r'.FeatureImpl := by
    have e := congrArg (fun q : Regs => q.FeatureImpl) (hag (Loc.field .FeatureImpl) (by decide))
    simpa [Loc.copy] using e
  have hf : ∀ f, featureAt r f = featureAt r' f := IsaWitness.Std.featureAt_congr hfi
  have hel : r.PSTATE.EL = r'.PSTATE.EL :=
    IsaWitness.Std.SimdAccess.agree_pstateField hag .EL (by decide)
  have hm : r.bank_BitVec_64 .MDCR_EL3 = r'.bank_BitVec_64 .MDCR_EL3 :=
    IsaWitness.Std.agree_b64 hag .MDCR_EL3 (by decide)
  refine ⟨hel ▸ h0, hf _ ▸ h32, ?_, ?_⟩
  · simpa only [IsaWitness.Std.Regime.haveEL, hf] using h3
  · show _get_MDCR_EL3_Type_SBRBE (r'.bank_BitVec_64 .MDCR_EL3) = 0#2
    rw [← hm]; exact hoff

/-- The fetch's bookkeeping writes keep `ObsKeep` (any state, any guarded-page bit). -/
theorem obsKeep_fetchInstr (s : State) (gp : Option Bool) :
    CT0T6.ObsKeep s { s with regs := fetchInstrRegs s.regs gp } := by
  have fk : FpKeep fetchInstrFp s { s with regs := fetchInstrRegs s.regs gp } :=
    fpKeep_of_frames (fetchInstr_frames gp) (s := s)
  refine ⟨fun l hl => fk.out l (fun w hw => ?_), fk.viewKeep (by decide +kernel),
    fk.gpr (by decide +kernel), fk.pc (by decide +kernel), fk.see (by decide +kernel),
    fk.featureImpl (by decide +kernel), ?_, ?_⟩
  · have := List.all_eq_true.1 hl w (fetchInstrFp_sub w hw)
    simpa using this
  · exact (IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64
      (fk.agree (ls := [.bBitVec_64 .SCR_EL3]) (by decide +kernel)) (by simp)).symm
  · exact fun h => IsaWitness.Release.Export.CT0RetCard.brbeOffR_iff.2
      (brbeOffR_agreeV (IsaWitness.Release.Export.CT0RetCard.brbeOffR_iff.1 h)
        (fk.agree (by unfold brbeLocsV; decide +kernel)))

/-- The guarded-page bit that differs from `stK true`'s. -/
noncomputable def bK : Bool := !(Register.InGuardedPage.get regsK)

/-- `stK true` after the fetch's bookkeeping writes, `InGuardedPage` flipped. -/
noncomputable def tB : State :=
  { stK true with regs := fetchInstrRegs (stK true).regs (some bK) }

private theorem tB_regs : tB.regs = fetchInstrRegs regsK (some bK) := by
  unfold tB; rw [regs_stK]

/-- `tB` really differs from `stK true`. -/
theorem tB_ne :
    Register.InGuardedPage.get tB.regs ≠ Register.InGuardedPage.get (stK true).regs := by
  rw [tB_regs, regs_stK]; unfold bK; decide +kernel

theorem obsKeep_tB : CT0T6.ObsKeep (stK true) tB := obsKeep_fetchInstr _ _

private theorem implK : ImplementationParametersWellFormed (stK true).regs :=
  (LtbCt0Witness.chip true).implementationParameters

/-- **D2049 joint witness of `ObsKeepFacts.implParams_of_obsKeep`.** -/
theorem implParams_of_obsKeep_witness :
    ∃ (s t : State), (CT0T6.ObsKeep s t) ∧ (ImplementationParametersWellFormed s.regs) :=
  ⟨stK true, tB, obsKeep_tB, implK⟩

/-- **D2049 joint witness of `ObsKeepFacts.census_of_obsKeep`.** -/
theorem census_of_obsKeep_witness :
    ∃ (s t : State), (CT0T6.ObsKeep s t) ∧ (CensusReady s.regs) :=
  ⟨stK true, tB, obsKeep_tB, by rw [regs_stK]; exact LtbCt0Witness.census⟩

/-- **D2049 joint witness of `ObsKeepFacts.featureAt_of_obsKeep`.** -/
theorem featureAt_of_obsKeep_witness : ∃ (s t : State), CT0T6.ObsKeep s t :=
  ⟨stK true, tB, obsKeep_tB⟩

/-- **D2049 joint witness of `ObsKeepFacts.featureAt_congr`.** -/
theorem featureAt_congr_witness : ∃ (r r' : Regs), r.FeatureImpl = r'.FeatureImpl :=
  ⟨(stK true).regs, tB.regs, obsKeep_tB.feat.symm⟩

/-- **D2049 joint witness of `ObsKeepFacts.agree_pstate`** (`ls = [EL]`, `stK true` vs `tB`). -/
theorem agree_pstate_witness :
    ∃ (ls : List Loc) (r r' : Regs), (Agree ls r r') ∧
      ∃ (f : PField), (Loc.pstate f ∈ ls) :=
  ⟨[.pstate .EL], (stK true).regs, tB.regs,
    fun l hl => obsKeep_tB.out l (by simp at hl; subst hl; decide +kernel), .EL, by simp⟩

end IsaWitness.Release.Export.ObsKeepFactsWitness
