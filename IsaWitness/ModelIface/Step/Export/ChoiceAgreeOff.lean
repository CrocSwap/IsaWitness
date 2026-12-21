/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Agreement.Internal.CycleReads
public import IsaWitness.ModelIface.Step.TwoRun.CycleChoice
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Step.TwoRun.ProfileOff
public import IsaWitness.ModelIface.Step.TwoRun.OccPair
public import IsaWitness.ModelIface.Step.TwoRun.TpiPoll
import IsaWitness.ModelIface.Step.Agreement.Internal.PollPubAgreement
/-!
# `ModelIface.Step.ChoiceAgreeOff`: choice/occ frames over configuration reads

The `IsaWitness.ModelIface.Step.TwoRun.CycleChoice` frames (`takePending_false_choice_agree`, `pmuInstSpec_choice_agree`,
`spePre_choice_agree`, `pmuInstRetired_choice_agree`) assume `Agree pollLocs` or `Agree midLocs`,
which list `CycleAmbient` values (`_EDSCR`, `PMUEventAccumulator`, the SPE sample registers) and
`PSTATE` flags. The frames here assume agreement only on `ctlReads`: configuration and enable
registers, disjoint from `CycleAmbient`, from the `PSTATE` flags other than `EL`/`nRW`, and from
the general-purpose registers (`ctlReads_disj_*`, by `decide`).

The `PMUEvent` frames (`pmuEvent_keeps_choice`, `pmuEvent_choice_agreeOff`, same namespace) are in
the Arch export module `ModelIface.Arch.Export.PmuOcc`: they need no register agreement at all.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg


namespace IsaWitness.ModelIface.Step.ChoiceAgreeOff
set_option autoImplicit false

/-- Configuration and enable registers read by the interrupt poll, the PMU event update and the
SPE pre-execution query at EL0 with debug and profiling off. `__GIC_Pending` is environment input:
the arrival of an interrupt is public (reviewer-2). No `CycleAmbient` location, no `PSTATE` flag
other than `EL`/`nRW`, no general-purpose or SIMD register, no counter or sample value and no
address is listed (`ctlReads_disj_*`). -/
@[expose] def ctlReads : List Loc :=
  [.field .FeatureImpl, .bBitVec_32 .SCR, .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2,
    .pstate .EL, .pstate .nRW, .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2,
    .bBitVec_64 .SCTLR_EL3, .bBitVec_64 .MDCCSR_EL0, .bBitVec_32 ._HCR, .bBitVec_64 .HCRX_EL2,
    .bOption_InterruptID .__GIC_Pending, .bBitVec_64 .MDCR_EL2, .bBitVec_64 .MDCR_EL3,
    .bBitVec_64 .PMCR_EL0, .bInt .NUM_PMU_COUNTERS, .bVector_BitVec_64_32 .PMEVTYPER_EL0,
    .bVector_BitVec_32_31 ._PMEVTYPER, .bBitVec_64 .BRBCR_EL1, .bBitVec_64 .BRBCR_EL2,
    .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR_EL3,
    .bBitVec_64 .PMBLIMITR_EL1, .bBitVec_64 .PMBSR_EL1, .bBitVec_64 .PMSCR_EL1,
    .bBitVec_64 .PMSCR_EL2, .bBitVec_64 .PMSIDR_EL1]

/-- No `ctlReads` location overlaps a `CycleAmbient` location. -/
theorem ctlReads_disj_ambient :
    (CycleAmbient.all fun l => ctlReads.all fun w => !w.overlaps l) = true := by
  decide

/-- No `ctlReads` location overlaps a `PSTATE` location other than `EL` and `nRW` (`.nzcv` is the
whole register). -/
theorem ctlReads_disj_pstate :
    ((Mem.CallFootprintCore.allPStateLocs.filter
        (fun l => l != .pstate .EL && l != .pstate .nRW)).all
      fun l => ctlReads.all fun w => !w.overlaps l && !l.overlaps w) = true := by
  decide

/-- No `ctlReads` location overlaps a general-purpose register. -/
theorem ctlReads_disj_gpr :
    (((List.finRange 31).map Loc.gpr).all fun l => ctlReads.all fun w => !w.overlaps l) = true := by
  decide

/-- No `ctlReads` location overlaps a SIMD/SVE register (`Z`, its `V` view, `P`). -/
theorem ctlReads_disj_simd :
    (((List.finRange 32).map Loc.z ++ (List.finRange 32).map Loc.vlow ++
      (List.finRange 16).map Loc.p).all fun l => ctlReads.all fun w => !w.overlaps l) = true := by
  decide

/-- `_EDSCR` (debug status, in `CycleAmbient`) is not in `ctlReads`. -/
theorem edscr_not_ctlReads : Loc.bBitVec_32 ._EDSCR ∉ ctlReads := by decide

variable [IsaWitness.ModelIface.Step.StepFacts]

/-! ## `SPEPreExecution` (G4 P3)

`StatisticalProfilingEnabled__1` draws `occLabel 590`/`591` on entry, so `SPEPreExecution` does not
keep `choiceOcc` on its own. Two runs from equal `choiceOcc` still end with equal `choiceOcc`, from
agreement on `SpeQuery.speReads` alone (lane M3's `statisticalProfilingQuery`). Those reads hold
none of the seven `ctlReads` entries outside `cyclePubP` (`speReads_avoids_nonPub`). -/

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- `speReads` is inside `ctlReads`, so `Agree ctlReads` gives it. -/
theorem speReads_sub_ctlReads :
    (UserView.SpeQuery.speReads.all fun l => ctlReads.contains l) = true := by decide

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- `speReads` holds none of MDCCSR_EL0, `__GIC_Pending`, PMCR_EL0, PMEVTYPER_EL0, `_PMEVTYPER`,
BRBCR_EL1, BRBCR_EL2. -/
theorem speReads_avoids_nonPub :
    (([.bBitVec_64 .MDCCSR_EL0, .bOption_InterruptID .__GIC_Pending, .bBitVec_64 .PMCR_EL0,
      .bVector_BitVec_64_32 .PMEVTYPER_EL0, .bVector_BitVec_32_31 ._PMEVTYPER,
      .bBitVec_64 .BRBCR_EL1, .bBitVec_64 .BRBCR_EL2] : List Loc).all
      fun l => UserView.SpeQuery.speReads.all fun w => !w.overlaps l) = true := by decide

/-- **Pair**: `SPEPreExecution ()` under `Debug.Off` from agreement on `speReads` only. -/
theorem spePre_choice_agreeOff {s₁ s₂ t₁ t₂ : State}
    (hoff₁ : Debug.Off s₁) (hoff₂ : Debug.Off s₂)
    (hreg : Agree UserView.SpeQuery.speReads s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (h₁ : SPEPreExecution () s₁ = .ok () t₁)
    (h₂ : SPEPreExecution () s₂ = .ok () t₂) :
    t₁.choiceState = t₂.choiceState ∧ t₁.choiceOcc = t₂.choiceOcc := by
  obtain ⟨u₁, hu₁, -, -, -, -⟩ := hoff₁.speOff s₁ ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u₂, hu₂, -, -, -, -⟩ := hoff₂.speOff s₂ ⟨rfl, rfl, rfl, rfl⟩
  unfold SPEPreExecution at h₁ h₂
  simp only [bind, EStateM.bind, hu₁, hu₂, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
    at h₁ h₂
  cases h₁; cases h₂
  obtain ⟨_, _, hcs', hocc'⟩ := IsaWitness.ModelIface.Step.TwoRun.choiceAgree_of_query_requires
    (CycleReads.QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled ())
    (UserView.SpeQuery.statisticalProfilingQuery ()) hreg hcs hocc hu₁ hu₂
  exact ⟨hcs', hocc'⟩

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- The TPI poll's draw-steering reads (`PollPub.pollPubReads`) are inside `ctlReads`. -/
theorem pollPubReads_sub_ctlReads :
    (PollPub.pollPubReads.all fun l => ctlReads.contains l) = true := by decide

end IsaWitness.ModelIface.Step.ChoiceAgreeOff
