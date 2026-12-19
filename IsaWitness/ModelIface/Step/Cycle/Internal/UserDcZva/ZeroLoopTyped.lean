/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroLoopV3T
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.WalkV3.Address
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AbortNoOk
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.S3TypedWalkTraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.NoSveTraceEq
public import IsaWitness.ModelIface.Arch.Interface.S3DcTranslate

/-! # D378/A26/D1167: `ZeroLoopTyped` — DC ZVA loop V3-empty from walk controls (Row 143) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- **D1167 `ZeroLoopTyped` (Row 143)**: derive empty `dataVATraceV3` and `NoSveDataZva` on any
returning `AArch64_DataMemZero` run from actual translated walk (`S3DcTranslate.Facts` +
`translateAddress_walkEventV3` + `Sve.quiet`) and low-level controls, without `DataMemRelease`
and without assuming walk trace emptiness or `NoSveData`. -/
theorem zeroLoop_noDataV3_of_controls
    [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
    (regval va : BitVec 64) (acc : AccessDescriptor) (size : Int) {c : Cfg}
    (hk : acc.acctype = .AccessType_DCZero) (s t : State)
    (scope : DcScope (bumpState 1677 s) va acc c)
    (hmte : featureAt s.regs .FEAT_MTE2 = false)
    (htme : featureAt s.regs .FEAT_TME = false)
    (htlb : Register.__tlb_enabled.get s.regs = false)
    (hrme : featureAt s.regs .FEAT_RME = false)
    (hreg : runVal (TranslationRegime EL0) (bumpState 1677 s) = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (reads : ∀ (ad : AddressDescriptor) (u : State),
      AArch64_TranslateAddress va acc true size (bumpState 1677 s) = .ok ad u →
      ∀ pa len v ak tag, Event.memRead pa len v ak tag ∈ eventDelta (bumpState 1677 s) u →
        pa ∈ (translate c (memOf (bumpState 1677 s)) (accessOf acc true) va).reads)
    (hrun : AArch64_DataMemZero regval va acc size s = .ok () t) :
    EventsPrefixZva s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t := by
  refine dataMemZero_V3T regval va acc size hk s t hmte htme
    (fun v f u1 u2 => abort_noOk v f u1 () u2) ?_ hrun
  intro ad u htr
  obtain ⟨ad', u', htr', _, _, _, hregs', _, _, _, _⟩ := hDc.translateAddress_cache scope size
  rw [htr] at htr'
  cases htr'
  obtain ⟨hpref, hwalk⟩ :=
    translateAddress_walkEventV3 va acc true size scope.el0 (bumpState 1677 s) u ad
      htlb hrme hreg hmde hhde htr
  have hv3 : dataVATraceV3 (eventDelta (bumpState 1677 s) u) = [] := by
    apply Sve.quiet hwalk
    rintro _ he pa len v ak tag rfl
    exact (scope.descMem pa (reads ad u htr pa len v ak tag he) 0 (by decide)).2.1
  have hlen := dataVATraceV3_length (eventDelta (bumpState 1677 s) u)
  rw [hv3, List.length_nil] at hlen
  have hv2 : dataVATraceV2 (eventDelta (bumpState 1677 s) u) = [] :=
    List.length_eq_zero_iff.mp (by omega)
  have hns : NoSveData (bumpState 1677 s) u := noSveData_of_traceEq (hv3.trans hv2.symm)
  obtain ⟨δ, hδ⟩ := hpref; exact ⟨hregs', ⟨δ, hδ⟩, hv3, hns⟩

end IsaWitness.Std.Leak
