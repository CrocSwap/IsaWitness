/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.EdscrHdeCore
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-!
# `WalkCongr.EdscrHdeLeavesA`: `EdscrHdeIndep` leaves (Part A)

Add-only replay of `WalkCongr/{Oracle,Devices,MPAM,Start,WalkState,LeafAttributes}` under
`EdscrHdeIndep` (invariance under non-`HDE` bits of `Register._EDSCR`), plus
`CreateAccDescIFetch`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false

theorem EdscrHdeLeaf.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    EdscrHdeIndep (IsFeatureImplemented f) := ehFeature f

#scoped_call_slice ArmFull.Functions.NoFault__1
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 19 by eh_step

#scoped_call_slice ArmFull.Functions.undefined_AddressDescriptor
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 30 by eh_step

#scoped_call_slice ArmFull.Functions.undefined_S1TTWParams
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 30 by eh_step

#scoped_call_slice ArmFull.Functions.SecurityStateAtEL
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 30 by eh_step

#scoped_call_slice ArmFull.Functions.GenMPAMatEL
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 30 by eh_step

private theorem ehImpDefSharedSMCU :
    EdscrHdeIndep (_root_.ArmFull.Functions.__IMPDEF_boolean "Shared SMCU") := by
  simp only [_root_.ArmFull.Functions.__IMPDEF_boolean, _root_.ArmFull.Functions.ImpDefBool,
    String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact ehPure _

private theorem ehImpDefLabelPrec :
    EdscrHdeIndep (_root_.ArmFull.Functions.__IMPDEF_boolean "MPAMSM_EL1 label precedence") := by
  simp only [_root_.ArmFull.Functions.__IMPDEF_boolean, _root_.ArmFull.Functions.ImpDefBool,
    String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact ehPure _

theorem EdscrHdeLeaf.ArmFull.Functions.GenMPAMatEL (acctype : AccessType) (el : BitVec 2) :
    EdscrHdeIndep (_root_.ArmFull.Functions.GenMPAMatEL acctype el) := by
  unfold _root_.ArmFull.Functions.GenMPAMatEL
  refine ehRunE (ehBindE ?_ (fun _ => ?_))
  · exact ehBindE (ehLiftE (ehOccLabel 768))
      (fun label => ehLiftE (ehUnknownVector label 2))
  · refine ehBindE (ehLiftE (EdscrHdeLeaf.ArmFull.Functions.SecurityStateAtEL el)) ?_
    intro security
    dsimp only
    eh_step
    · exact ehPstateLift (fun p => _root_.ArmFull.Functions.ELFromM32 p.M)
        (fun p => EdscrHdeLeaf.ArmFull.Functions.ELFromM32 p.M)
    all_goals
      try exact ehImpDefSharedSMCU
      try exact ehImpDefLabelPrec
      eh_step
      all_goals
        try exact ehImpDefSharedSMCU
        try exact ehImpDefLabelPrec

#scoped_call_slice ArmFull.Functions.CreateAccDescIFetch
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 30 by eh_step

#scoped_call_slice ArmFull.Functions.CreateAccDescGPR
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 30 by eh_step

#scoped_call_slice ArmFull.Functions.TranslationRegime
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_GetTranslationStartInfo
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_TTEntryAddress
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_DecodeDescriptorType
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_OAOutOfRange
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1NextWalkStateTable
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_BlocknTFaults
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.__UNKNOWN_TTWState
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 15 by eh_step

#scoped_call_slice ArmFull.Functions.__UNKNOWN_AddressDescriptor
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 15 by eh_step

#scoped_call_slice ArmFull.Functions.__UNKNOWN_bits
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 15 by eh_step

#scoped_call_slice ArmFull.Functions.S1ConstrainUnpredictableRESMAIR
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 20 by eh_step
