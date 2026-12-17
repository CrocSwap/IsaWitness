/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.EdscrHdeLeavesA2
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
