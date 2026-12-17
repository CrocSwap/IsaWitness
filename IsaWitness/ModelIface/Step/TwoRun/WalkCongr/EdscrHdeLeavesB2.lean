/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.EdscrHdeLeavesB1
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-!
# `WalkCongr.EdscrHdeLeavesB`: `EdscrHdeIndep` leaves (Part B)

Add-only replay of `WalkCongr/{S1WalkQueries,S1TTWParams,S1TranslateQueries,
S1TranslateQueries2,S1Permissions,LeafAttributes}` under `EdscrHdeIndep`, plus the
`HDE`-only proof of `EdscrHdeLeaf.ArmFull.Functions.HaltOnBreakpointOrWatchpoint`.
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

#scoped_call_slice ArmFull.Functions.AArch64_GetS1TTWParams
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 40 by eh_step

#scoped_call_slice ArmFull.Functions.undefined_TLBLine
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.HaveTME
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.HaveSVE
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.S1TLBLookup
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1Enabled
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1MinTxSZ
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_MaxTxSZ
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1TxSZFaults
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1ICacheEnabled
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.ConstrainUnpredictableBool
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_SettingAccessFlagPermitted
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_SettingDirtyStatePermitted
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1DisabledOutput
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1OutputMECID
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by eh_step

#scoped_call_slice ArmFull.Functions.CreateFaultyAddressDescriptor
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 12 by eh_step


