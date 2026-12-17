/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.EdscrHdeLeavesA3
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

#scoped_call_slice ArmFull.Functions.AArch64_S1SLTTEntryAddress
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1DCacheEnabled
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.StageOA
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_ContiguousBitFaults
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.NormalNCMemAttr
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.undefined_DescriptorType
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1EPD
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 15 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_TTWalkMECID
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1AMECFault
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 20 by eh_step

#scoped_call_slice ArmFull.Functions.ContiguousSize
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step

#scoped_call_slice ArmFull.Functions.AArch64_S1InitialTTWState
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 28 by eh_step

#scoped_call_slice ArmFull.Functions.undefined_TLBRecord
  using EdscrHdeIndep as EdscrHdeLeaf reusing []
  inlining [] take 10 by eh_step


