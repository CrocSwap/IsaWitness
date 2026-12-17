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


