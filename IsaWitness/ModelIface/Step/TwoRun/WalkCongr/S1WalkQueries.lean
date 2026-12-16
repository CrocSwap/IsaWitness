/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.LeafAttributes
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-!
# Walk Congruence (b) W3 — Stage-1 Walk Setup & Completion Queries

Replays `Leak/Walk/S1WalkQueries.lean` under `WalkCongr`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option linter.unusedSectionVars false

#scoped_call_slice ArmFull.Functions.AArch64_S1SLTTEntryAddress
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 9 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_S1DCacheEnabled
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [] take 8 by walk_congr_step

#scoped_call_slice ArmFull.Functions.StageOA
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 10 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_ContiguousBitFaults
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.NormalNCMemAttr
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [] take 8 by walk_congr_step

#scoped_call_slice ArmFull.Functions.undefined_DescriptorType
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [] take 8 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_S1EPD
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_TTWalkMECID
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_S1AMECFault
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.ContiguousSize
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [] take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_S1InitialTTWState
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.undefined_TLBRecord
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [] take 8 by walk_congr_step

set_option maxRecDepth 16000 in
theorem WalkCongrLeaf.impdefCacheMaintenanceAccessFlag :
    WalkCongr (__IMPDEF_boolean "Generate access flag fault on IC/DC operations") := by
  exact congrPure true
