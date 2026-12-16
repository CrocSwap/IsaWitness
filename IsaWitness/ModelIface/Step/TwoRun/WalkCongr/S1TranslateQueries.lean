/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.S1WalkQueries
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-!
# Walk Congruence (b) W3 — Stage-1 Translate Queries (Part 1)

Replays `Leak/Walk/S1TranslateQueries.lean` under `WalkCongr`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option linter.unusedSectionVars false
set_option maxRecDepth 16000

#scoped_call_slice ArmFull.Functions.undefined_TLBLine
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [] take 8 by walk_congr_step

#scoped_call_slice ArmFull.Functions.HaveTME
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [] take 8 by walk_congr_step

#scoped_call_slice ArmFull.Functions.HaveSVE
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [] take 8 by walk_congr_step

theorem WalkCongrLeaf.ArmFull.Functions.SetInGuardedPage (b : Bool) :
    WalkCongr (_root_.ArmFull.Functions.SetInGuardedPage b) := by
  unfold _root_.ArmFull.Functions.SetInGuardedPage
  exact congrWriteBool .InGuardedPage b

#scoped_call_slice ArmFull.Functions.S1TLBLookup
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [] take 8 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_S1Enabled
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_S1MinTxSZ
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_MaxTxSZ
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_S1TxSZFaults
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_S1ICacheEnabled
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.ConstrainUnpredictableBool
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_SettingAccessFlagPermitted
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_SettingDirtyStatePermitted
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_congr_step

