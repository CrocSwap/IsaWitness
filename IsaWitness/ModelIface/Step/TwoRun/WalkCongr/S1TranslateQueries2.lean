/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.S1TranslateQueries
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-!
# Walk Congruence (b) W3 — Stage-1 Translate Queries (Part 2)

Replays `Leak/Walk/S1TranslateQueries2.lean` under `WalkCongr`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option linter.unusedSectionVars false
set_option maxRecDepth 16000

#scoped_call_slice ArmFull.Functions.AArch64_S1DisabledOutput
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 20 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_S1OutputMECID
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.CreateFaultyAddressDescriptor
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [] take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_GenerateDebugExceptions
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 16 by walk_congr_step

#scoped_call_slice ArmFull.Functions.HaltOnBreakpointOrWatchpoint
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 16 by walk_congr_step
