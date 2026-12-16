/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Start
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.MPAM
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-!
# Walk Congruence (b) W3 — Next-State Walk Queries

Replays `Leak/Walk/WalkState.lean` under `WalkCongr`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option linter.unusedSectionVars false

#scoped_call_slice ArmFull.Functions.AArch64_S1NextWalkStateTable
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_BlocknTFaults
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 8 by walk_congr_step

#scoped_call_slice ArmFull.Functions.__UNKNOWN_TTWState
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf] inlining []
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.__UNKNOWN_AddressDescriptor
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf] inlining []
  take 6 by walk_congr_step

#scoped_call_slice ArmFull.Functions.__UNKNOWN_bits
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf] inlining []
  take 6 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_S1NextWalkStateLeaf
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_S1NextWalkStateLeaf
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.AArch64_S1NextWalkStateLeaf
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 12 by walk_congr_step
