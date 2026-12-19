/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Start
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.MPAM
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Oracle
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-! Paired next-state walk queries. -/


variable [IsaWitness.ModelIface.Step.StepFacts]
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure

public section

#scoped_call_slice ArmFull.Functions.AArch64_S1NextWalkStateTable
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_BlocknTFaults
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 8 by walk_query_step

#scoped_call_slice ArmFull.Functions.__UNKNOWN_TTWState
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf] inlining []
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.__UNKNOWN_AddressDescriptor
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf] inlining []
  take 6 by walk_query_step

#scoped_call_slice ArmFull.Functions.__UNKNOWN_bits
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf] inlining []
  take 6 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_S1NextWalkStateLeaf
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 12 by walk_query_step
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure

public section

#scoped_call_slice ArmFull.Functions.AArch64_S1NextWalkStateLeaf
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 12 by walk_query_step
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure

public section

#scoped_call_slice ArmFull.Functions.AArch64_S1NextWalkStateLeaf
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 12 by walk_query_step
end
end
