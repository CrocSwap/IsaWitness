/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.LeafAttributes
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Oracle
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-! Paired setup and completion queries for the stage-one walk. -/


variable [IsaWitness.ModelIface.Step.StepFacts]
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure

@[expose] public section

#scoped_call_slice ArmFull.Functions.AArch64_S1SLTTEntryAddress
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 9 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_S1DCacheEnabled
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [] take 8 by walk_query_step

#scoped_call_slice ArmFull.Functions.StageOA
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 10 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_ContiguousBitFaults
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.NormalNCMemAttr
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [] take 8 by walk_query_step

#scoped_call_slice ArmFull.Functions.undefined_DescriptorType
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [] take 8 by walk_query_step
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure

@[expose] public section

#scoped_call_slice ArmFull.Functions.AArch64_S1EPD
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_TTWalkMECID
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_S1AMECFault
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.ContiguousSize
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [] take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_S1InitialTTWState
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

@[expose] public section

#scoped_call_slice ArmFull.Functions.undefined_TLBRecord
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [] take 8 by walk_query_step

set_option maxRecDepth 16000 in
theorem C6WalkQueryLeaf.impdefCacheMaintenanceAccessFlag :
    Checked (__IMPDEF_boolean "Generate access flag fault on IC/DC operations") := by
  exact pairedPure true
end
end
