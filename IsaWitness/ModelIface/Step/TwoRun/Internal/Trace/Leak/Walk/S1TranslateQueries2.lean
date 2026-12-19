/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.S1TranslateQueries
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option maxRecDepth 16000

@[expose] public section

local macro "walk_q_step2" : tactic => `(tactic| (
  walk_query_step
  all_goals first
    | exact checkedRegRead Register._DBGPRCR (fun h => (congrArg Register._DBGPRCR.get h).symm)
    | exact checkedRegRead Register._EDSCR (fun h => (congrArg Register._EDSCR.get h).symm)
    | exact checkedRegRead Register._DBGOSDLR (fun h => (congrArg Register._DBGOSDLR.get h).symm)
    | exact checkedRegRead Register.DBGEN (fun h => (congrArg Register.DBGEN.get h).symm)
    | exact checkedRegRead Register.RLPIDEN (fun h => (congrArg Register.RLPIDEN.get h).symm)
    | exact checkedRegRead Register.SPIDEN (fun h => (congrArg Register.SPIDEN.get h).symm)
    | exact checkedRegRead Register.RTPIDEN (fun h => (congrArg Register.RTPIDEN.get h).symm)
    | skip))

#scoped_call_slice ArmFull.Functions.AArch64_S1DisabledOutput
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer]
  take 20 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_S1OutputMECID
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.CreateFaultyAddressDescriptor
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [] take 12 by walk_query_step

#scoped_call_slice ArmFull.Functions.AArch64_GenerateDebugExceptions
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 16 by walk_q_step2

#scoped_call_slice ArmFull.Functions.HaltOnBreakpointOrWatchpoint
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 16 by walk_q_step2
end
end
