/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3CensusEncQ
public import IsaWitness.Std.Forms.System.Immediate
public import IsaWitness.Std.Forms.System.ImmediateComplete
public import IsaWitness.Std.Forms.System.Sysl
public import IsaWitness.Std.Forms.System.Sysp
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Forms.System.ImmediateComplete
import all IsaWitness.Std.Forms.System.Sysl
import all IsaWitness.Std.Forms.System.Sysp
import all IsaWitness.Std.Forms.System.Sysp.Defs
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

/-! The four non-keyed system forms use access checks, system instructions and PSTATE
updates. None dispatches an MRS or MSR register transfer. -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public theorem encProgs_msrImmediate : EncProgs Forms.System.MsrImmediate.fullWitness := by
  unfold EncProgs
  ca_cases
  all_goals exact trivial

public theorem encProgs_sys : EncProgs Forms.System.Sys.fullWitness := by
  unfold EncProgs
  ca_cases
  all_goals exact trivial

public theorem encProgs_sysl : EncProgs Forms.System.Sysl.fullWitness := by
  unfold EncProgs
  ca_cases
  all_goals exact trivial

public theorem encProgs_sysp : EncProgs Forms.System.Sysp.fullWitness := by
  unfold EncProgs
  ca_cases
  all_goals exact trivial

end IsaWitness.Std.Cycle.Proof
