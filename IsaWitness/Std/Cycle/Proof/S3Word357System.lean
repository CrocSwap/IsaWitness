/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Word357Keyed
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

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem regCases357S_MsrImmediate : RegCases357S Forms.System.MsrImmediate.fullWitness := by
  unfold RegCases357S
  ca_cases
  all_goals exact trivial

theorem regCases357S_Sys : RegCases357S Forms.System.Sys.fullWitness := by
  unfold RegCases357S
  ca_cases
  all_goals exact trivial

theorem regCases357S_Sysl : RegCases357S Forms.System.Sysl.fullWitness := by
  unfold RegCases357S
  ca_cases
  all_goals exact trivial

theorem regCases357S_Sysp : RegCases357S Forms.System.Sysp.fullWitness := by
  unfold RegCases357S
  ca_cases
  all_goals exact trivial

end
end IsaWitness.Std.Cycle.Proof
