/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.System.KeyedWitness
public import IsaWitness.Std.Cycle.Proof.S3CensusEncQ
public import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Forms.System.KeyedWitness

/-! # D338: `EncProgs` for the keyed `MRS` / `MSR` witnesses (the inventory's `Mrs` / `Msr` rows) -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

theorem encProgs_mrs_keyed : EncProgs IsaWitness.Std.Forms.System.Mrs.keyedWitness := by
  ca_cases
  all_goals first | exact trivial | (simp only [SysEncQ, EncRangeC]; omega)

theorem encProgs_msr_keyed : EncProgs IsaWitness.Std.Forms.System.Msr.keyedWitness := by
  ca_cases
  all_goals first | exact trivial | (simp only [SysEncQ, EncRangeC]; omega)

end

end IsaWitness.Std.Cycle.Proof
