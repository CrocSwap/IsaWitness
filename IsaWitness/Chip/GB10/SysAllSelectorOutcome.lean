/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SysCacheDispatch
import all IsaWitness.Chip.GB10.SysSelectorPartition
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SysInstructionKeys

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Combine the checked selector partition with the outcome of the selected cache operation. -/
theorem gb10_sys_outcome_of_cache {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (ready : UserReady Sys.form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (gcs : Gb10ScrGcsEnRes0 s)
    (cache : (x.op1, x.crn, x.crm, x.op2) ∈ sysCacheKeys →
      DecoderOutcome (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  by_cases allocated : (x.op1, x.crn, x.crm, x.op2) ∈ sysAllocatedKeys
  · rcases gb10_sys_allocated_cases allocated with undefined | rctx | guarded | maintenance
    · exact gb10_sysUndefined_selected x s undefined ready phase latch shape.hardware.full
    · exact gb10_sysRctx_selected x s rctx ready phase latch shape
    · exact gb10_sysGcs_selected x s guarded ready phase latch shape gcs
    · exact cache maintenance
  · exact gb10_sysUnallocated_selected x s allocated ready phase latch shape

end IsaWitness.Chip.GB10
end
