/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SysDefaultNoME
public import IsaWitness.Chip.GB10.SysGcsNoME
public import IsaWitness.Chip.GB10.SysRctxNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SysInstructionKeys

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Complete raw SYS decoder model-error exclusion reduces to the selected cache wrapper.
The default, immediate-Undefined, RCTX and GCS families use their checked source results. -/
theorem gb10_sys_noME_of_cache {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (ready : UserReady Sys.form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (gcs : Gb10ScrGcsEnRes0 s)
    (cache : (x.op1, x.crn, x.crm, x.op2) ∈ sysCacheKeys →
      NoME (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s) :
    NoME (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  by_cases allocated : (x.op1, x.crn, x.crm, x.op2) ∈ sysAllocatedKeys
  · rcases gb10_sys_allocated_cases allocated with undefined | rctx | guarded | maintenance
    · exact gb10_sys_default_noME x s ready phase latch shape (.inr undefined)
    · exact gb10_sys_rctx_noME x s rctx ready phase latch shape
    · exact gb10_sys_gcs_noME x s guarded ready phase latch shape gcs
    · exact cache maintenance
  · exact gb10_sys_default_noME x s ready phase latch shape (.inl allocated)

end IsaWitness.Chip.GB10
end
