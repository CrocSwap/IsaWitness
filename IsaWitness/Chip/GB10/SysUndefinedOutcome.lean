/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseSystemDecoderOutcome
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SysUndefinedKeys
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The decoded SYS instruction for an allocated EL0-Undefined selector, with arbitrary Rt. -/
theorem gb10_sysUndefined_selected {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (selected : (x.op1, x.crn, x.crm, x.op2) ∈ sysEl0UndefinedKeys)
    (ready : UserReady Sys.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  apply gb10_sys_decoderOutcome_of_execute x s ready phase encoding matched
  let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have phaseAfter : CycleExecReady after := cycleExecReady_see s Sys.form.seeIndex phase
  exact cycleDecodeOutcome_of_undefined
    (sysExecute_undefined_of_key x after selected ((cycleExecReady_iff after).1 phaseAfter).1.user.el0)
    phaseAfter

end IsaWitness.Chip.GB10
end
