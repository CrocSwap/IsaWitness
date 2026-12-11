/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseSystemDecoderOutcome
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsReadRowsCatalogue
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Complete A64 decoder outcome for the MRS selectors with checked EL0-Undefined handlers. -/
theorem gb10_mrsUndefined_selected {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (listed : Mrs.selector x ∈ MrsRead.undefinedKeys) (ready : UserReady Mrs.form s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s := by
  apply gb10_mrs_decoderOutcome_of_execute x s ready phase latch matched
  let after : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
  have live : CycleExecReady after := cycleExecReady_see s Mrs.form.seeIndex phase
  exact cycleDecodeOutcome_of_undefined (MrsRead.execute_undefined x after listed
    ((cycleExecReady_iff after).1 live).1.user.el0) (Decode.cycleExecReady_sameRegs (s := after) rfl live)

end IsaWitness.Chip.GB10
end

