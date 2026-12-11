/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseSystemDecoderOutcome
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrUnallocatedCrn
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Every op1, CRm, op2 and Rt in the eight unallocated op0 = 2 banks has an
actual decoder receipt, including the resulting execution phase. -/
theorem gb10_msrUnallocatedCrn_selected {real : Type} [SailReal real] (x : Msr.Fields) (s : State)
    (op0 : x.o0 = 0#1) (key : x.crn ∈ msrUnallocatedWriteCrns)
    (ready : UserReady Msr.form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Msr.encode x)) s := by
  apply gb10_msr_decoderOutcome_of_execute x s ready phase latch matched
  let after : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
  have live : CycleExecReady after := cycleExecReady_see s Msr.form.seeIndex phase
  obtain ⟨finish, actual, same⟩ :=
    msrExecute_undefined_of_unallocatedCrn x after op0 key ((cycleExecReady_iff after).1 live).1.user
  exact cycleDecodeOutcome_of_undefined actual (Decode.cycleExecReady_sameRegs same live)

end IsaWitness.Chip.GB10
end

