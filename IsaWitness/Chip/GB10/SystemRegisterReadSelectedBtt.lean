/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SystemSelectedBtt
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SystemReadBtt
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.SystemReadNoSee
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemSelectedBtt
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

theorem gb10_mrs_btt {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s :=
  Decode.mrs_btt x s ready step (gb10_takenBtiEdge_of_matches [] s ready step.off encoding matched)
    (gb10_mrs_access_run x {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs} matched)

end IsaWitness.Chip.GB10
end
