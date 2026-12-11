/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
public import IsaWitness.Chip.GB10.SystemDecodeLiveness
public import IsaWitness.Chip.GB10.MsrRegisterDecode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

theorem gb10_mrs_decoderOutcome_of_execute {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (execute : let after : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
      DecoderOutcome (Mrs.execute x) after) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s := by
  let after : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
  let body := fun y : Mrs.Fields => (do Mrs.access y; Mrs.execute y : SailM Unit)
  apply gb10_decoderOutcome_atPrefix (model := body) (sites := []) x s ready phase encoding matched
    (Mrs.decode_eq real x _ s ready)
  intro _ _
  have actual : body x after = Mrs.execute x after :=
    Regime.bind_okS (gb10_mrs_access_run x after matched)
  exact decoderOutcome_of_eq actual execute



theorem gb10_msr_decoderOutcome_of_execute {real : Type} [SailReal real] (x : Msr.Fields) (s : State)
    (ready : UserReady Msr.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (execute : let after : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
      DecoderOutcome (Msr.execute x) after) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Msr.encode x)) s := by
  let after : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
  let body := fun y : Msr.Fields => (do Msr.access y; Msr.execute y : SailM Unit)
  apply gb10_decoderOutcome_atPrefix (model := body) (sites := []) x s ready phase encoding matched
    (Msr.decode_eq real x _ s ready)
  intro _ _
  have actual : body x after = Msr.execute x after :=
    Regime.bind_okS (gb10_msr_access_run x after matched)
  exact decoderOutcome_of_eq actual execute



theorem gb10_sys_decoderOutcome_of_execute {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (ready : UserReady Sys.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (execute : let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
      DecoderOutcome (Sys.execute x) after) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  let body := fun y : Sys.Fields => (do Sys.access y; Sys.execute y : SailM Unit)
  apply gb10_decoderOutcome_atPrefix (model := body) (sites := []) x s ready phase encoding matched
    (Sys.decode_eq real x _ s (BtiStep.ready_see Sys.form s ready))
  intro _ _
  have actual : body x after = Sys.execute x after :=
    Regime.bind_okS (gb10_sys_access_run x after matched)
  exact decoderOutcome_of_eq actual execute


end IsaWitness.Chip.GB10
end
