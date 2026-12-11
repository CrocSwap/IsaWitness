/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SvcLiveness
public import IsaWitness.Chip.GB10.SystemDecodeLiveness
public import IsaWitness.Std.UserView.Decode.Forms.Internal.UdfNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import all IsaWitness.Chip.GB10.SvcLiveness
import all IsaWitness.Chip.GB10.SystemDecodeLiveness
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SystemBarrierNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarIndexedMemoryBtt
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemControlNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
public import IsaWitness.Std.UserView.Decode.SysReg.Defs.SystemAliasBttCatalogue

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.UserView.Btt
open IsaWitness.Std.Exception IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.System IsaWitness.Std.Forms.Branch
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem gb10_dmb_btt {real : Type} [SailReal real] (x : Dmb.Fields) (s : State)
    (ready : UserReady Dmb.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Dmb.encode x)) s :=
  Decode.dmb_btt x s ready step
    (gb10_takenBtiEdge_of_matches [4096, 4097] s ready step.off encoding matched)

open Forms.System.Udf in
theorem gb10_udf_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.udf_btt x s ready step (gb10_takenBtiEdge_of_matches [] s ready step.off encoding matched)

open Forms.System.Svc in
private theorem gb10_supervisorCall_taken (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) (ns : NonSecureCycle s.regs) :
    let after := {s with regs := Register.SEE.set Svc.form.seeIndex s.regs}
    ∃ final, execute_aarch64_instrs_system_exceptions_runtime_svc x.imm16 after =
      .error (.User (.Error_ExceptionTaken ())) final := by
  let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have halted : haltedAt after.regs = false :=
    (show haltedAt s.regs = false from haltedAt_of_off step.off)
  have quiet : CatchQuiet after := catchQuiet_of_off s s step.off (same_refl' s)
  have latch : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  exact svc_execute_taken x.imm16 after user halted quiet latch matched ns step.off.mdscr.1

open Forms.System.Svc in
theorem gb10_svc_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) (ns : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.svc_btt x s ready step
    (gb10_takenBtiEdge_of_matches [] s ready step.off encoding matched)
    (gb10_supervisorCall_taken x s ready step encoding matched ns)

theorem gb10_brk_btt {real : Type} [SailReal real] (x : Brk.Fields) (s : State)
    (ready : UserReady Brk.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Brk.encode x)) s :=
  Decode.brk_btt x s ready step (brkLeaf_noME x s ready step.off encoding matched).2

theorem gb10SystemExceptionBranchScope : SystemExceptionBranchScope (fun s => MatchesChipFull gb10 s.regs) where
  bti := fun sites s ready off latch matched => gb10_takenBtiEdge_of_matches sites s ready off latch matched
  breakpoint := fun x s ready step latch matched => (brkLeaf_noME x s ready step.off latch matched).2
  supervisorCall := gb10_supervisorCall_taken

end IsaWitness.Chip.GB10
end
