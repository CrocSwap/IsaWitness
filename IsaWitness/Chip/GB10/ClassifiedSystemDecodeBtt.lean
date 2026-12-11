/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemReadAgreement
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemWriteAgreement
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemInstrAgreement
public import IsaWitness.Std.UserView.Agreement.Internal.SequentialAgreement
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
public import IsaWitness.Std.Model.BtiStep
public import IsaWitness.Chip.GB10.SystemDecodeLiveness
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ProgramBtt
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrWrapper

public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemSelectedBtt
import IsaWitness.Chip.GB10.MsrRegisterDecode

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System IsaWitness.Std.UserView.LocAlg
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

theorem mrs_btt_of_checked {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (checked : A64EL0OK (AArch64_SysRegRead (2 + x.o0.toNat : Nat) x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat s) ∧ NoSee (AArch64_SysRegRead (2 + x.o0.toNat : Nat) x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s :=
  Decode.mrs_btt_of_checked x s ready step (gb10_takenBtiEdge_of_matches [] s ready step.off encoding matched)
    (gb10_mrs_access_run x {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs} matched) checked

theorem msr_btt_of_checked {real : Type} [SailReal real] (x : Msr.Fields) (s : State)
    (ready : UserReady Msr.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (checked : NoSee (AArch64_SysRegWrite (2 + x.o0.toNat : Nat) x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Msr.encode x)) s :=
  Decode.msr_btt_of_checked x s ready step (gb10_takenBtiEdge_of_matches [] s ready step.off encoding matched)
    (gb10_msr_access_run x {s with regs := Register.SEE.set Msr.form.seeIndex s.regs} matched) checked

theorem sys_btt_of_checked {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (ready : UserReady Sys.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (checked : A64EL0OK (AArch64_SysInstr 1 x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat s) ∧ NoSee (AArch64_SysInstr 1 x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s :=
  Decode.sys_btt_of_checked x s ready step (gb10_takenBtiEdge_of_matches [] s ready step.off encoding matched)
    (gb10_sys_access_run x {s with regs := Register.SEE.set Sys.form.seeIndex s.regs} matched) checked

end IsaWitness.Chip.GB10
end
