/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.SvcHost
public import IsaWitness.Std.Release.Premises.SvcExactRun
public import IsaWitness.Std.Cycle.Proof.SvcTrapHost
import all IsaWitness.Std.Cycle.Proof.S3EsbWiring
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3SvcProjFrame
import all IsaWitness.Std.Cycle.Proof.S3TakenFp

/-! # D386/A40 SvcHostCall: the host condition reaches the SVC calls

`SvcHost` at the cycle start reaches the decode state `sX` (`SvcHost.reachExec`, pipeline). From there it holds at
every SVC call state `u` with `ExecInvW svcFp sX u`: the SVC footprint (`SEE` and the three calls' writes) does not
overlap `HCR_EL2` (`SvcHost.execInvW_svcFp`). So at every such call state, the SVC trap check returns normally
(`svcHost_call`, `svcHost_call_start`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.Release
set_option autoImplicit false

private theorem svcFp_disj_HCR : ∀ l ∈ svcFp, UserView.LocAlg.overlap (.bBitVec_64 .HCR_EL2) l = false := by
  decide +kernel

public section

/-- `SvcHost` is kept at every state of the SVC program run at its exact footprint. -/
theorem SvcHost.execInvW_svcFp {sX u : State} (host : SvcHost sX) (inv : ExecInvW svcFp sX u) : SvcHost u := by
  have eq := congrArg (fun r : Regs => r.bank_BitVec_64 .HCR_EL2)
    (agreeAt_of_execInvW inv svcFp_disj_HCR)
  simp [Loc.copy] at eq
  exact host.of_hcr eq

/-- **At an SVC call state the trap check returns normally.** -/
theorem svcHost_call {sX u : State} (host : SvcHost sX) (inv : ExecInvW svcFp sX u) (imm : BitVec 16) :
    SvcHost u ∧ ∃ t, AArch64_CheckForSVCTrap imm u = .ok () t ∧ Exception.Drive.Same u t ∧ CycleExecReady t := by
  have hu := host.execInvW_svcFp inv
  have hEW := (execInv_iff.1 (execInvW_iff.1 inv).1).1
  exact ⟨hu, checkSupervisorTrap_host_ok imm u hEW.1 hu⟩

/-- **From the cycle start.** `SvcHost` at the pre-decode state `s` gives normal return of the SVC trap check at every
SVC call state of the decoded instruction. -/
theorem svcHost_call_start {inv : InventoryWitnesses} {s sF sX u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (host : SvcHost s) (H : S3HypBase inv s c acc) (reach : ReachExec s sF sX drawn w)
    (hI : ExecInvW svcFp sX u) (imm : BitVec 16) :
    SvcHost sX ∧ SvcHost u ∧ ∃ t, AArch64_CheckForSVCTrap imm u = .ok () t ∧ Exception.Drive.Same u t ∧ CycleExecReady t := by
  have hX := host.reachExec H reach
  exact ⟨hX, svcHost_call hX hI imm⟩

end
end IsaWitness.Std.Release
