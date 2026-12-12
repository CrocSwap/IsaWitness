/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress

public import IsaWitness.Chip.GB10.SveFetchHyp
import all IsaWitness.Std.Cycle.Proof.S3Prefix
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure.WKeep (W)

open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- A real non-interrupting draw reaches the fetch. The reset check follows
from the entry branch type carried by SveFetchHyp. -/
public theorem sve_reach_fetch {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) {req : InterruptReq} {s0 s1 : State}
    (hdraws : cycleDraws s = .ok req s0) (hpend : TakePendingInterrupts req s0 = .ok false s1) :
    ∃ s4 drawn, ReachFetch s s4 drawn := by
  have hs0 : s0 = s := cycleDraws_state hdraws
  subst hs0
  have hStep0 : StepReady s0 := userReadyCycle_to_stepReady H.ready H.hnoReset
  have hSame1 := takePending_false_same hStep0.user.aarch64 hpend
  have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
  obtain ⟨drawn, s3, hPref⟩ := userPrefix_ok s1 hStep1.off hStep1.cycle.edesrZero
  have hs3 : s3 = W CyclePrefix.pipeRegister () s1 :=
    CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hPref
  have hAddr := userFetchAddr_run s3 (by rw [hs3]; exact hStep1.user.aarch64)
  have hpcW : (W CyclePrefix.pipeRegister () s1).regs._PC = s1.regs._PC := rfl
  have hpc : s3.regs._PC = s0.regs._PC := by rw [hs3, hpcW, hSame1.1]
  exact ⟨_, drawn, req, s0, s1, s1, s3, hdraws, hpend, resetCheck_notReset s1 hStep1.btt,
    hPref, hpc ▸ hAddr⟩

end IsaWitness.Chip.GB10
