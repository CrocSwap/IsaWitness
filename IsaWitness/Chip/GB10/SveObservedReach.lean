/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Defs.SvcDecode
import IsaWitness.Std.Cycle.Proof.S3CycleEvents
public import IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress

public import IsaWitness.Chip.GB10.SveFetchHyp
import all IsaWitness.Std.Cycle.Proof.S3Prefix
public import IsaWitness.Chip.GB10.SveFetchFacts
import all IsaWitness.Std.UserView.Cycle.Internal.SvcCycle
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S3Parts
open IsaWitness.Std.Exception.SvcDecode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure.WKeep (W)

open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- A successful source-cycle word observation supplies the interrupt
decision and real A64 fetch, including the execution entry state. -/
public theorem sve_observed_reach {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} (H : SveFetchHyp s c acc) (observed : cycleA64Word s = some w) :
    ∃ drawn sF sX, ReachExec s sF sX drawn w := by
  obtain ⟨req,s0,s1,sF,pending,hpend,fetch⟩ := cycleA64Word_iff.mp observed
  have hdraws := cycleDraws_of_reachesPending pending
  obtain ⟨drawn,s3,hPref,body⟩ := svcFetchRun_some fetch
  have hs0 : s0 = s := cycleDraws_state hdraws
  subst hs0
  have hStep0 : StepReady s0 := userReadyCycle_to_stepReady H.ready H.hnoReset
  have hSame1 := takePending_false_same hStep0.user.aarch64 hpend
  have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
  have hs3 : s3 = W CyclePrefix.pipeRegister () s1 :=
    CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hPref
  have hAddr := userFetchAddr_run s3 (by rw [hs3]; exact hStep1.user.aarch64)
  have hpcW : (W CyclePrefix.pipeRegister () s1).regs._PC = s1.regs._PC := rfl
  have hpc : s3.regs._PC = s0.regs._PC := by rw [hs3, hpcW, hSame1.1]
  rw [hpc] at hAddr
  have at_fetch {s4 : State} (addr : userFetchAddr s3 = .ok s0.regs._PC s4) :
      ∃ sX, ReachExec s0 sF sX drawn w := by
    have rf : ReachFetch s0 s4 drawn :=
      ⟨_,s0,s1,s1,s3,hdraws,hpend,resetCheck_notReset s1 hStep1.btt,hPref,addr⟩
    have hF : (__FetchInstr s0.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 =
        .ok (.__A64,w) sF := by simpa only [bind,EStateM.bind,addr] using body
    obtain ⟨_,_,_,step,_⟩ := sve_fetchInstr_ok_facts _ _ _ H H.hnoReset H.noResidual H.hnoIllegal
      H.syncCfg H.nonSecure s4 drawn rf _ sF hF
    obtain ⟨sX,mid⟩ := userMid_ok sF .__A64 w step
    exact ⟨sX,s4,rf,hF,mid⟩
  exact ⟨drawn,sF,at_fetch hAddr⟩

end IsaWitness.Chip.GB10
