/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.Discharge
public import IsaWitness.Chip.GB10.SveFetchFacts
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEncoding
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
import all IsaWitness.Std.Arch.Memory.Internal.StorePair
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 2200000
public section


private theorem prefix_match {s s4 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : SveFetchHyp s c acc) {drawn : __InstrEnc × BitVec 32}
    (hRF : ReachFetch s s4 drawn) (matched : MatchesChipFull gb10 s.regs) :
    MatchesChipFull gb10 s4.regs := by
  obtain ⟨req, s0, s1, s2, s3, hdraws, hpend, hreset, hpref, haddr⟩ := hRF
  have hs0 : s0 = s := cycleDraws_state hdraws
  subst hs0
  have hStep0 : StepReady s0 := userReadyCycle_to_stepReady H.ready H.hnoReset
  have hSame1 := takePending_false_same hStep0.user.aarch64 hpend
  have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
  have hs2 : s2 = s1 := by
    rw [resetCheck_notReset s1 hStep1.btt] at hreset
    exact (EStateM.Result.ok.inj hreset).2.symm
  subst hs2
  have hsPrefEq : s3 = { s2 with regs := CyclePrefix.pipeRegister.set () s2.regs } :=
    CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hpref
  have hStepPref : StepReady s3 := by rw [hsPrefEq]; exact CyclePrefix.stepReady_Pipe s2 hStep1
  have hAddrRun := userFetchAddr_run s3 hStepPref.user.aarch64
  have hs4 : s4 = { s3 with regs := { s3.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } :=
    (EStateM.Result.ok.inj (haddr.symm.trans hAddrRun)).2
  have m : MatchesChipFull gb10 s2.regs := hSame1.1.symm ▸ matched
  rw [hs4, hsPrefEq]
  exact m

theorem sve_fetch_match {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32}
    {w : BitVec 32} (reach : ReachExec s sF sX drawn w)
    (matched : MatchesChipFull gb10 s.regs) : MatchesChipFull gb10 sX.regs := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := reach
  obtain ⟨_, _, hRegsF, hStepF, _⟩ :=
    sve_fetchInstr_ok_facts s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  obtain ⟨i, ⟨mi,rv,ft⟩,sv,sm⟩ := prefix_match H hRF matched
  have stable {α : Type} {p : Regs → α} (hp : SetupStable p) : p sX.regs = p s4.regs := by
    have e := userMid_stable hp sF .__A64 w hStepF hMid
    rw [hRegsF] at e
    exact e.trans (hp.fetch ..)
  refine ⟨i,⟨?_,?_,?_⟩,?_,?_⟩
  · intro b hb
    have e : Register.MIDR_EL1.get sX.regs = Register.MIDR_EL1.get s4.regs :=
      stable (setupStable_b64 .MIDR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide))
    rw [e]; exact mi b hb
  · intro b hb
    have e : Register.REVIDR_EL1.get sX.regs = Register.REVIDR_EL1.get s4.regs :=
      stable (setupStable_b64 .REVIDR_EL1 (by decide) (by decide) (by decide) (by decide) (by decide))
    rw [e]; exact rv b hb
  · intro f v hv
    unfold featureAt
    rw [stable setupStable_featureImpl]
    exact ft f v hv
  · intro n hn
    exact (stable (setupStable_bInt .__max_implemented_sveveclen)).trans (sv n hn)
  · intro n hn
    exact (stable (setupStable_bInt .__max_implemented_smeveclen)).trans (sm n hn)

end
end IsaWitness.Chip.GB10
