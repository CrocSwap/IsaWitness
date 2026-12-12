/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.FetchNoDataV3
public import IsaWitness.Std.Cycle.Proof.S3CycleEvents
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FetchND.MappedV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FetchND.Top
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.SveFetchFacts
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.WKeep (W)
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
open IsaWitness.Std.Regime IsaWitness.Std.Leak IsaWitness.Std.Translate.Proof IsaWitness.Std.Leak.FetchND
set_option autoImplicit false
set_option maxRecDepth 18000

private theorem start_events {s s4 : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} (h : SveFetchHyp s c acc) (hreach : ReachFetch s s4 drawn) :
    s4.events = s.events := by
  obtain ⟨req, s0, s1, s2, s3, hdraws, hpend, hreset, hpref, haddr⟩ := hreach
  have hs0 : s0 = s := cycleDraws_state hdraws
  subst hs0
  have hStep0 : StepReady s0 := userReadyCycle_to_stepReady h.ready h.hnoReset
  have hSame1 := takePending_false_same hStep0.user.aarch64 hpend
  have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
  have hs2 : s2 = s1 := by
    rw [resetCheck_notReset s1 hStep1.btt] at hreset
    exact (EStateM.Result.ok.inj hreset).2.symm
  subst hs2
  have hsPrefEq : s3 = W CyclePrefix.pipeRegister () s2 :=
    CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hpref
  have hStepPref : StepReady s3 := by rw [hsPrefEq]; exact CyclePrefix.stepReady_Pipe s2 hStep1
  have hAddrRun := userFetchAddr_run s3 hStepPref.user.aarch64
  have hs4 : s4 = { s3 with regs := { s3.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } :=
    (EStateM.Result.ok.inj (haddr.symm.trans hAddrRun)).2
  rw [hs4]
  change s3.events = s0.events
  rw [hsPrefEq]
  exact hSame1.2.2.2

private theorem fetch_events {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (h : SveFetchHyp s c acc)
    (hreg : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    {s4 sF : State} {drawn : __InstrEnc × BitVec 32} (hreach : ReachFetch s s4 drawn)
    {word : BitVec 32} (hal : s.regs._PC.toNat % 4 = 0) (hw : fetchWord? s s.regs._PC = some word)
    (hF : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, word) sF) :
    EventsPrefix s4 sF ∧ dataVATraceV3 (eventDelta s4 sF) = [] ∧ StepReady sF := by
  obtain ⟨_, _, _, step, good, hg, pa, a, g, p, ok, _⟩ :=
    sve_fetchInstr_ok_facts s c acc h h.hnoReset h.noResidual h.hnoIllegal h.syncCfg h.nonSecure
      s4 drawn hreach _ sF hF
  suffices key : ∃ δ, (resultState ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4)).events.toList =
      s4.events.toList ++ δ ∧ dataVATraceV3 δ = [] by
    obtain ⟨δ, e, d⟩ := key
    rw [hF] at e
    change sF.events.toList = _ at e
    have tr : dataVATraceV3 (eventDelta s4 sF) = [] := by rw [eventDelta_of_append e]; exact d
    exact ⟨EventsPrefix.of_append e, tr, step⟩
  obtain ⟨hU4, -, hPC, -, -, hMem, hCfg, hFW, hScopeT, -, -⟩ :=
    sve_s4_chain s c acc h h.hnoReset s4 drawn hreach
  rw [← hPC]
  have hmde4 := hU4.cfg.debugOff.mdscr.2
  have hhde4 := hde_of_off hU4.cfg.debugOff
  · have hIn : Translate.InScope s s.regs._PC acc c := by cases h.tr <;> assumption
    have scope0 : FetchScope s :=
      ⟨⟨h.ready.el0, h.ready.aarch64, h.hnoIllegal, hal, h.noStep⟩, h.ready.cfg.debugOff.mdscr.1,
        ⟨acc, c, h.hacc, hIn⟩⟩
    have scope4 := hScopeT scope0
    obtain ⟨a', st, -, ha', -, hfa, -, -⟩ := ifetchAcc_run h.hacc
    subst ha'
    have hmemOf : memOf s4 = memOf s := by unfold memOf; rw [hMem]
    have hcfg4 : cfgAt s4 s4.regs._PC = some c := by rw [hCfg, hPC]; exact hIn.cfg
    have hreg4 : Translate.runVal (TranslationRegime EL0) s4 = some .Regime_EL20 := by
      obtain ⟨_, fs⟩ := cfgAt_facts hIn.cfg
      obtain ⟨_, f4⟩ := cfgAt_facts hcfg4
      rw [f4.regime]; rw [fs.regime] at hreg; exact hreg
    cases h.tr with
    | mapped inScope mp allOk =>
      have hw4 : fetchWord? s4 s4.regs._PC = some word := by rw [hFW,hPC]; exact hw
      have allOk4 : ∀ alt ∈ (translate c (memOf s4) fetchAccess s4.regs._PC).alts,
          ∃ pa a g p, alt.outcome = .ok pa a g p ∧ isMMIO pa = false := by
        rw [hmemOf, hPC, ← hfa]
        intro alt hm
        obtain ⟨pa, a, g, p, hok, hmmio, -, -⟩ := allOk alt hm
        exact ⟨pa, a, g, p, hok, by simpa using hmmio 0 (by decide)⟩
      exact FetchND.V3.fetch_mapped_noData s4 scope4 c hcfg4 allOk4 _ hw4 hreg4 hmde4 hhde4
    | fault k lvl inScope mp allFault =>
      rw [allFault good hg] at ok
      cases ok

public theorem sve_reach_events {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} (H : SveFetchHyp s c acc)
    (reach : ReachExec s sF sX drawn w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w) :
    EventsPrefix s sX ∧ dataVATraceV3 (eventDelta s sX) = [] := by
  obtain ⟨s4,rf,fetch,mid⟩ := reach
  obtain ⟨a,_,x⟩ := noDataV3_of_events_eq (start_events H rf)
  obtain ⟨b,y,step⟩ := fetch_events H host rf aligned view fetch
  obtain ⟨d,_,z⟩ := userMid_noDataV3 step mid
  refine ⟨(a.trans b).trans d,?_⟩
  rw [(a.trans b).eventDelta_append d,a.eventDelta_append b,dataVATraceV3_append,
    dataVATraceV3_append,x,y,z]
  rfl

end IsaWitness.Chip.GB10
