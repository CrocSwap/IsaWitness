/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CycleExplicitV3Compat
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.EventsPrefix
import IsaWitness.ModelIface.Step.Export.UserCycleEvents
public import IsaWitness.ModelIface.Step.Export.SveV1.M
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload

public section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CycleExplicitV3Compat
  (dataVATraceV3_append)
open IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.EventsPrefix
  (eventDelta_of_append of_append trans eventDelta_append)
open IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue
  (cycleEpilogueReady_iff)
open Cycle UserView Translate Leak Leak.FetchND.V3
open IsaWitness.ModelIface.Arch.S3Fetch
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [fa : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [ec : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [fw : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [tf : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

variable {s f x z u t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}

/-- Data observation starts at decoder entry. No legacy classification is required. -/
theorem reachEvents (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w) :
    EventsPrefix s x ∧ dataVATraceV3 (eventDelta s x) = [] := by
  obtain ⟨m, rf, fetch, mid⟩ := reach
  have init : InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  have sc : FetchScopeF s := ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, aligned,
    H.ready.cfg.debugOff.mdscr.1, acc, c, H.hacc, init⟩
  have same := prefixFrame H.exec.1 rf
  have sc' := fa.fetchScopeF_of_same same
    (fa.fetchScopeF_ss _ true (fa.fetchScopeF_it _ false (fa.fetchScopeF_pipe s sc)))
  have pc : m.regs._PC = s.regs._PC := by rw [same.1]; rfl
  obtain ⟨entry, mem, _, regs⟩ := ec.reachFetch_step H.exec rf
  have scope : FetchScope m :=
    ⟨⟨sc'.1, sc'.2.1, sc'.2.2.1, sc'.2.2.2.1, by rw [regs]; exact H.noStep⟩,
      sc'.2.2.2.2.1, sc'.2.2.2.2.2⟩
  let v := _update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1
  have cfg : cfgAt m m.regs._PC = some c := by
    rw [pc, fa.cfgAt_pref s m v _ same.1]
    exact init.cfg
  have word : fetchWord? m m.regs._PC = some w := by
    rw [pc, fa.fetchWord_pref s m v _ same.1 mem]
    exact view
  have regime : runVal (TranslationRegime EL0) m = some .Regime_EL20 := by
    obtain ⟨_, a⟩ := tf.cfgAt_facts init.cfg
    obtain ⟨_, b⟩ := tf.cfgAt_facts cfg
    rw [b.regime, ← a.regime]
    exact host
  obtain ⟨pa, upd, _, _, _, _, ok, ram, _⟩ :=
    fw.fetchWord_physBytes m m.regs._PC c cfg scope.ready.aligned w word
  obtain ⟨a, g, p, unique⟩ := fw.okResult_singleton _ _ _ ok
  obtain ⟨δ, log, quiet⟩ := fetch_mapped_noData m scope c cfg (by
    intro alt h
    rw [unique] at h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨pa, a, g, p, rfl, ram⟩) w word regime entry.1.off.mdscr.2 (hde_of_off entry.1.off)
  rw [pc, fetch] at log
  change f.events.toList = m.events.toList ++ δ at log
  have eq : m.events = s.events := same.2.2.2
  rw [eq] at log
  obtain ⟨⟨ys, endLog⟩, _, endQuiet⟩ :=
    IsaWitness.ModelIface.Step.Export.UserCycleEvents.midTrace mid
  have post : EventsPrefix f x := of_append endLog
  have pre := of_append log
  refine ⟨trans pre post, ?_⟩
  rw [eventDelta_append pre post, dataVATraceV3_append, eventDelta_of_append log,
    quiet, endQuiet, List.append_nil]

theorem reachQuiet (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w) :
    Quiet dataVATraceV3 s x := by
  obtain ⟨⟨δ, eq⟩, quiet⟩ := reachEvents H reach host aligned view
  exact ⟨δ, eq, by rw [← eventDelta_of_append eq]; exact quiet⟩

theorem reachedTakenEvents (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (body : EventsPrefix x z) (ready : StepInt.CycleEpilogueReady z)
    (done : userEnd z = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = dataVATraceV3 (eventDelta x z) :=
  lateEvents (reachQuiet H reach host aligned view) body
    ((cycleEpilogueReady_iff z).1 ready).1 done

theorem reachedRetireEvents (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (body : EventsPrefix x z) (step : StepReady z)
    (pmu : PMUEvent PMU_EVENT_INST_RETIRED z = .ok () u) (done : userEnd u = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = dataVATraceV3 (eventDelta x z) :=
  retireEvents (reachQuiet H reach host aligned view) body step pmu done

end IsaWitness.Std.SveV1
