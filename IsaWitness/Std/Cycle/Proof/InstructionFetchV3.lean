module
public import IsaWitness.Std.Cycle.Proof.CycleNoSveJoin
public import IsaWitness.Std.Cycle.Proof.S3CycleEvents
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FetchND.MappedV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FetchND.Top
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.QuantityV3
public import IsaWitness.Std.Cycle.Proof.SyncEndNoDataV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.NoSveAppend
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section


open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Leak.FetchND

theorem instructionFetch_noDataV3 {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (h : S3HypBase inv s c acc)
    (hreg : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    {s4 sF : State} {drawn : __InstrEnc × BitVec 32} (hreach : ReachFetch s s4 drawn)
    {word : BitVec 32}
    (hF : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, word) sF) :
    EventsPrefix s4 sF ∧ NoSveData s4 sF ∧ dataVATraceV3 (eventDelta s4 sF) = [] ∧ StepReady sF := by
  obtain ⟨_, _, _, step, good, hg, pa, a, g, p, ok, _⟩ :=
    fetchInstr_ok_facts inv s c acc h h.hnoReset h.noResidual h.hnoIllegal h.syncCfg h.nonSecure
      s4 drawn hreach _ sF hF
  have hal := fetchOk_aligned inv s c acc h s4 drawn hreach word sF hF
  suffices key : ∃ δ, (resultState ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4)).events.toList =
      s4.events.toList ++ δ ∧ dataVATraceV3 δ = [] by
    obtain ⟨δ, e, d⟩ := key
    rw [hF] at e
    change sF.events.toList = _ at e
    have tr : dataVATraceV3 (eventDelta s4 sF) = [] := by rw [eventDelta_of_append e]; exact d
    exact ⟨EventsPrefix.of_append e, noSveData_of_traceNilV3 tr, tr, step⟩
  obtain ⟨hU4, -, hPC, -, -, hMem, hCfg, hFW, hScopeT, -, -⟩ :=
    s4_chain inv s c acc h h.hnoReset s4 drawn hreach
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
      have hlen := Translate.singleAlt c (memOf s) (accessOf a' true) s.regs._PC h.noResidual
      obtain ⟨alt, halt⟩ : ∃ alt, (translate c (memOf s) (accessOf a' true) s.regs._PC).alts = [alt] := by
        cases hx : (translate c (memOf s) (accessOf a' true) s.regs._PC).alts with
        | nil => rw [hx] at hlen; cases hlen
        | cons x l =>
          cases l with
          | nil => exact ⟨x, rfl⟩
          | cons y l => rw [hx] at hlen; simp at hlen
      have hmem' : alt ∈ (translate c (memOf s) (accessOf a' true) s.regs._PC).alts := by rw [halt]; simp
      obtain ⟨pa, a, g, p, hok, hmmio, -, hbacked⟩ := allOk alt hmem'
      have hokRes : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, alt.update) := by
        rw [← hfa]; unfold okResult; rw [halt]
        rcases alt with ⟨o, u⟩
        simp only at hok
        subst hok
        rfl
      obtain ⟨w, hw⟩ : ∃ w, fetchWord? s s.regs._PC = some w :=
        ⟨_, fetchWord_readWordLE s _ c pa alt.update hIn.cfg hal hokRes hmmio hbacked⟩
      have hw4 : fetchWord? s4 s4.regs._PC = some w := by rw [hFW, hPC]; exact hw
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

theorem cycle_noSve_of_fetch {inv : InventoryWitnesses} {s r f x d t : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc)
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} (reach : ReachFetch s r drawn)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (fetch : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) r = .ok (.__A64, w) f)
    (mid : userMid .__A64 w f = .ok () x)
    (exec : EventsPrefix x d) (nx : NoSveData x d)
    (finish : (SyncEnd d t ∧ CycleEpilogueReady d) ∨
      (StepReady d ∧ ∃ m, (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) d = .ok () m ∧ userEnd m = .ok () t)) :
    EventsPrefix s t ∧ NoSveData s t ∧ runBytesV3 s t = runBytes s t := by
  obtain ⟨p, nf, _, step⟩ := instructionFetch_noDataV3 H host reach fetch
  exact cycle_noSve_of_path H reach p nf step mid exec nx finish

end
end IsaWitness.Std.Cycle.Proof
