/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FetchND.Fetch
public import IsaWitness.Std.Cycle.Proof.S3Fetch
public import IsaWitness.Std.Arch.Debug.Internal.Config
public import IsaWitness.Std.Arch.Exception.Internal.Run
public import IsaWitness.Std.Arch.Exception.Internal.Walk

/-!
# A49(b): the cycle's instruction fetch appends no explicit-data event (decision 277)

`fetchNoDataEvents_core` is the body of `S3CycleEvents.FetchNoDataEvents` (lane A, surge-stageb): from the cycle
start `s` under `S3HypBase` and the EL2&0 translation regime, the fetch run at the pre-fetch state `s4` extends the
event log by events with an empty explicit-data trace. It splits as `S3Fetch.fetch_cases`: misaligned PC, faulting
translation, mapped fetch (`FetchND/Fetch`). MDSCR_EL1.MDE and EDSCR.HDE come from `Debug.Off`.
No new premise: the walk reads avoid the GIC page by `InScope.descMem`, the payload by the mapped arm's `allOk`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Leak.FetchND
set_option autoImplicit false
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

public section

/-- `Debug.Off` gives `EDSCR.HDE = 0` on the register itself (through the `EDSCR_read` readback). -/
theorem hde_of_off {s : State} (off : Debug.Off s) : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1 := by
  obtain ⟨w, answers, hde, _, _⟩ := off.noHalt.edscr
  obtain ⟨t, actual, _⟩ := answers s (Exception.same_refl' s)
  rw [Exception.edscr_read_run] at actual
  have observed := (EStateM.Result.ok.inj actual).1
  have field := Debug.edscrHaltFields (Register._EDSCR.get s.regs)
    (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)
  rw [← observed] at hde
  exact field.1.symm.trans hde

/-- **A49(b)**: the body of `FetchNoDataEvents`. -/
theorem fetchNoDataEvents_core (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (h : S3HypBase inv s c acc)
    (hreg : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (s4 : State) (drawn : __InstrEnc × BitVec 32) (hreach : ReachFetch s s4 drawn) :
    Leak.EventsPrefix s4 (resultState ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4)) ∧
    Leak.dataVATraceV2
      (Leak.eventDelta s4 (resultState ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4))) = [] := by
  suffices key : ∃ δ, (resultState ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4)).events.toList =
      s4.events.toList ++ δ ∧ dataVATraceV2 δ = [] by
    obtain ⟨δ, e, d⟩ := key
    exact ⟨EventsPrefix.of_append e, by rw [eventDelta_of_append e]; exact d⟩
  obtain ⟨hU4, -, hPC, -, -, hMem, hCfg, hFW, hScopeT, -, -⟩ :=
    s4_chain inv s c acc h h.hnoReset s4 drawn hreach
  rw [← hPC]
  have hmde4 := hU4.cfg.debugOff.mdscr.2
  have hhde4 := hde_of_off hU4.cfg.debugOff
  by_cases hal : s.regs._PC.toNat % 4 = 0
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
      exact fetch_mapped_noData s4 scope4 c hcfg4 allOk4 _ hw4 hreg4 hmde4 hhde4
    | fault k lvl inScope mp allFault =>
      have hall4 : ∀ alt ∈ (translate c (memOf s4) fetchAccess s4.regs._PC).alts,
          ∃ kind level, alt.outcome = .fault kind level := by
        rw [hmemOf, hPC, ← hfa]; exact fun alt hm => ⟨k, lvl, allFault alt hm⟩
      exact fetch_fault_noData s4 scope4 c hcfg4 hall4 hreg4 hmde4 hhde4
  · exact fetch_misaligned_noData s4 hU4.el0 hU4.noAArch32Above hU4.aa64el0 hU4.aarch64
      hU4.securityEncoding hU4.cfg.debugOff.mdscr.1 (by rw [hPC]; exact hal)

end

end IsaWitness.Std.Leak.FetchND
