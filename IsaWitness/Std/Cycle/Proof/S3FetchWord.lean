/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Fetch
public import IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchScope
import all IsaWitness.Std.Cycle.Proof.S3FetchExc
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames

/-!
# S3 (a3): the fetched word is the EL0 fetch view at the PC

`fetch_cases` shows that a successful fetch from the real pre-fetch state returns the word of the single mapped
alternative. `fetchWord_of_fetchOk` adds what a consumer comparing the real cycle with a flat model needs: that word
is `fetchWord? s s.regs._PC`, the EL0 fetch view of the cycle-start state (four `el0FetchByte?` bytes). With
`el0FetchByte_eq_read` (`Arch.Fetch.FetchReadAgree`) each byte is the data-view byte where that is defined.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **The fetched word is the fetch view**: if the fetch from the real pre-fetch state `s4` succeeds with an A64 word
`w`, then `w` is the EL0 fetch view of the cycle-start state at its PC. -/
theorem fetchWord_of_fetchOk (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (h : S3HypBase inv s c acc)
    (s4 : State) (drawn : __InstrEnc × BitVec 32) (hreach : ReachFetch s s4 drawn)
    (w : BitVec 32) (sF : State)
    (hF : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF) :
    fetchWord? s s.regs._PC = some w := by
  have hsync := h.syncCfg
  have hsec := h.nonSecure
  have hbtt := h.hnoReset
  have hres := h.noResidual
  have hIL := h.hnoIllegal
  obtain ⟨hU4, hStep4, hPC, -, hFI, hMem, hCfg, hFW, hScopeT, hSCR4, hIT4⟩ :=
    s4_chain inv s c acc h hbtt s4 drawn hreach
  have hsec4 : UserView.NonSecureCycle s4.regs := by
    have hfeat : ∀ f, featureAt s4.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFI]
    unfold UserView.NonSecureCycle at hsec ⊢
    exact ⟨by rw [hfeat]; exact hsec.1, by simpa only [Regime.haveEL, hfeat] using hsec.2.1,
      by rw [hSCR4]; exact hsec.2.2⟩
  have hsync4 : CycleSynchronousEntryConfig s4.regs := by
    have hfeat : ∀ f, featureAt s4.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFI]
    have hl := hsync.1
    exact ⟨⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
      ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1, by rw [hfeat]; exact hl.2.2.1.2.2⟩,
      by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
      hU4.implementationParameters⟩,
      by rw [hfeat]; exact hsync.2.1,
      by rw [hfeat]; exact hsync.2.2⟩
  by_cases hal : s.regs._PC.toNat % 4 = 0
  · have hIn : Translate.InScope s s.regs._PC acc c := by cases h.tr <;> assumption
    have scope0 : FetchScope s :=
      ⟨⟨h.ready.el0, h.ready.aarch64, hIL, hal, h.noStep⟩, h.ready.cfg.debugOff.mdscr.1, ⟨acc, c, h.hacc, hIn⟩⟩
    have scope4 := hScopeT scope0
    obtain ⟨a', st, -, ha', -, hfa, -, -⟩ := ifetchAcc_run h.hacc
    subst ha'
    have hmemOf : memOf s4 = memOf s := by unfold memOf; rw [hMem]
    cases h.tr with
    | mapped inScope mp allOk =>
      have hlen := Translate.singleAlt c (memOf s) (accessOf a' true) s.regs._PC hres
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
      have hw : fetchWord? s s.regs._PC = some (altWord s c alt pa) :=
        fetchWord_readWordLE s _ c pa alt.update hIn.cfg hal hokRes hmmio hbacked
      have hw4 : fetchWord? s4 s4.regs._PC = some (altWord s c alt pa) := by rw [hFW, hPC]; exact hw
      obtain ⟨sF', -, -, -, hrun4, -, -, -, -, -⟩ := s4_fetchInstr_mapped s4 scope4 _ hw4
      rw [hPC] at hrun4
      have hweq := (EStateM.Result.ok.inj (hF.symm.trans hrun4)).1
      simp only [Prod.mk.injEq] at hweq
      rw [hweq.2]
      exact hw
    | fault k lvl inScope mp allFault =>
      have hcfg4 : cfgAt s4 s4.regs._PC = some c := by rw [hCfg, hPC]; exact inScope.cfg
      have hall4 : ∀ alt ∈ (translate c (memOf s4) fetchAccess s4.regs._PC).alts,
          ∃ kind level, alt.outcome = .fault kind level := by
        rw [hmemOf, hPC, ← hfa]; exact fun alt hm => ⟨k, lvl, allFault alt hm⟩
      have hnoUpd4 : ∀ alt ∈ (translate c (memOf s4) fetchAccess s4.regs._PC).alts,
          ∀ k l, alt.outcome = .fault k l → alt.update = none := by
        rw [hmemOf, hPC, ← hfa]
        intro alt hm k' l' ho
        exact Translate.faultNoUpdate c _ _ _ alt k' l' hm ho (Or.inl hres)
      obtain ⟨tE, hE, -⟩ := fetchFault_entry s4 hU4 scope4 c hcfg4 hall4 hnoUpd4 hsync4 hsec4 hIT4
      rw [hPC] at hE
      rw [hF] at hE
      cases hE
  · obtain ⟨tE, hE, -⟩ := fetchAlign_entry s4 hU4 (by rw [hPC]; exact hal) hsync4 hsec4 hIT4
    rw [hPC] at hE
    rw [hF] at hE
    cases hE

/-- `fetchWord_of_fetchOk` along a `ReachExec` path (the form `CycleOutcome` and `SyncEntry` carry). -/
theorem fetchWord_of_reachExec (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (h : S3HypBase inv s c acc)
    {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} (hR : ReachExec s sF sX drawn w) :
    fetchWord? s s.regs._PC = some w := by
  obtain ⟨s4, hreach, hF, -⟩ := hR
  exact fetchWord_of_fetchOk inv s c acc h s4 drawn hreach w sF hF

/-- **Satisfiability witness**: at the ADD pilot state (`s3_reachExec_sat`) the hypotheses hold and the fetched word
is the fetch view. -/
theorem fetchWord_of_reachExec_sat :
    ∃ inv s c acc sF sX drawn w, S3HypBase inv s c acc ∧ ReachExec s sF sX drawn w ∧
      fetchWord? s s.regs._PC = some w := by
  obtain ⟨inv, s, c, acc, sF, sX, drawn, w, -, hB, hR, -⟩ := s3_reachExec_sat
  exact ⟨inv, s, c, acc, sF, sX, drawn, w, hB, hR, fetchWord_of_reachExec inv s c acc hB hR⟩

end

end IsaWitness.Std.Cycle.Proof
