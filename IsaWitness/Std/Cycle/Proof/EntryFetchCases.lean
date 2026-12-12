/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Cycle.Proof.S3Prefix
public import IsaWitness.Std.Cycle.Proof.S3FetchExc
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchScope
import all IsaWitness.Std.Cycle.Proof.S3FetchExc
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames

public import IsaWitness.Std.Cycle.Proof.S3Fetch
public import IsaWitness.Std.Cycle.Proof.S3EntryProjEndV
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.WKeep (W)

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Preserve the register projection in the actual fault and alignment branches. -/
public theorem fetch_projection_cases {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (h : S3HypBase inv s c acc)
    {s4 : State} {drawn : __InstrEnc × BitVec 32} (hreach : ReachFetch s s4 drawn) :
    (∃ w sF, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF) ∨
    (∃ tE t, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ SyncEnd tE t ∧ projRegs t = projRegs s) := by
  have hbtt := h.hnoReset
  have hres := h.noResidual
  have hIL := h.hnoIllegal
  have hsync := h.syncCfg
  have hsec := h.nonSecure
  have pre := Release.projRegs_of_reachFetch (s4 := s4)
    (userReadyCycle_to_stepReady h.ready hbtt) hreach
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
      obtain ⟨sF0, -, -, -, hrun0, -⟩ := s4_fetchInstr_mapped s scope0 _ hw
      have hw4 : fetchWord? s4 s4.regs._PC = some (altWord s c alt pa) := by rw [hFW, hPC]; exact hw
      obtain ⟨sF, -, -, -, hrun4, -, -, hregs4, -, -⟩ := s4_fetchInstr_mapped s4 scope4 _ hw4
      rw [hPC] at hrun4
      exact .inl ⟨_, _, hrun4⟩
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
      obtain ⟨tE, hF, _, _, t, hEnd, _, eq⟩ := fetchFault_projRegsEnd s4 hU4 scope4 c hcfg4 hall4 hnoUpd4 hsync4 hsec4 hIT4
      rw [hPC] at hF
      exact .inr ⟨tE, t, hF, hEnd, eq.trans pre⟩
  · obtain ⟨tE, hF, _, _, t, hEnd, _, eq⟩ := fetchAlign_projRegsEnd s4 hU4 (by rw [hPC]; exact hal) hsync4 hsec4 hIT4
    rw [hPC] at hF
    exact .inr ⟨tE, t, hF, hEnd, eq.trans pre⟩

end
end IsaWitness.Std.Cycle.Proof

