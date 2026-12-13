/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Exc
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped
public import IsaWitness.Cycle.Interface.S4

@[expose] public noncomputable section
/-! # IsaWitness.ModelIface.Arch.Fetch.Internal.S4Bridge

NEW (SPRINT-90, D799/D819, cycle-design): the signed S4 (amendment D808) from the ported v10 fetch
theorems, case by case. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.ModelIface.Arch.Fetch.Internal
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal IsaWitness.ModelIface.ModelFacts
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts]
open AbortHandoff.Facts.Part0
open AbortHandoff.Facts.Part1
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts
open EntryLiveness.Facts
open EntryReportRuns.Facts
open AbortTarget.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts
open EntryIesbObserved.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts

/-- The low two PC bits are zero exactly when the PC is word-aligned. -/
theorem pc_low2_eq_zero_iff (pc : BitVec 64) : pc.extractLsb' 0 2 = 0#2 ↔ pc.toNat % 4 = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [BitVec.extractLsb'_toNat] using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.extractLsb'_toNat] using h

/-- **S4, misaligned PC case**: the fetch raises the alignment exception (v10
`s4_fetchInstr_pcAlignment` via the ported `fetchAlign_entry`); the fault conjunct is vacuous. -/
theorem s4_fetchInstr_misaligned (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (hready : UserReadyCycle s) (syncCfg : UserView.CycleSynchronousEntryConfig s.regs)
    (hmis : s.regs._PC.toNat % 4 ≠ 0) :
    FetchOutcome s s.regs._PC c acc ∧
    ((∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
        alt.outcome = .fault k lvl) →
      s.regs._PC.extractLsb' 0 2 = 0#2 →
      ∃ t, __FetchInstr s.regs._PC s = .error (.User (.Error_ExceptionTaken ())) t ∧
        ExceptionOutcomeFrom fetchEntryFp .instrAbort s t) := by
  obtain ⟨tE, hrun, hout⟩ := fetchAlign_entry s hready hmis syncCfg
  exact ⟨.exc .alignment tE hrun hout (.inr (.inl rfl)),
    fun _ hal => absurd ((pc_low2_eq_zero_iff _).1 hal) hmis⟩

/-- The fetch scope of an aligned ready state with a translation in scope (no `PSTATE.SS` premise:
H2). -/
theorem fetchScopeNS_of (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (hready : UserReadyCycle s) (hacc : ifetchAcc s = some acc)
    (inScope : Translate.InScope s s.regs._PC acc c) (hil : s.regs.PSTATE.IL = 0#1)
    (hal : s.regs._PC.toNat % 4 = 0) : FetchScopeNS s :=
  ⟨hready.el0, hready.aarch64, hil, hal, hready.cfg.debugOff.mdscr.1, ⟨acc, c, hacc, inScope⟩⟩

/-- **S4, aligned faulting fetch**: every alternative faults, so the fetch takes the instruction
abort (v10 `s4_fetchInstr_fault` via the ported `fetchFault_entry`; `noUpd` from the landed P5 under
no residual choice). -/
theorem s4_fetch_fault_case (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (hready : UserReadyCycle s) (syncCfg : UserView.CycleSynchronousEntryConfig s.regs)
    (hacc : ifetchAcc s = some acc) (inScope : Translate.InScope s s.regs._PC acc c)
    (hil : s.regs.PSTATE.IL = 0#1) (hal : s.regs._PC.toNat % 4 = 0)
    (hnoRes : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
      s.regs._PC).residuals = [])
    (k : Translate.FaultKind) (lvl : Nat)
    (allFault : ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
        alt.outcome = .fault k lvl) :
    ∃ t, __FetchInstr s.regs._PC s = .error (.User (.Error_ExceptionTaken ())) t ∧
      ExceptionOutcomeFrom fetchEntryFp .instrAbort s t := by
  have scope := fetchScopeNS_of s c acc hready hacc inScope hil hal
  obtain ⟨a', st, -, ha', -, hfa, -, -⟩ := ifetchAcc_run hacc
  subst ha'
  rw [hfa] at allFault hnoRes
  exact fetchFault_entry s hready scope c inScope.cfg
    (fun alt h => ⟨k, lvl, allFault alt h⟩)
    (fun alt h k' l' ho => IsaWitness.Std.Translate.faultNoUpdate c (memOf s) fetchAccess s.regs._PC
      alt k' l' h ho (Or.inl hnoRes))
    syncCfg

/-- **S4, aligned mapped fetch**: the fetch returns the A64 word at the translated PA (P6 gives the
single alternative under no residual choice). -/
theorem s4_fetch_ok_case [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped.Facts]
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (hready : UserReadyCycle s) (hacc : ifetchAcc s = some acc)
    (inScope : Translate.InScope s s.regs._PC acc c)
    (allOk : ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          (∀ i < 4, Translate.isMMIO (pa + i) = false) ∧ pa + 4 < 2 ^ 56 ∧
          (∀ i < 4, ((Translate.applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome))
    (hnoRes : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
      s.regs._PC).residuals = [])
    (hil : s.regs.PSTATE.IL = 0#1) (hal : s.regs._PC.toNat % 4 = 0) :
    FetchOutcome s s.regs._PC c acc := by
  obtain ⟨w, t, hrun, halt⟩ := s4_fetch_mapped_case s c acc hready hacc inScope allOk hnoRes hil hal
  obtain ⟨htags, hchoice⟩ :=
    IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped.Facts.fetch_tagsChoice s w t
      (fetchScopeNS_of s c acc hready hacc inScope hil hal) hrun
  exact .ok w t hrun ((pc_low2_eq_zero_iff _).2 hal) halt htags hchoice

/-- **S4 (signed, amendment D808)** under the proposed amendment H5 `hnoRes` (the signed S3 Hyp
`noResidual`): every case. -/
theorem s4_fetchInstr_of_noRes [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped.Facts]
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (hready : UserReadyCycle s) (syncCfg : UserView.CycleSynchronousEntryConfig s.regs)
    (hacc : ifetchAcc s = some acc) (htr : FetchTranslationOutcome s s.regs._PC c acc)
    (hil : s.regs.PSTATE.IL = 0#1)
    (hnoRes : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
      s.regs._PC).residuals = []) :
    FetchOutcome s s.regs._PC c acc ∧
    ((∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
        alt.outcome = .fault k lvl) →
      s.regs._PC.extractLsb' 0 2 = 0#2 →
      ∃ t, __FetchInstr s.regs._PC s = .error (.User (.Error_ExceptionTaken ())) t ∧
        ExceptionOutcomeFrom fetchEntryFp .instrAbort s t) := by
  by_cases hal : s.regs._PC.toNat % 4 = 0
  · have inScope : Translate.InScope s s.regs._PC acc c := by
      cases htr with
      | mapped inScope _ _ => exact inScope
      | fault _ _ inScope _ _ => exact inScope
    refine ⟨?_, fun ⟨k, lvl, hf⟩ _ =>
      s4_fetch_fault_case s c acc hready syncCfg hacc inScope hil hal hnoRes k lvl hf⟩
    cases htr with
    | mapped _ _ allOk => exact s4_fetch_ok_case s c acc hready hacc inScope allOk hnoRes hil hal
    | fault k lvl _ _ allFault =>
      obtain ⟨t, hrun, hout⟩ :=
        s4_fetch_fault_case s c acc hready syncCfg hacc inScope hil hal hnoRes k lvl allFault
      exact .exc .instrAbort t hrun hout (.inl rfl)
  · exact s4_fetchInstr_misaligned s c acc hready syncCfg hal

/-- **S4 (signed: amendments D808 and H5, D836)**. -/
theorem s4_fetchInstr_holds [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped.Facts] :
    s4_fetchInstr_stmt :=
  fun s c acc hready syncCfg hacc htr hil hnoRes =>
    s4_fetchInstr_of_noRes s c acc hready syncCfg hacc htr hil hnoRes

end IsaWitness.Std.Cycle.Proof
