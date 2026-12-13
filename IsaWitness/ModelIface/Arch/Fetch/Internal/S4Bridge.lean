/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Exc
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

end IsaWitness.Std.Cycle.Proof
