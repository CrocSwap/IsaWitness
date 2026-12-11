/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Fetch.Internal.FetchBacking
public import IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Fetch.Internal.Fetch
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import IsaWitness.Std.UserView.Cycle.Internal.CycleEntryEpilogue
import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.UserView.Fetch.Internal.FetchEntryLiveness
import all IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import IsaWitness.Std.Arch.Exception.Internal.TranslateFault
public import IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
public import IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Parts
import IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import IsaWitness.Std.Cycle.Proof.EntrySyncEnd
import IsaWitness.Std.Cycle.Proof.S3Interrupt
import IsaWitness.Std.Arch.Exception.SpAlignEntry

/-!
# The SP-alignment call (`Exc.spAlignmentFault`) of PartTaken

From a cycle-execute-ready state with the synchronous-entry controls and the kernel-maintained configuration, the
EL0 stack-alignment fault takes an `.alignment` entry measured from the call state (no writes before the entry), with
the EDSCR status kept and the epilogue ready. The record is `Exception_SPAlignment`, which reports no FAR
(`reportsFar` false), so the FAR conjunct of the outcome is vacuous (Doug's guard, 2026-12-10).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

public section

/-- **SP-alignment call.** The call takes an exception, and the entry is an `.alignment` outcome measured from `s`
with the EDSCR status kept and the epilogue ready. -/
theorem spAlignmentFault_entry (s : State) (phase : CycleExecReady s)
    (controls : CycleSynchronousEntryConfig s.regs) (kernel : KernelMaintainedCfg s.regs)
    (a64enc : Register.__ThisInstrEnc.get s.regs = .__A64) :
    ∃ t, Exc.spAlignmentFault.run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      ExceptionOutcomeFrom [] .alignment s t ∧ (t.regs.PSTATE.EL = 1#2 ∨ t.regs.PSTATE.EL = 2#2) ∧ EdscrOk t ∧ CycleEpilogueReady t := by
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨action, entry, ⟨rec, kind, _, _, noPa, hact⟩, same, runEq⟩ :=
    spAlignmentFault_handoff_with_record s step.user.el0 step.user.noAArch32Above.2.2
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have ctx := branchTargetEntry_ctx s entry same step.user step.off security.1 controls.2.1
  have quiet := catchQuiet_of_off s entry step.off same
  have configuration : EntryLivenessConfig entry.regs := by rw [same.1]; exact controls.1
  have liveKind : EntryLivenessKind rec.exceptype := by
    rw [kind]; exact (entryLivenessKind_iff _).2 (by simp)
  have length : EntryReportReadsLength rec.exceptype → entry.regs.__ThisInstrEnc ≠ .__T16 := by
    intro _
    rw [same.1]
    change Register.__ThisInstrEnc.get s.regs ≠ _
    rw [a64enc]
    intro h
    cases h
  obtain ⟨t, taken⟩ := takeException_el0_taken target rec s.regs._PC 0 entry ctx quiet
    (by rw [same.1]; exact step.user.el0) configuration (.intro liveKind length noPa)
  have hrun : Exc.spAlignmentFault.run s = .error (.User (.Error_ExceptionTaken ())) t := by
    show AArch64_SPAlignmentFault () s = _
    rw [runEq, hact]
    exact taken
  have receipt := ((Iesb.takeException_observed target rec s.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) t taken).2
  have entryPhase : CycleExecReady entry := (cycleExecReady_iff entry).2
    ⟨stepReady_of_same same step, same.1 ▸ security⟩
  have levels : target = EL1 ∨ target = EL2 := by
    unfold target
    rw [undefTarget_eq]
    split <;> simp
  have enables : target = EL2 → ∃ u, EL2Enabled () entry = .ok true u := by
    intro at2
    have enabled := undefTarget_el2 _ _ at2
    have query := el2Enabled_run entry
    rw [el2Enabled_congr s entry same.1 step.user.noAArch32Above.2.2, enabled] at query
    exact ⟨_, query⟩
  have epilogue : CycleEpilogueReady t := entry_epilogue_of_exec entryPhase receipt levels enables
  have hne : target ≠ 0#2 := by rcases levels with h | h <;> rw [h] <;> decide
  have hEL : t.regs.PSTATE.EL = target := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := receipt
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  refine ⟨t, hrun, ?_, hEL.symm ▸ levels, ?_, epilogue⟩
  · unfold ExceptionOutcomeFrom
    exact ⟨target, rec, s.regs._PC, 0, levels.elim .inl (fun h => .inr (.inl h)), by rw [kind]; rfl, hEL,
      Iesb.receipt_transport [] (List.nil_sublist _) target rec s.regs._PC 0 hne s entry t step.user.aarch64
        (by rw [same.1]; rfl) same.2.1 same.2.2.1 receipt,
      fun h => absurd h (by rw [kind]; decide)⟩
  · unfold EdscrOk
    rw [takeException_preserves_edscr target hne rec s.regs._PC 0 entry t ctx quiet taken, same.1]
    rcases kernel.edscrNonDebug with h | h <;> simp only [Atom.holds, beq_iff_eq] at h
    · show (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
      rw [h]; decide
    · show (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
      rw [h]; decide

end


end IsaWitness.Std.Cycle.Proof
