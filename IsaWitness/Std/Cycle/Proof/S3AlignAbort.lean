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
public import IsaWitness.Std.Cycle.Proof.S6Exception
import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import IsaWitness.Std.Arch.Exception.Internal.DataAbortRecord

/-!
# The alignment-abort call (`Exc.alignmentAbort`) of PartTaken

An `Exc.alignmentAbort va acc` call that takes an exception from a cycle-execute-ready state `s` is a data-abort
entry measured from `s` (the alignment fault record frames everything but the draw counters), and the cycle end
`userEnd` runs after it.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false

public section

/-- **Alignment-abort call.** From a cycle-execute-ready state `s` with the synchronous-entry controls, the
kernel-maintained configuration and `ShouldAdvanceIT` clear, an `Exc.alignmentAbort va acc` call (data access,
not LS64) that takes an exception ends in a `.dataAbort` entry measured from `s` with no pre-entry writes; then
`userEnd` runs (`SyncEnd`, `EdscrOk`). -/
theorem alignmentAbort_entry (s : State) (phase : CycleExecReady s)
    (controls : CycleSynchronousEntryConfig s.regs) (kernel : KernelMaintainedCfg s.regs)
    (hIT : Register.ShouldAdvanceIT.get s.regs = false)
    (va : BitVec 64) (acc : AccessDescriptor) (noLs64 : acc.ls64 = false)
    (data : (acc.acctype == .AccessType_IFETCH) = false) (tE : State)
    (hrun : (Exc.alignmentAbort va acc).run s = .error (.User (.Error_ExceptionTaken ())) tE) :
    ExceptionOutcomeFrom [] .dataAbort s tE ∧ (tE.regs.PSTATE.EL = 1#2 ∨ tE.regs.PSTATE.EL = 2#2) ∧ ∃ t, SyncEnd tE t ∧ EdscrOk t := by
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨fault, before, recRun, shape, access, frame⟩ := Translate.Proof.alignmentFault_record acc s noLs64
  have userB : Debug.UserCtx before := userCtx_congr step.user frame.1
  have hrunA : AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) tE := by
    have h := hrun
    simp only [Exc.run, bind, EStateM.bind, recRun] at h
    exact h
  have bfeat : ∀ f, featureAt before.regs f = featureAt s.regs f := fun f => by rw [frame.1]
  obtain ⟨action, s', ⟨record, kind, _, hact⟩, same, runEq⟩ :=
    Exception.dataAbort_handoff_with_record va fault before userB shape (by rw [access]; exact data)
      (by rw [bfeat]; exact controls.2.2) (by rw [bfeat]; exact controls.1.2.2.2.2.2.1)
  obtain ⟨entry, hLog, logRegs, logMem, logTags⟩ : ∃ out, take_exception (some fault) s' = .ok () out ∧
      out.regs = s'.regs ∧ out.mem = s'.mem ∧ out.tags = s'.tags := ⟨_, rfl, rfl, rfl, rfl⟩
  rw [runEq, hact] at hrunA
  simp only [bind, EStateM.bind, hLog] at hrunA
  let target := abortTarget (Regime.el2Enabled before).1 ((Register.HCR_EL2.get before.regs).getLsbD 27) false
  have targetLevels : target = EL1 ∨ target = EL2 := by
    unfold target abortTarget
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have entryB : entry.regs = before.regs := logRegs.trans same.1
  have entryRegs : entry.regs = s.regs := entryB.trans frame.1
  have entryMem : entry.mem = s.mem := logMem.trans (same.2.1.trans frame.2.1)
  have entryTags : entry.tags = s.tags := logTags.trans (same.2.2.1.trans frame.2.2.2.2.2.2)
  have enabledE (is2 : target = EL2) : (Regime.el2Enabled entry).1 = true :=
    (Exception.el2Enabled_congr before entry entryB userB.noAArch32Above.2.2).trans
      (abortTarget_el2 _ _ _ is2)
  have ctx := UserView.Decode.exceptionEntry_ctx_of_halted entry entry (same_refl' entry)
    (userCtx_congr step.user entryRegs) (by rw [entryRegs]; exact haltedAt_of_off step.off)
    (by rw [entryRegs]; exact controls.1.2.2.2.2.1) (by rw [entryRegs]; exact controls.2.1)
    target targetLevels enabledE
  have quiet : CatchQuiet entry := by
    have q := catchQuiet_of_off s s step.off (same_refl' s)
    unfold CatchQuiet at *
    rw [entryRegs]
    exact q
  have receipt := ((Iesb.takeException_observed target record before.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) tE hrunA).2
  have hne : target ≠ 0#2 := by rcases targetLevels with h | h <;> rw [h] <;> decide
  have hEL : tE.regs.PSTATE.EL = target := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := receipt
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  have hed : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
    rcases kernel.edscrNonDebug with h | h <;> simp only [Atom.holds, beq_iff_eq] at h
    · show (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
      rw [h]; decide
    · show (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
      rw [h]; decide
  refine ⟨?_, hEL.symm ▸ targetLevels, entry_syncEnd_from target targetLevels record before.regs._PC 0 s entry tE ctx quiet hrunA
    (by rw [entryRegs]; exact Exception.restore_self _ _) step.off.speIdle step.off.mdscr.1 security
    step.user.noAArch32Above step.user.aa64el0 enabledE hIT hed⟩
  unfold ExceptionOutcomeFrom
  refine ⟨target, record, before.regs._PC, 0, targetLevels.elim .inl (fun h => .inr (.inl h)), by rw [kind]; rfl, hEL,
    Iesb.receipt_transport [] (List.nil_sublist _) target record before.regs._PC 0 hne s entry tE
      step.user.aarch64 (by rw [entryRegs]; rfl) entryMem entryTags receipt, ?_⟩
  intro _
  have hf := (s6_exceptionEntry_far target targetLevels record before.regs._PC 0 entry ctx quiet _ tE hrunA).1
    (by rw [reports, kind]; rfl) (by rw [kind]; rfl)
  generalize target = el at hf targetLevels ⊢
  rcases targetLevels with rfl | rfl <;> exact hf

/-- **Alignment-abort liveness.** Under the same readiness (and an A64 current instruction), the call does take an
exception. -/
theorem alignmentAbort_live (s : State) (phase : CycleExecReady s)
    (controls : CycleSynchronousEntryConfig s.regs)
    (a64enc : Register.__ThisInstrEnc.get s.regs = .__A64)
    (va : BitVec 64) (acc : AccessDescriptor) (noLs64 : acc.ls64 = false)
    (data : (acc.acctype == .AccessType_IFETCH) = false) :
    ∃ tE, (Exc.alignmentAbort va acc).run s = .error (.User (.Error_ExceptionTaken ())) tE := by
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨fault, before, recRun, shape, access, frame⟩ := Translate.Proof.alignmentFault_record acc s noLs64
  have userB : Debug.UserCtx before := userCtx_congr step.user frame.1
  have bfeat : ∀ f, featureAt before.regs f = featureAt s.regs f := fun f => by rw [frame.1]
  obtain ⟨action, s', ⟨record, kind, noPa, hact⟩, same, runEq⟩ :=
    Exception.dataAbort_handoff_with_record va fault before userB shape (by rw [access]; exact data)
      (by rw [bfeat]; exact controls.2.2) (by rw [bfeat]; exact controls.1.2.2.2.2.2.1)
  obtain ⟨entry, hLog, logRegs, _, _⟩ : ∃ out, take_exception (some fault) s' = .ok () out ∧
      out.regs = s'.regs ∧ out.mem = s'.mem ∧ out.tags = s'.tags := ⟨_, rfl, rfl, rfl, rfl⟩
  let target := abortTarget (Regime.el2Enabled before).1 ((Register.HCR_EL2.get before.regs).getLsbD 27) false
  have targetLevels : target = EL1 ∨ target = EL2 := by
    unfold target abortTarget
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have entryB : entry.regs = before.regs := logRegs.trans same.1
  have entryRegs : entry.regs = s.regs := entryB.trans frame.1
  have enabledE (is2 : target = EL2) : (Regime.el2Enabled entry).1 = true :=
    (Exception.el2Enabled_congr before entry entryB userB.noAArch32Above.2.2).trans
      (abortTarget_el2 _ _ _ is2)
  have ctx := UserView.Decode.exceptionEntry_ctx_of_halted entry entry (same_refl' entry)
    (userCtx_congr step.user entryRegs) (by rw [entryRegs]; exact haltedAt_of_off step.off)
    (by rw [entryRegs]; exact controls.1.2.2.2.2.1) (by rw [entryRegs]; exact controls.2.1)
    target targetLevels enabledE
  have quiet : CatchQuiet entry := by
    have q := catchQuiet_of_off s s step.off (same_refl' s)
    unfold CatchQuiet at *
    rw [entryRegs]
    exact q
  have configuration : EntryLivenessConfig entry.regs := by rw [entryRegs]; exact controls.1
  have liveKind : EntryLivenessKind record.exceptype := by
    rw [kind]; exact (entryLivenessKind_iff _).2 (by simp)
  have length : EntryReportReadsLength record.exceptype → entry.regs.__ThisInstrEnc ≠ .__T16 := by
    intro _
    rw [entryRegs]
    change Register.__ThisInstrEnc.get s.regs ≠ _
    rw [a64enc]
    intro h
    cases h
  obtain ⟨tE, taken⟩ := takeException_el0_taken target record before.regs._PC 0 entry ctx quiet
    (by rw [entryRegs]; exact step.user.el0) configuration (.intro liveKind length noPa)
  refine ⟨tE, ?_⟩
  simp only [Exc.run, bind, EStateM.bind, recRun, runEq, hact, hLog]
  exact taken

end


end IsaWitness.Std.Cycle.Proof
