/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.UserView.Fetch.Internal.FetchEntryLiveness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.EntryConfig
import IsaWitness.Std.Arch.Fetch.FetchTransport
import IsaWitness.Std.Arch.Translate.Internal.Facts
import IsaWitness.Std.Arch.Exception.Feat
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.Cycle.Proof.S3Parts
import IsaWitness.Std.Arch.Exception.Internal.DataAbortRecord
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false

public section

/-- The abort handoff and observed exception entry preserve the EL0 configuration. -/
theorem dataAbort_cfg {W : Footprint} {sX u : State}
    (h : ExecInvW W sX u) (va : BitVec 64) (acc : AccessDescriptor)
    (data : (acc.acctype == .AccessType_IFETCH) = false) (fault : FaultRecord) (before : State)
    (shape : Exception.TranslationFaultShape fault) (access : fault.access = acc) (bregs : before.regs = u.regs)
    {c : Translate.Cfg} {base : BitVec 64} (scope : Translate.InScope u base acc c) (host : c.regime = .Regime_EL20) :
    ∃ t, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) t ∧
    ∀ q, Translate.cfgAt t q = Translate.cfgAt u q := by
  obtain ⟨hEI, _⟩ := execInvW_iff.1 h
  obtain ⟨hEW, _⟩ := execInv_iff.1 hEI
  obtain ⟨phase, ⟨controls, a64enc⟩, _, _, _, _⟩ := execW_iff.1 hEW
  obtain ⟨step, security⟩ := (cycleExecReady_iff u).1 phase
  have userB : Debug.UserCtx before := userCtx_congr step.user bregs
  have bfeat : ∀ f, featureAt before.regs f = featureAt u.regs f := fun f => by rw [bregs]
  obtain ⟨action, s', ⟨record, kind, noPa, hact⟩, same, runEq⟩ :=
    Exception.dataAbort_handoff_with_record va fault before userB shape (by rw [access]; exact data)
      (by rw [bfeat]; exact controls.2.2) (by rw [bfeat]; exact controls.1.2.2.2.2.2.1)
  obtain ⟨entry, hLog, logRegs⟩ : ∃ out, take_exception (some fault) s' = .ok () out ∧
      out.regs = s'.regs := ⟨_, rfl, rfl⟩
  let target := abortTarget (Regime.el2Enabled before).1 ((Register.HCR_EL2.get before.regs).getLsbD 27) false
  have targetLevels : target = EL1 ∨ target = EL2 := by
    unfold target abortTarget
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have entryB : entry.regs = before.regs := logRegs.trans same.1
  have entryRegs : entry.regs = u.regs := entryB.trans bregs
  have enabledE (is2 : target = EL2) : (Regime.el2Enabled entry).1 = true :=
    (Exception.el2Enabled_congr before entry entryB userB.noAArch32Above.2.2).trans
      (abortTarget_el2 _ _ _ is2)
  have ctx := UserView.Decode.exceptionEntry_ctx_of_halted entry entry (same_refl' entry)
    (userCtx_congr step.user entryRegs) (by rw [entryRegs]; exact haltedAt_of_off step.off)
    (by rw [entryRegs]; exact controls.1.2.2.2.2.1) (by rw [entryRegs]; exact controls.2.1)
    target targetLevels enabledE
  have quiet : CatchQuiet entry := by
    have q := catchQuiet_of_off u u step.off (same_refl' u)
    unfold CatchQuiet at *
    rw [entryRegs]
    exact q
  have configuration : EntryLivenessConfig entry.regs := by rw [entryRegs]; exact controls.1
  have liveKind : EntryLivenessKind record.exceptype := by
    rw [kind]; exact (entryLivenessKind_iff _).2 (by simp)
  have length : EntryReportReadsLength record.exceptype → entry.regs.__ThisInstrEnc ≠ .__T16 := by
    intro _
    rw [entryRegs]
    rw [thisInstrA64_iff.1 a64enc]
    intro h
    cases h
  obtain ⟨tE, taken⟩ := takeException_el0_taken target record before.regs._PC 0 entry ctx quiet
    (by rw [entryRegs]; exact step.user.el0) configuration (.intro liveKind length noPa)
  refine ⟨tE, ?_, ?_⟩
  · rw [runEq, hact]
    simp only [bind, EStateM.bind, hLog]
    exact taken
  have receipt := ((Iesb.takeException_observed target record before.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) tE taken).2
  have here := Translate.Proof.cfgAt_some_of_regs scope.cfg entryRegs
  obtain ⟨_, f⟩ := Translate.Proof.cfgAt_facts here
  have hrme : featureAt entry.regs .FEAT_RME = false := by
    have hf := f.rme
    unfold Translate.runVal HaveRME at hf
    rw [Exception.isFeatureImplemented_run] at hf
    simpa using hf
  intro q
  exact (Leak.AtEL.cfgAt_receipt (by rw [entryRegs]; exact scope.execEL0)
    (by rw [entryRegs]; exact scope.aarch64) hrme (by rw [← host]; exact f.regime) targetLevels
    receipt q).trans (Translate.Proof.cfgAt_regs_only u entry q entryRegs)
end
end IsaWitness.Std.Cycle.Proof
