/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.EntryEvents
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

/-- A translation data abort appends exactly its exception marker and preserves memory. -/
theorem dataAbort_log {W : Footprint} {sX u : State}
    (h : ExecInvW W sX u) (va : BitVec 64) (acc : AccessDescriptor)
    (data : (acc.acctype == .AccessType_IFETCH) = false) (fault : FaultRecord) (before t : State)
    (shape : Exception.TranslationFaultShape fault) (access : fault.access = acc) (bregs : before.regs = u.regs)
    (hab : AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) t) :
    t.events = before.events.push (.takeException (some fault)) ∧ t.mem = before.mem := by
  obtain ⟨hEI, _⟩ := execInvW_iff.1 h
  obtain ⟨hEW, _⟩ := execInv_iff.1 hEI
  obtain ⟨phase, ⟨controls, _⟩, _, _, _, _⟩ := execW_iff.1 hEW
  obtain ⟨step, security⟩ := (cycleExecReady_iff u).1 phase
  have userB : Debug.UserCtx before := userCtx_congr step.user bregs
  have bfeat : ∀ f, featureAt before.regs f = featureAt u.regs f := fun f => by rw [bregs]
  obtain ⟨action, s', ⟨record, _, _, hact⟩, same, runEq⟩ :=
    Exception.dataAbort_handoff_with_record va fault before userB shape (by rw [access]; exact data)
      (by rw [bfeat]; exact controls.2.2) (by rw [bfeat]; exact controls.1.2.2.2.2.2.1)
  obtain ⟨entry, hLog, logRegs, logMem, logEvents⟩ : ∃ out, take_exception (some fault) s' = .ok () out ∧
      out.regs = s'.regs ∧ out.mem = s'.mem ∧ out.events = s'.events.push (.takeException (some fault)) := ⟨_, rfl, rfl, rfl, rfl⟩
  let target := abortTarget (Regime.el2Enabled before).1 ((Register.HCR_EL2.get before.regs).getLsbD 27) false
  have targetLevels : target = EL1 ∨ target = EL2 := by
    unfold target abortTarget
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have entryB : entry.regs = before.regs := logRegs.trans same.1
  have entryRegs : entry.regs = u.regs := entryB.trans bregs
  have entryMem : entry.mem = before.mem := logMem.trans same.2.1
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
  rw [runEq, hact] at hab
  simp only [bind, EStateM.bind, hLog] at hab
  have log := takeException_events target record before.regs._PC 0 entry t ctx quiet _ hab
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ :=
    ((Iesb.takeException_observed target record before.regs._PC 0 entry ctx quiet).2
      (.Error_ExceptionTaken ()) t hab).2
  exact ⟨by rw [log, logEvents, same.2.2.2], mem.trans entryMem⟩
end
end IsaWitness.Std.Cycle.Proof
