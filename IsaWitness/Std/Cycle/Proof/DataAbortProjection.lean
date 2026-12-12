/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.Release.Premises.EntryReturn
import IsaWitness.Std.Arch.Exception.Internal.EntryVlow
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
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
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Release
set_option autoImplicit false

public section

/-- Measured from the local call, irrespective of memory updates before the abort. -/
theorem dataAbort_projection {sX u : State}
    (hEW : ExecW sX u) (va : BitVec 64) (acc : AccessDescriptor)
    (data : (acc.acctype == .AccessType_IFETCH) = false) (fault : FaultRecord) (before t : State)
    (shape : Exception.TranslationFaultShape fault) (access : fault.access = acc) (bregs : before.regs = u.regs)
    (hab : AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) t) :
    projRegs t = projRegs u := by
  obtain ⟨phase, ⟨controls, _⟩, _, _, _, _⟩ := execW_iff.1 hEW
  obtain ⟨step, _⟩ := (cycleExecReady_iff u).1 phase
  have userB : Debug.UserCtx before := userCtx_congr step.user bregs
  have bfeat : ∀ f, featureAt before.regs f = featureAt u.regs f := fun f => by rw [bregs]
  obtain ⟨action, s', ⟨record, _, _, hact⟩, same, runEq⟩ :=
    Exception.dataAbort_handoff_with_record va fault before userB shape (by rw [access]; exact data)
      (by rw [bfeat]; exact controls.2.2) (by rw [bfeat]; exact controls.1.2.2.2.2.2.1)
  obtain ⟨entry, hLog, logRegs, _, _⟩ : ∃ out, take_exception (some fault) s' = .ok () out ∧
      out.regs = s'.regs ∧ out.mem = s'.mem ∧ out.events = s'.events.push (.takeException (some fault)) := ⟨_, rfl, rfl, rfl, rfl⟩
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
  rw [runEq, hact] at hab
  simp only [bind, EStateM.bind, hLog] at hab
  have receipt := ((Iesb.takeException_observed target record before.regs._PC 0 entry ctx quiet).2
      (.Error_ExceptionTaken ()) t hab).2
  obtain ⟨_, _, _, _, _, ps, _, _, fp, _⟩ := id receipt
  have ht : t.regs.PSTATE.EL = target := by
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  have lvl : target = 1#2 ∨ target = 2#2 ∨ target = 3#2 := targetLevels.imp_right Or.inl
  have kept := entryKept_of_receipt (extra := []) (s := entry.regs) (t := t.regs)
    lvl rfl (by simpa only [List.append_nil] using fp)
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := record) (ret := before.regs._PC) (off := 0)
    (s := entry) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    (by rw [entryRegs]; exact step.user.el0) (by rw [entryRegs]; exact step.user.aarch64)
    lvl ht receipt kept (takeException_vlow_iesb target record before.regs._PC 0 entry ctx quiet _ t hab)
  rw [eq, projRegs_congr entryRegs, bregs]
  simp only [← projRegs_pc_el0 step.user.el0]

end
end IsaWitness.Std.Cycle.Proof
