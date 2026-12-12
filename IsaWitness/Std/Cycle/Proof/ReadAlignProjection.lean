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
import IsaWitness.Std.Cycle.Proof.S3ExcCallsSveSme
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.Cycle.Proof.S3Parts
import IsaWitness.Std.Arch.Exception.Internal.DataAbortRecord
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
public import IsaWitness.Std.Cycle.Proof.DataAbortProjection
import IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryStoreTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Release
set_option autoImplicit false

public section


theorem abort_projection_terminal {sX u : State} (h : ExecW sX u) {acc : AccessDescriptor}
    (data : (acc.acctype == .AccessType_IFETCH) = false) (z : State) (hz : z.regs = u.regs) :
    DataAbortEntryWith (fun t => CycleEpilogueReady t ∧ projRegs t = projRegs u) z acc := by
  intro va fault before shape access rb
  have bregs := rb.trans hz
  obtain ⟨phase, ⟨controls, enc⟩, _, _, _, _⟩ := execW_iff.1 h
  obtain ⟨step, _⟩ := (cycleExecReady_iff u).1 phase
  have userB : Debug.UserCtx before := userCtx_congr step.user bregs
  have bfeat : ∀ f, featureAt before.regs f = featureAt u.regs f := fun f => by rw [bregs]
  obtain ⟨action, s', ⟨record, kind, noPa, hact⟩, same, runEq⟩ :=
    Exception.dataAbort_handoff_with_record va fault before userB shape (by rw [access]; exact data)
      (by rw [bfeat]; exact controls.2.2) (by rw [bfeat]; exact controls.1.2.2.2.2.2.1)
  obtain ⟨entry, hLog, logRegs⟩ : ∃ out, take_exception (some fault) s' = .ok () out ∧
      out.regs = s'.regs := ⟨_, rfl, rfl⟩
  let target := abortTarget (Regime.el2Enabled before).1 ((Register.HCR_EL2.get before.regs).getLsbD 27) false
  have levels : target = EL1 ∨ target = EL2 := by
    unfold target abortTarget
    split
    · exact .inr rfl
    · exact .inl rfl
  have entryB : entry.regs = before.regs := logRegs.trans same.1
  have er : entry.regs = u.regs := entryB.trans bregs
  have enabled (is2 : target = EL2) : (Regime.el2Enabled entry).1 = true :=
    (Exception.el2Enabled_congr before entry entryB userB.noAArch32Above.2.2).trans
      (abortTarget_el2 _ _ _ is2)
  have avail : haveEL entry.regs target = true := by
    rcases levels with he | he
    · rw [he]; rfl
    · rw [he]; exact el2Enabled_haveEL entry (enabled he)
  have liveKind : EntryLivenessKind record.exceptype := by
    rw [kind]; exact (entryLivenessKind_iff _).2 (by simp)
  obtain ⟨t, taken, ep, _⟩ := takeException_taken_any target (levels.imp_right Or.inl)
    record before.regs._PC 0 entry entry (UserView.cycleExecReady_sameRegs er phase)
    (by rw [er]; exact controls) (by rw [er, thisInstrA64_iff.1 enc]; intro e; cases e)
    (same_refl' entry) avail enabled ((entryLivenessKindExt_iff _).2 (.inl liveKind)) noPa
  have ab : AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) t := by
    rw [runEq, hact]
    simp only [bind, EStateM.bind, hLog]
    exact taken
  exact ⟨t, ab, ep, dataAbort_projection h va acc data fault before t shape access bregs ab⟩

theorem readAlign_projection {x s : State} (h : ExecW x s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor}
    (data : (acc.acctype == .AccessType_IFETCH) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (guard : alignmentAbortGuard s va n acc false) (noLs64 : acc.ls64 = false) :
    ∃ t, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s :=
  memRead_alignmentFault_taken_with_terminal width guard noLs64 (abort_projection_terminal h data)

theorem readTranslate_pair_projection {x s : State} (h : ExecW x s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : InScope s va acc c)
    (dataKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (aligned : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (mte : featureAt s.regs .FEAT_MTE2 = false) (pair : Bool) :
    ∃ t, AArch64_MemSingle_read__1 va n acc aligned pair s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s :=
  memSingleRead_fault_taken_with_terminal _ s va n acc aligned pair width quantity lse mte
    (translateData_fault_taken_with_terminal scope dataKind aligned faults
      (abort_projection_terminal h (by rcases dataKind with e | e <;> rw [e] <;> rfl) s rfl))

theorem readTranslate_projection {x s : State} (h : ExecW x s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : InScope s va acc c)
    (dataKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (aligned : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (mte : featureAt s.regs .FEAT_MTE2 = false) :
    ∃ t, AArch64_MemSingle_read va n acc aligned s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s := by
  obtain ⟨t, bad, result⟩ := readTranslate_pair_projection h scope dataKind aligned faults width
    quantity lse mte false
  exact ⟨t, by simp only [AArch64_MemSingle_read, Functor.map, EStateM.map, bad], result⟩

theorem writeFault_pair_projection {x s : State} (h : ExecW x s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : InScope s va acc c)
    (dataKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (aligned : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (mte : featureAt s.regs .FEAT_MTE2 = false) (pair : Bool) (value : BitVec (n * 8)) :
    ∃ t, AArch64_MemSingle_set__1 va n acc aligned pair value s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s :=
  memSingleSet_fault_taken_with_terminal _ s va n acc aligned pair value width quantity lse mte
    (translateData_fault_taken_with_terminal scope dataKind aligned faults
      (abort_projection_terminal h (by rcases dataKind with e | e <;> rw [e] <;> rfl) s rfl))

theorem writeFault_projection {x s : State} (h : ExecW x s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : InScope s va acc c)
    (dataKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (aligned : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (mte : featureAt s.regs .FEAT_MTE2 = false) (value : BitVec (n * 8)) :
    ∃ t, AArch64_MemSingle_set va n acc aligned value s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s := by
  obtain ⟨t, bad, result⟩ := writeFault_pair_projection h scope dataKind aligned faults width
    quantity lse mte false (Sail.BitVec.castWidth value)
  exact ⟨t, bad, result⟩

end
end IsaWitness.Std.Cycle.Proof
