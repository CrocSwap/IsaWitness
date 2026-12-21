/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryStoreTerminal
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal
public import IsaWitness.ModelIface.Step.Export.UserAlignTerminal
public import IsaWitness.ModelIface.Step.Interface.S3DataAbort
public import IsaWitness.Cycle.Export.UserBtiCallProjection

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Release IsaWitness.Cycle.Proof.User
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Release.Instruction.Syndrome
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
  [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]

theorem abort_ready_terminal {u : State} (ready : CycleExecReady u)
    (frame : ExecFrame u.regs) {acc : AccessDescriptor}
    (data : (acc.acctype == .AccessType_IFETCH) = false) (z : State) (hz : z.regs = u.regs) :
    DataAbortEntryWith (fun t => CycleEpilogueReady t ∧ projRegs t = projRegs u) z acc := by
  intro va fault before shape access rb
  have bregs := rb.trans hz
  have not16 : u.regs.«__ThisInstrEnc» ≠ .__T16 := by rw [frame.2]; intro e; cases e
  obtain ⟨el, rec, entry, t, lvl, _, same, _, _, ctx, quiet, take, run, ht, hr, _, _, spe, ss⟩ :=
    hDA.dataAbort_take u before va fault ready frame.1.1 frame.1.2.1 frame.1.2.2 not16 bregs
      shape (by rw [access]; exact data)
  refine ⟨t, run, ⟨spe, ss⟩, ?_⟩
  have he : el = 1#2 ∨ el = 2#2 ∨ el = 3#2 := lvl.imp_right Or.inl
  have user := ready.1.user
  obtain ⟨_, _, _, _, _, _, _, _, fp, _⟩ := id hr
  have kept := entryKept_of_receipt (extra := []) (s := entry.regs) (t := t.regs)
    he rfl (by simpa only [List.append_nil] using fp)
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := before.regs._PC)
    (off := 0) (s := entry) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    (by rw [same]; exact user.el0) (by rw [same]; exact user.aarch64) he ht hr kept
    (hV.low el rec _ _ entry ctx quiet _ t take)
  rw [eq, projRegs_congr same, bregs, projRegs_pc_el0 user.el0]

theorem abort_projection_terminal {sX u : State} (h : ExecW sX u) {acc : AccessDescriptor}
    (data : (acc.acctype == .AccessType_IFETCH) = false) (z : State) (hz : z.regs = u.regs) :
    DataAbortEntryWith (fun t => CycleEpilogueReady t ∧ projRegs t = projRegs u) z acc :=
  abort_ready_terminal h.1 h.2.1 data z hz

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
    ∃ t, AArch64_MemSingle_read__1 va n acc aligned pair s = .error (.User (.Error_ExceptionTaken
      ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s :=
  IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal.memSingleRead_fault_taken_with_terminal _ s va n acc aligned pair width quantity lse mte
    (IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal.translateData_fault_taken_with_terminal scope dataKind aligned faults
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
    ∃ t, AArch64_MemSingle_set__1 va n acc aligned pair value s = .error (.User
      (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s :=
  IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryStoreTerminal.memSingleSet_fault_taken_with_terminal _ s va n acc aligned pair value width quantity lse mte
    (IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal.translateData_fault_taken_with_terminal scope dataKind aligned faults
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
    ∃ t, AArch64_MemSingle_set va n acc aligned value s = .error (.User (.Error_ExceptionTaken ()))
      t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s := by
  obtain ⟨t, bad, result⟩ := writeFault_pair_projection h scope dataKind aligned faults width
    quantity lse mte false (Sail.BitVec.castWidth value)
  exact ⟨t, bad, result⟩

open IsaWitness.Cycle.Proof.User.Syndrome

theorem alignmentAbort_projection {W : Footprint} {sX s : State} {Is Iw : State → Prop}
    (h : Faults.ExecInvP W sX s) (va : BitVec 64) (acc : AccessDescriptor)
    (noLs64 : acc.ls64 = false) (data : (acc.acctype == .AccessType_IFETCH) = false) :
    RunOK2 Is Iw (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      ((Exc.alignmentAbort va acc).run s) := by
  obtain ⟨t, taken, ep, proj⟩ := alignmentAbort_taken_with_terminal acc va noLs64
    (abort_projection_terminal h.1.1.1 data s rfl)
  change (Exc.alignmentAbort va acc).run s = _ at taken
  exact runOK2P_of_taken taken fun _ => ⟨ep, proj.trans (Faults.projRegs_of_execInvP h)⟩

end IsaWitness.Release.Instruction.Syndrome
