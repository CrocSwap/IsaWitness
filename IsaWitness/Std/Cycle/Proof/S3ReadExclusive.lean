/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadExclSimdStmt
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
import all IsaWitness.Std.Cycle.Proof.S3ReadExclSimdStmt
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusivePayloadNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicMemoryNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-!
# S3: exclusive data reads at a call state (statement E of `S3ReadExclSimdStmt`)

An exclusive GPR read (`acc.exclusive = true`: LDXR/LDAXR, and the 8-byte reads of LDXP/LDAXP) at a call state `u`
of the instruction started at `sX`. The model's exclusive alignment check (`exclusiveAtomicAlignment_run`) passes
exactly when the access fits one 16-byte quantity; then one chunk read runs with its `ReadPost` (through
`S3ReadOrderedMis.ordReadChunkOk_mem`, which takes any exclusive/atomic/ordered access, including the
misaligned-atomic choice), so `execInvW_readPost` keeps `ExecInvW W sX`. Outside one quantity the model takes an
alignment abort into `ReadAbortDone W sX`. Translation faults take a data abort into `ReadAbortDone W sX`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

/-- One exclusive chunk read, any `aligned` flag: `ReadPost`, or a `ReadAbortDone` abort. -/
private theorem exclReadChunk_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR)
    (exclusive : acc.exclusive = true)
    (memory : MemPremises s) (aligned : Bool) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_read__1 va n acc aligned false) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) := by
  have noFetch : (accessOf acc aligned).fetch = false := by
    unfold accessOf; rw [gpr]; rfl
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true := by
    rw [exclusive]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · refine ordReadChunkOk_mem hW ha64 h aligned scope (.inl gpr) memory width quantity ?_ ordered
    intro selected member
    rw [singleton, List.mem_singleton] at member
    subst selected
    obtain ⟨ram, bound, bytes⟩ := backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome
    exact ⟨pa, attrs, ng, gp, outcome, ram, bound, fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
  · exact .inr (memSingleRead_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX) s va n acc aligned false
      width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken_mem scope (.inl gpr) aligned faults
        (Cycle.Proof.readAbort_entry hW ha64 h aligned scope notIfetch)))

/-- The in-quantity exclusive read: the alignment check passes, one chunk read with `ReadPost`. -/
private theorem exclRead_quantity_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) {s : State} (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (exclusive : acc.exclusive = true)
    (memory : MemPremises s) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc false false) s
      (fun _ t => ∃ v : BitVec (n * 8),
        ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va) c.ee n v t) := by
  let aligned := IsAligned__1 va n
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by rw [gpr]; rfl
  unfold Mem_read__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1640) FrameOk.undefConstraint) (fun _ _ f => f))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1641) (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
      (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8))))) (fun _ _ f => f))) fun _ u second => ?_
  have initial := frame.trans second
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (guard u initial)) fun _ before result => ?_
  obtain ⟨rfl, checked⟩ := result
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have ready := initial.trans checked
  rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨true, before,
    quantityGate_true ready.1 memory width quantity, rfl, rfl⟩ : Runs _ before (fun v t => v = true ∧ t = before)))
    fun _ t decision => ?_
  obtain ⟨rfl, fixed⟩ := decision
  subst t
  simp only [ite_true]
  have currentScope := inScope_same_regs_mem scope ready.1 ready.2.1
  have sameMem : memOf before = memOf s := by unfold memOf; rw [ready.2.1]
  have chunk := exclReadChunk_mem hW ha64 (Cycle.Proof.execInvW_same ready.1 ready.2.1 ready.2.2.2.2.2.2 h)
    currentScope gpr exclusive (orderedMemPremises scope memory ready.1) aligned quantity width
    (by rw [sameMem]; intro alt member pa a g p outcome
        obtain ⟨ram, bound, bytes⟩ := backing alt member pa a g p outcome
        exact ⟨ram, bound, by unfold ReadBacked at bytes ⊢; simpa only [ready.2.1] using bytes⟩)
  rcases chunk with ⟨v, done, result, post⟩ | ⟨t, fault, ended⟩
  · rw [sameMem] at post
    have post0 := ReadPost.before ready post
    have same : done.regs = s.regs := by
      obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post0
      exact same
    have endian := orderedBigEndian_run scope gpr little same
    dsimp only [aligned] at result
    refine Or.inl ⟨v, LdstKit.bigEndState done, ?_, v, ReadPost.after post0 (frame_bigEndState done)⟩
    simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, result, endian,
      Sail.BitVec.castWidth_eq, Bool.false_eq_true, ite_false, pure, EStateM.pure]
  · dsimp only [aligned] at fault
    exact Or.inr ⟨t, by simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, fault], ended⟩

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

end


end IsaWitness.Std.Cycle.Proof
