/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Std.Cycle.Proof.S3ReadCross
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Std.Cycle.Proof.S3ReadCross
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedChunk
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Model.Run
public import IsaWitness.Std.Cycle.Proof.ReadErrorBase
public import IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedData
import all IsaWitness.Std.Cycle.Proof.S3StraddleRead
import all IsaWitness.Std.Cycle.Proof.S3GapReadSimdMid
import all IsaWitness.Std.Cycle.Proof.S3ReadSimd
public import IsaWitness.Std.Cycle.Proof.ReadErrorCross
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
import all IsaWitness.Std.Arch.Memory.Internal.LoadRead2
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option maxHeartbeats 1600000
public section

private theorem readPrefix_guard {α : Type} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {next : BitVec (n * 8) → SailM α}
    {terminal : State → Prop} {post : α → State → Prop}
    (guard : ∀ t, Frame s t → Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = false ∧ Frame t u))
    (cont : ∀ v t, Frame s t → NormalOrTakenWith terminal (next v) t post) :
    NormalOrTakenWith terminal (beforeRead2 va n acc (IsAligned__1 va n) next) s post := by
  unfold beforeRead2
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1640) FrameOk.undefConstraint) (fun _ _ f => f))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1641) (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
      (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8))))) (fun _ _ f => f))) fun _ u second => ?_
  have initial := frame.trans second
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (guard u initial)) fun _ before result => ?_
  obtain ⟨rfl, checked⟩ := result
  simp only [Bool.false_eq_true, ite_false]
  have ready := initial.trans checked
  exact cont _ before ready

theorem readOrderedQuantity_frame {x s : State} (h : ExecW x s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (memory : MemPremises s) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update}) :
    ReadFrameP s va n acc := by
  have nf : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with k | k <;> rw [k] <;> rfl
  let aligned := IsAligned__1 va n
  have notNV : (acc.acctype == .AccessType_NV2) = false := by
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  have pre : LdstKit.BigEnd.bigEndPre s.regs := ⟨scope.execEL0, scope.aarch64, scope.noA32, scope.aa64el0⟩
  have le : LdstKit.BigEnd.bigEnd0 s.regs = false := by
    unfold runVal at little
    rw [LdstKit.BigEnd.bigEndian_run' _ notNV s pre] at little
    exact Option.some.inj little
  refine readFrame_of_inner (post := fun _ t => t.regs = s.regs) width ?_ (fun _ _ eq => eq)
  refine readPrefix_guard (terminal := fun t => CycleEpilogueReady t ∧ projRegs t = projRegs s)
    (post := fun (_ : BitVec (n * 8)) t => t.regs = s.regs) guard ?_
  intro v before ready
  simp only [noHalves,Bool.false_eq_true,ite_false]
  rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨true, before,
    quantityGate_true ready.1 memory width quantity, rfl, rfl⟩ : Runs _ before (fun v t => v = true ∧ t = before)))
    fun _ t decision => ?_
  obtain ⟨rfl, fixed⟩ := decision
  subst t
  simp only [ite_true]
  have currentScope := inScope_same_regs_mem scope ready.1 ready.2.1
  have sameMem : memOf before = memOf s := by unfold memOf; rw [ready.2.1]
  have chunk := orderedReadChunk_normal_or_fault_with_terminal
    currentScope data (orderedMemPremises scope memory ready.1) aligned quantity width ordered
    (by rw [sameMem]; intro alt hm pa a g p outcome
        obtain ⟨ram, bound, bytes⟩ := backing alt hm pa a g p outcome
        exact ⟨ram, bound, by unfold ReadBacked at bytes ⊢; simpa only [ready.2.1] using bytes⟩)
    (fun t eq => abort_projection_terminal h nf t (eq.trans ready.1))
  rcases chunk with ⟨v, done, result, post⟩ | ⟨t, fault, ended⟩
  · rw [sameMem] at post
    have post0 := ReadPost.before ready post
    have same : done.regs = s.regs := by
      obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post0
      exact same
    have endian : BigEndian acc.acctype done = .ok false (LdstKit.BigEnd.bigEndState done) := by
      rw [LdstKit.BigEnd.bigEndian_run' _ notNV done (by rw [same]; exact pre), same, le]
    dsimp only [aligned] at result
    refine Or.inl ⟨v, LdstKit.BigEnd.bigEndState done, ?_, (frame_bigEndState done).1.trans same⟩
    simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, result, endian,
      Sail.BitVec.castWidth_eq, Bool.false_eq_true, ite_false, pure, EStateM.pure]
  · dsimp only [aligned] at fault
    exact Or.inr ⟨t, by simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, fault], ended⟩

end
end IsaWitness.Std.Translate.Proof
