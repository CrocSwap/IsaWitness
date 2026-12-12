/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import IsaWitness.Std.UserView.Decode.Memory.Internal.StoreData
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryStoreTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedChunk
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross

public import IsaWitness.Std.Cycle.Proof.ExclPairTranslate
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferTerminal
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
public section
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Regime IsaWitness.Std.LdstKit
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.UserView.Decode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

-- CORE: preserve the translation receipt from the quantity path of OrderedTerminal,
-- projecting away choice bookkeeping before and after the physical read.
private theorem exclQuantity_post {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    NormalOrTakenWith terminal (Mem_read__2 va n acc false false) s (fun v t =>
      ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va) c.ee n v {s with mem := t.mem}) := by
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
  have chunk := atomicReadChunk_normal_or_fault_with_terminal currentScope (.inl gpr) (orderedMemPremises scope memory ready.1)
    aligned quantity width ordered
    (by rw [sameMem]; intro alt hmem pa a g p outcome
        obtain ⟨ram, bound, bytes⟩ := backing alt hmem pa a g p outcome
        exact ⟨ram, bound, by unfold ReadBacked at bytes ⊢; simpa only [ready.2.1] using bytes⟩)
    (fun t same => entry t (same.trans ready.1))
  rcases chunk with ⟨v, done, result, post⟩ | ⟨t, fault, ended⟩
  · rw [sameMem] at post
    obtain ⟨alt, hmem, pa, a, g, p, out, same, hm, bytes, _⟩ := post
    have eq := same.trans ready.1
    have endian := orderedBigEndian_run scope gpr little eq
    dsimp only [aligned] at result
    refine Or.inl ⟨v, LdstKit.bigEndState done, ?_, ?_⟩
    simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, result, endian,
      Sail.BitVec.castWidth_eq, Bool.false_eq_true, ite_false, pure, EStateM.pure]
    refine ⟨alt, hmem, pa, a, g, p, out, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · exact (frame_bigEndState done).2.1.trans (by simpa only [ready.2.1] using hm)
    · simpa only [ready.2.1] using bytes
  · dsimp only [aligned] at fault
    exact Or.inr ⟨t, by simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, fault], ended⟩

end IsaWitness.Std.Cycle.Proof
end

