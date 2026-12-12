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
public import IsaWitness.Std.Cycle.Proof.ReadPairCross
import all IsaWitness.Std.Cycle.Proof.S3ReadPOrdered
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairQuantity
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairAlignedCross
import all IsaWitness.Std.Cycle.Proof.S3ReadPairCross
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option maxHeartbeats 1600000
public section

theorem pairQuantity_terminal {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false) (memory : MemPremises s)
    (width : n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : DataAbortEntryWith terminal s acc) :
    (∃ value final, Mem_read__2 va n acc true false s = .ok value final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_read__2 va n acc true false s = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
  have size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have notFetch : (accessOf acc (isAligned va (n / 2))).fetch = false := by unfold accessOf; rcases data.data with e | e <;> rw [e] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (isAligned va (n / 2))) va notFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
            ∀ i < n, ((applyUpdate c.ee s.mem selected.update).get? (pa + i)).isSome := by
      intro selected hmem
      rw [singleton, List.mem_singleton] at hmem
      subst selected
      obtain ⟨ordinary, wrap, bytes⟩ := ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome
      exact ⟨pa, attrs, ng, gp, outcome, ordinary, wrap, fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
    obtain ⟨value, final, completed, post⟩ := memRead2_quantity_run (pair := true) (hi := false) scope data memory
      size (fun _ => width) quantity (aligned := isAligned va (n / 2)) rfl noHalves little chunks
      (by rw [unordered]; intro impossible; cases impossible)
    obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
    exact Or.inl ⟨value, final, completed, regs⟩
  · refine Or.inr (memRead2_data_quantity_fault_taken_with_terminal memory size noHalves true ?_ quantity ?_)
    · intro t frame
      simpa only [ite_true, pairAlign width] using
        (readAlignGate scope data memory frame.1 (n := n) (va := va)
          (aligned := isAligned va (n / 2)) (by rw [unordered]; intro h; cases h))
    · simpa only [ite_true, pairAlign width] using
        (translateData_fault_taken_with_terminal (n := n) scope data.data (isAligned va (n / 2)) faults entry)

theorem pairAligned_frame {x s : State} (h : ExecW x s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (args : PairCrossReadArgs s va n acc c) :
    ((∃ v t, Mem_read__1 va n acc true s = .ok v t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_read__1 va n acc true s = .error (.User (.Error_ExceptionTaken ())) t ∧
        CycleEpilogueReady t ∧ projRegs t = projRegs s) := by
  obtain ⟨scope,data,memory,width,aligned,crosses,noHalves,little,firstBacking,secondBacking⟩ := args
  have nf : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with e | e <;> rw [e] <;> rfl
  have entry := abort_projection_terminal h nf
  have halfWidth : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n = 16 := by
    rw [readHalf_eq]; omega
  have halfAligned : isAligned va (readHalf n) = true := by rwa [readHalf_eq]
  have firstQuantity := inQuantity16_of_aligned halfWidth halfAligned
  have secondQuantity := readSecond_quantity (va := va) width aligned
  have premises {t : State} (regs : t.regs = s.regs) : MemPremises t :=
    ⟨regs ▸ memory.lse2, regs ▸ memory.noMTE2,
      (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
  have raw := read2_alignedPairCross_post (terminal := fun t => CycleEpilogueReady t ∧ projRegs t = projRegs s) scope data memory width aligned crosses noHalves little
    (fun t => ∃ low, ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t) (fun t => t.regs = s.regs) ?_ ?_
  case refine_1 =>
    intro t frame
    have translated := inScope_same_regs_mem scope frame.1 frame.2.1
    have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
    have runHalf := memSingleRead_dataChunk_normal_or_fault_with_terminal translated halfWidth data true firstQuantity
      (premises frame.1) (fun _ => rfl)
      (by rw [sameMem]; intro alt hmem pa attrs ng gp outcome
          obtain ⟨ordinary, wrap, bytes⟩ := firstBacking alt hmem pa attrs ng gp outcome
          refine ⟨ordinary, wrap, ?_⟩
          unfold ReadBacked at bytes ⊢
          simpa only [frame.2.1] using bytes)
      (entry t frame.1)
    unfold AArch64_MemSingle_read
    dsimp only
    rcases runHalf with ⟨val, u, completed, post⟩ | fault
    · rw [sameMem] at post
      have same : u.regs = t.regs := by
        obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
        exact regs
      exact Or.inl ⟨val, u, completed, same.trans frame.1, val, ReadPost.before frame post⟩
    · exact Or.inr fault
  case refine_2 =>
    intro t regs post
    obtain ⟨low, post⟩ := post
    obtain ⟨here, backing⟩ := secondBacking low t post
    have runHalf := memSingleRead_dataChunk_normal_or_fault_with_terminal here halfWidth data true secondQuantity
      (premises regs) (fun _ => rfl) backing (entry t regs)
    unfold AArch64_MemSingle_read
    dsimp only
    rcases runHalf with ⟨val, u, completed, post⟩ | fault
    · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post
      exact Or.inl ⟨val, u, completed, same.trans regs, same.trans regs⟩
    · exact Or.inr fault
  refine readPair_inner (post := fun _ t => ∃ z : State, z.regs = s.regs ∧ Frame z t)
    (by omega) raw ?_
  rintro _ _ ⟨z,eq,fr⟩
  exact fr.1.trans eq

end
end IsaWitness.Std.Translate.Proof
