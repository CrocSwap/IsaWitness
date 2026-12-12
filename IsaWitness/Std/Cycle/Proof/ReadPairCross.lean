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
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option maxHeartbeats 1600000
public section

theorem readPair_inner {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {post : BitVec (n * 8) → State → Prop}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (raw : (∃ v t, Mem_read__2 va n acc true false s = .ok v t ∧ post v t) ∨
      ∃ t, Mem_read__2 va n acc true false s = .error (.User (.Error_ExceptionTaken ())) t ∧
        CycleEpilogueReady t ∧ projRegs t = projRegs s)
    (frame : ∀ v t, post v t → t.regs = s.regs) : ((∃ v t, Mem_read__1 va n acc true s = .ok v t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_read__1 va n acc true s = .error (.User (.Error_ExceptionTaken ())) t ∧
        CycleEpilogueReady t ∧ projRegs t = projRegs s) := by
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  rcases raw with ⟨v,t,ok,p⟩ | ⟨t,err,z⟩
  · exact .inl ⟨v,t,by simp only [Mem_read__1,sizeOK,ArmFull.assert,PreSail.assert,ite_true,pure_bind,
      Functor.map,EStateM.map,ok,Sail.BitVec.castWidth_eq],frame v t p⟩
  · exact .inr ⟨t,by simp only [Mem_read__1,sizeOK,ArmFull.assert,PreSail.assert,ite_true,pure_bind,
      Functor.map,EStateM.map,err],z⟩

/-- Both ordered and ordinary crossing reads carry the actual walk updates
to each subsequent lane. On a fault, use the lane's unchanged registers. -/
theorem readPair_cross {x s : State} (h : ExecW x s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (data : DataLoadAcc acc)
    (memory : MemPremises s)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (misaligned : IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = false) (crosses : ¬ inQuantity16 va n)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      WalkUpdated c acc va n s.mem t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) :
    ((∃ v t, Mem_read__1 va n acc true s = .ok v t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_read__1 va n acc true s = .error (.User (.Error_ExceptionTaken ())) t ∧
        CycleEpilogueReady t ∧ projRegs t = projRegs s) := by
  have nf : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with e | e <;> rw [e] <;> rfl
  refine readPair_inner (post := fun _ t => t.regs = s.regs ∧ CrossingReadMemory s c acc va n t.mem ∧ WalkUpdated c acc va n s.mem t.mem) (.inr width) (memRead2_byteCross_of_guard_state scope data memory
    guard width true misaligned crosses noHalves
    (fun t => CrossingReadMemory s c acc va n t.mem ∧ WalkUpdated c acc va n s.mem t.mem)
    ⟨⟨fun _ _ => rfl,fun _ => id⟩,.refl⟩
    (fun a b fr st => by rw [fr.2.1]; exact st)
    (fun _ _ st => st) ?_) (fun _ _ st => st.1)
  intro i hi flag t regs st
  obtain ⟨stable,walked⟩ := st
  have current := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
  have currentMem : MemPremises t :=
    ⟨by rw [regs]; exact memory.lse2, by rw [regs]; exact memory.noMTE2,
      (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
  have quantity : inQuantity16 (va + BitVec.ofNat 64 i) 1 :=
    inQuantity16_of_aligned (.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
  have chunk : NormalOrTakenWith (fun y => CycleEpilogueReady y ∧ projRegs y = projRegs s)
      (AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc flag) t
      (ReadPost t (translate c (memOf t) (accessOf acc flag) (va + BitVec.ofNat 64 i)) c.ee 1) := by
    cases ord : (acc.acqsc || acc.acqpc || acc.relsc)
    · exact memSingleRead_dataChunk_normal_or_fault_with_terminal current (.inl rfl) data flag
        quantity currentMem (by simp [ord]) (backing i hi flag t regs stable walked)
        (abort_projection_terminal h nf t regs)
    · rcases orderedReadChunk_normal_or_fault_with_terminal current data currentMem flag quantity
        (.inl rfl) ord (backing i hi flag t regs stable walked)
        (fun u eq => abort_projection_terminal h nf u (eq.trans regs)) with ⟨v,u,ok,post⟩ | ⟨u,err,p⟩
      · exact .inl ⟨v,u,by simp only [AArch64_MemSingle_read,Functor.map,EStateM.map,ok,Sail.BitVec.castWidth_eq],post⟩
      · exact .inr ⟨u,by simp only [AArch64_MemSingle_read,Functor.map,EStateM.map,err],p⟩
  rcases chunk with ⟨v,u,ok,post⟩ | fault
  · obtain ⟨same,reads,preserves⟩ := readDataPost_scopeFrame data.data post
    refine .inl ⟨v,u,ok,same.trans regs,⟨?_,?_⟩,?_⟩
    · exact fun j hj => (reads _ _).trans (stable.1 j hj)
    · exact fun a ha => preserves a (stable.2 a ha)
    · obtain ⟨alt,memAlt,_,_,_,_,_,_,memEq,_⟩ := post
      rw [memEq]
      exact .step flag i hi memAlt walked
  · exact .inr fault

end
end IsaWitness.Std.Translate.Proof
