/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.ReadFrameEC
public import IsaWitness.Std.Cycle.Proof.DataAbortEC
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
public import IsaWitness.Std.Cycle.Proof.ReadECBase
public import IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedData
import all IsaWitness.Std.Cycle.Proof.S3StraddleRead
import all IsaWitness.Std.Cycle.Proof.S3GapReadSimdMid
import all IsaWitness.Std.Cycle.Proof.S3ReadSimd
public import IsaWitness.Std.Cycle.Proof.ReadECCross
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option maxHeartbeats 1600000
public section

theorem readGate_ec {x s : State} (h : ExecW x s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    ReadFrameEC s va n acc ∨ ∀ t, Frame s t →
      Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
        t (fun b u => b = false ∧ Frame t u) := by
  cases ord : (acc.acqsc || acc.acqpc || acc.relsc)
  · exact .inr (readAlignmentGuard_of_unordered scope data memory ord)
  have ng : (acc.acctype == .AccessType_GCS) = false := by
    rcases data.data with k | k <;> rw [k] <;> rfl
  have gate t (fr : Frame s t) := ordAlignmentD_run (n := n) c scope fr
    memory ng data.plain.1 data.plain.2.1 data.plain.2.2 ord
    (by rcases width with rfl | rfl | rfl | rfl | rfl <;> decide)
  cases fault : orderedAlignmentFault s va n
  · exact .inr fun t fr => by simpa only [fault] using gate t fr
  · have nf : (acc.acctype == .AccessType_IFETCH) = false := by
      rcases data.data with k | k <;> rw [k] <;> rfl
    exact .inl (.inr (readAlign_ec h nf width
      (fun t fr => by simpa only [Bool.false_eq_true,ite_false,fault] using gate t fr) scope.plain.2.2.2.1))

theorem readStraddle_ec {x s : State} (h : ExecW x s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (data : DataLoadAcc acc) (memory : MemPremises s)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (crosses : ¬ inQuantity16 va n) :
    ReadFrameEC s va n acc := by
  rcases readGate_ec h scope data memory width with ok | good
  · exact ok
  obtain ⟨nonByte, misaligned⟩ := orderedCross_width width crosses
  refine readEC_of_inner (post := fun _ _ => False) width (memRead2_lane0Fault scope data memory
    (fun t fr => by simpa only [misaligned,Bool.not_false,ite_true] using good t fr)
    nonByte false misaligned crosses noHalves (fun t => t.mem = s.mem) rfl
    (fun _ _ fr hm => fr.2.1.trans hm) ?_) (fun _ _ z => z.elim)
  intro aligned t regs hm
  have current := inScope_same_regs_mem scope regs hm
  have quantity : inQuantity16 va 1 := inQuantity16_of_aligned (Or.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
  have nf : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with k | k <;> rw [k] <;> rfl
  obtain ⟨z,err,p⟩ := memSingleRead_fault_taken_with_terminal
    (fun y => ((Release.Boundary.entryEsr y).toNat >>> 26) % 64 = 0x24) t va 1 acc aligned false
    (.inl rfl) quantity (regs.symm ▸ memory.lse2) (regs.symm ▸ memory.noMTE2)
    (translateData_fault_taken_with_terminal current data.data aligned (faults _ aligned)
      (abort_ec_terminal h nf t regs))
  exact ⟨z,by simp only [AArch64_MemSingle_read,Functor.map,EStateM.map,err],p⟩

end
end IsaWitness.Std.Translate.Proof
