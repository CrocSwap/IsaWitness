/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreOrderedCross
public import IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedData
import all IsaWitness.Std.Cycle.Proof.S3StoreOrdered
import all IsaWitness.Std.Cycle.Proof.S3StoreOrderedCross
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCross
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

public import IsaWitness.Std.Cycle.Proof.WriteOrderedChunk
import all IsaWitness.Std.Cycle.Proof.S3StraddleStore
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryStoreTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

public theorem writeFirstFault {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (memory : MemPremises s)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (pair : Bool)
    (mis : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u))
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    ∃ t, Mem_set__2 va n acc pair false value s = .error (.User (.Error_ExceptionTaken ())) t ∧ terminal t := by
  have endian : BigEndian acc.acctype = BigEndian .AccessType_GPR := by
    rcases data with k | k <;> rw [k] <;> rfl
  have raw := memSet2_lane0Fault (terminal := terminal) scope endian memory guard noHalves value
    width pair mis crosses little (fun t => t.mem = s.mem) rfl
    (fun _ _ fr eq => fr.2.1.trans eq) ?_
  case refine_1 =>
    intro flag byte t regs hm
    have current := inScope_same_regs_mem scope regs hm
    have quantity : inQuantity16 va 1 := inQuantity16_of (by omega) (by omega)
    exact memSingleSet_fault_taken_with_terminal terminal t va 1 acc flag false byte
      (.inl rfl) quantity (by rw [regs]; exact memory.lse2) (by rw [regs]; exact memory.noMTE2)
      (translateData_fault_taken_with_terminal current data flag (faults _ flag) (entry t regs))
  rcases raw with ⟨_, _, _, nope⟩ | bad
  · exact nope.elim
  · exact bad

public theorem writeStraddleWith {terminal : State → Prop} {u : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (exclusive : acc.exclusive = false) (atomic : acc.atomicop = false) (noRcw : acc.rcw = false)
    (memory : Mem.Store.MemPremises u) (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (write : acc.write = true) (read : acc.read = false)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (crosses : ¬ Mem.Store.inQuantity16 va n)
    (entry : ∀ t, t.regs = u.regs → DataAbortEntryWith terminal t acc) :
    ∃ t, Mem_set va n acc value u = .error (.User (.Error_ExceptionTaken ())) t ∧ terminal t := by
  unfold Mem_set
  simp only [Sail.BitVec.castWidth_eq]
  obtain ⟨nonByte, mis⟩ := orderedCross_width width crosses
  cases ordered : (acc.acqsc || acc.acqpc || acc.relsc)
  · rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at ordered
    obtain ⟨⟨aq, ap⟩, rl⟩ := ordered
    have st : StoreAcc acc := ⟨data, write, read, exclusive, atomic, aq, ap, rl, noRcw⟩
    exact writeFirstFault scope faults data noHalves memory value nonByte crosses little false mis
      (fun t frame => unalignedFaults_run scope st memory frame.1) entry
  · have ng : (acc.acctype == .AccessType_GCS) = false := by
      rcases data with k | k <;> rw [k] <;> rfl
    have gate t (frame : Frame u t) := ordAlignmentD_run (n := n) c scope frame memory ng exclusive atomic
      noRcw ordered (by omega)
    cases fault : orderedAlignmentFault u va n
    · exact writeFirstFault scope faults data noHalves memory value nonByte crosses little false mis
        (fun t frame => by simpa only [fault, mis, Bool.not_false, ite_true] using gate t frame) entry
    · exact memSet2_alignmentFault_taken_with_terminal false false value
        (fun t frame => by simpa only [Bool.false_eq_true, ite_false, fault] using gate t frame)
        scope.plain.2.2.2.1 entry

end IsaWitness.Std.Translate.Proof
