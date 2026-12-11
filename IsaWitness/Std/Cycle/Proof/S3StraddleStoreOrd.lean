module
public import IsaWitness.Std.Cycle.Proof.S3StraddleStore
public import IsaWitness.Std.Cycle.Proof.S3StoreOrderedData
import all IsaWitness.Std.Cycle.Proof.S3StraddleStore
import all IsaWitness.Std.Cycle.Proof.S3StoreOrderedData
import all IsaWitness.Std.Cycle.Proof.S3StoreOrdered
import all IsaWitness.Std.Cycle.Proof.S3StoreOrderedCross
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCross
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedData
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryStoreTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-! # Straddling ordered stores: the first byte faults (plan item 3.6)

An ordered (release) data store crossing a 16-byte quantity either takes the ordered alignment fault or runs byte by
byte, lowest address first (`S3StoreOrderedData`). When the first byte's walk can only fault, the byte loop takes the
data abort there; nothing is assumed about the other bytes' configurations. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

/-- The ordered crossing byte loop under a given guard, its first byte's walk only faulting. -/
private theorem orderedStoreLane0 {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (memory : MemPremises s)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u)) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_set__2 va n acc false false value) s
      (fun _ _ => False) := by
  have aligned : isAligned va n = false := by
    cases check : isAligned va n
    · rfl
    · exact False.elim (crosses (inQuantity16_of_aligned (.inr width) check))
  have misaligned := isAligned1_false va n (.inr width) aligned
  have endian : BigEndian acc.acctype = BigEndian .AccessType_GPR := by
    rcases data with k | k <;> rw [k]
    rfl
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data with k | k <;> rw [k] <;> rfl
  refine memSet2_lane0Fault (terminal := Cycle.Proof.ReadAbortDone W sX) scope endian memory guard noHalves value
    width false misaligned crosses little
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ t.mem = s.mem) ⟨h, rfl⟩
    (fun a b fr st => ⟨Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 st.1, fr.2.1.trans st.2⟩) ?_
  intro flag byte t regs ⟨hT, hm⟩
  have hmem : memOf t = memOf s := by unfold memOf; rw [hm]
  have current : InScope t va acc c := inScope_transport scope regs (by rw [hmem]) (fun x hx => by rw [hm]; exact hx)
  have quantity : inQuantity16 va 1 := inQuantity16_of (by omega) (by omega)
  exact memSingleSet_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX) t va 1 acc flag false byte
    (.inl rfl) quantity (by rw [regs]; exact memory.lse2) (by rw [regs]; exact memory.noMTE2)
    (translateData_fault_taken_mem current data flag (faults _ flag)
      (Cycle.Proof.readAbort_entry hW ha64 hT flag current notIfetch))

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof.S3StraddleStoreOrd
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **Straddle store call obligation, ordered.** An ordered data store crossing a 16-byte quantity whose first byte's
walk only faults takes the ordered alignment fault or the data abort at its first byte, into `ReadAbortDone W sX`. -/
theorem memSet_ordered_lane0_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (exclusive : acc.exclusive = false) (atomic : acc.atomicop = false) (noRcw : acc.rcw = false)
    (memory : Mem.Store.MemPremises u) (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (crosses : ¬ Mem.Store.inQuantity16 va n) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set va n acc value u) := by
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data with k | k <;> rw [k] <;> rfl
  have notGcs : (acc.acctype == .AccessType_GCS) = false := by
    rcases data with k | k <;> rw [k] <;> rfl
  have gate t (frame : Translate.Proof.Frame u t) := Translate.Proof.ordAlignmentD_run (n := n) c scope frame memory
    notGcs exclusive atomic noRcw ordered (by rcases width with rfl | rfl | rfl | rfl | rfl <;> decide)
  have raw : Translate.Proof.NormalOrTakenWith (ReadAbortDone W sX) (Mem_set__2 va n acc false false value) u
      (fun _ _ => False) := by
    cases fault : Translate.Proof.orderedAlignmentFault u va n
    · have good t (frame : Translate.Proof.Frame u t) := by simpa only [fault] using gate t frame
      obtain ⟨nonByte, misaligned⟩ := Translate.Proof.orderedCross_width width crosses
      exact Translate.Proof.orderedStoreLane0 hW ha64 h scope faults data noHalves memory value nonByte crosses
        little (fun t frame => by simpa only [misaligned, Bool.not_false, ite_true] using good t frame)
    · exact .inr (Translate.Proof.memSet2_alignmentFault_mem hW ha64 false false value
        (fun t frame => by simpa only [Bool.false_eq_true, ite_false, fault] using gate t frame)
        scope.plain.2.2.2.1 notIfetch h)
  have hrun : Mem_set va n acc value u = Mem_set__2 va n acc false false value u := by
    unfold Mem_set
    simp only [Sail.BitVec.castWidth_eq]
  rw [hrun]
  rcases raw with ⟨_, _, _, hfalse⟩ | ⟨tE, taken, hdone⟩
  · exact hfalse.elim
  · rw [taken]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

end

end IsaWitness.Std.Cycle.Proof.S3StraddleStoreOrd
