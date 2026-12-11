module
public import IsaWitness.Std.Cycle.Proof.S3StraddleRead
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedDataValue
import all IsaWitness.Std.Cycle.Proof.S3StraddleRead
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedDataValue
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedData
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
import all IsaWitness.Std.Cycle.Proof.S3ReadCross
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Model.Run

/-! # Straddling ordered reads: the first byte faults (plan item 3.6)

An ordered (acquire) data read crossing a 16-byte quantity either takes the ordered alignment fault or runs byte by
byte, lowest address first (`S3ReadOrderedDataValue`). When the first byte's walk can only fault, the byte loop takes
the data abort there; nothing is assumed about the other bytes' configurations. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.LdstKit
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

/-- The crossing byte loop under a given guard, its first byte's walk only faulting: the data abort at that byte. -/
private theorem memRead2Lane0_guarded {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (data : DataLoadAcc acc)
    (memory : MemPremises s) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (misaligned : IsAligned__1 va (n : Int) = false) (crosses : ¬ inQuantity16 va n)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u)) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc false false) s (fun _ _ => False) := by
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  refine memRead2_lane0Fault (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory guard width false
    (by simpa only [Bool.false_eq_true, ite_false] using misaligned) crosses noHalves
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ t.mem = s.mem) ⟨h, rfl⟩
    (fun a b fr st => ⟨Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 st.1, fr.2.1.trans st.2⟩) ?_
  intro aligned t regs ⟨hT, hm⟩
  have hmem : memOf t = memOf s := by unfold memOf; rw [hm]
  have current : InScope t va acc c := inScope_transport scope regs (by rw [hmem]) (fun x hx => by rw [hm]; exact hx)
  have currentMem : MemPremises t :=
    ⟨by rw [regs]; exact memory.lse2, by rw [regs]; exact memory.noMTE2,
      (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
  have width1 : (1 : Nat) = 1 ∨ (1 : Nat) = 2 ∨ (1 : Nat) = 4 ∨ (1 : Nat) = 8 ∨ (1 : Nat) = 16 := Or.inl rfl
  have quantity : inQuantity16 va 1 := inQuantity16_of_aligned (Or.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
  obtain ⟨final, fault, terminalAt⟩ := memSingleRead_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX)
    t va 1 acc aligned false width1 quantity currentMem.lse2 currentMem.noMTE2
    (translateData_fault_taken_mem current data.data aligned (faults _ aligned)
      (Cycle.Proof.readAbort_entry hW ha64 hT aligned current notIfetch))
  exact ⟨final, by unfold AArch64_MemSingle_read; simp only [Functor.map, EStateM.map, fault], terminalAt⟩

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof.S3StraddleReadOrd
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **Straddle read call obligation, ordered.** An ordered data read crossing a 16-byte quantity whose first byte's
walk only faults takes the ordered alignment fault or the data abort at its first byte, into `ReadAbortDone W sX`. -/
theorem memRead_ordered_lane0_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (dataAcc : Mem.Store.DataLoadAcc acc) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (memory : Mem.Store.MemPremises u)
    (crosses : ¬ Mem.Store.inQuantity16 va n) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u) := by
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases dataAcc.data with k | k <;> rw [k] <;> rfl
  have notGcs : (acc.acctype == .AccessType_GCS) = false := by
    rcases dataAcc.data with k | k <;> rw [k] <;> rfl
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hread : Mem_read va n acc u = (Sail.BitVec.castWidth <$> Mem_read__2 va n acc false false) u := by
    simp only [Mem_read, sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind]
  have gate t (frame : Translate.Proof.Frame u t) := Translate.Proof.ordAlignmentD_run (n := n) c scope frame
    memory notGcs dataAcc.plain.1 dataAcc.plain.2.1 dataAcc.plain.2.2 ordered
    (by rcases width with rfl | rfl | rfl | rfl | rfl <;> decide)
  have taken_ok : ∀ tE, Mem_read va n acc u = .error (.User (.Error_ExceptionTaken ())) tE →
      ReadAbortDone W sX tE →
      RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u) := by
    intro tE hrun hdone
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩
  cases fault : Translate.Proof.orderedAlignmentFault u va n
  · have good t (frame : Translate.Proof.Frame u t) := by simpa only [fault] using gate t frame
    obtain ⟨nonByte, misaligned⟩ := Translate.Proof.orderedCross_width width crosses
    rcases Translate.Proof.memRead2Lane0_guarded hW ha64 h scope faults noHalves dataAcc memory nonByte misaligned
      crosses (fun t frame => by simpa only [misaligned, Bool.not_false, ite_true] using good t frame)
      with ⟨_, _, _, hfalse⟩ | ⟨tE, taken, hdone⟩
    · exact hfalse.elim
    · exact taken_ok tE (by rw [hread]; simp only [Functor.map, EStateM.map, taken]) hdone
  · obtain ⟨tE, taken, hdone⟩ := Translate.Proof.ordMemRead2_alignmentFault_mem hW ha64 false false
      (fun t frame => by simpa only [Bool.false_eq_true, ite_false, fault] using gate t frame)
      scope.plain.2.2.2.1 notIfetch h
    exact taken_ok tE (by rw [hread]; simp only [Functor.map, EStateM.map, taken]) hdone

end

end IsaWitness.Std.Cycle.Proof.S3StraddleReadOrd
