module
public import IsaWitness.Std.Cycle.Proof.S3StraddleReadOrd
public import IsaWitness.Std.Cycle.Proof.S3StraddleStoreOrd
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory

/-! # Straddle call obligations by disjunct (plan item 3.6)

One closer per straddle disjunct of `MemReadPremise`, `MemReadPPremise`, `MemWritePremise` and `MemWritePPremise`
(`S3MemPremises`): a data access crossing a 16-byte quantity whose first byte's walk only faults takes the data abort
(or, ordered, the ordered alignment fault) into `ReadAbortDone W sX`. Plain and ordered accesses are split here. -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof.S3StraddleCall
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- `MemReadPremise`'s straddle disjunct: `Mem_read`, plain or ordered. -/
theorem memRead_straddle_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (data : Mem.Store.DataLoadAcc acc) (memory : Mem.Store.MemPremises u)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (crosses : ¬ Mem.Store.inQuantity16 va n) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u) := by
  cases ordered : (acc.acqsc || acc.acqpc || acc.relsc)
  · obtain ⟨nonByte, misaligned⟩ := Translate.Proof.orderedCross_width width crosses
    exact S3StraddleRead.memRead_lane0_runOK2 hW ha64 h scope faults noHalves data memory ordered nonByte misaligned
      crosses
  · exact S3StraddleReadOrd.memRead_ordered_lane0_runOK2 hW ha64 h scope faults noHalves data ordered width memory
      crosses

/-- `MemReadPPremise`'s straddle disjunct: `Mem_read__1`, plain, single or pair byte-crossing. -/
theorem memReadP_straddle_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {pair : Bool} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (data : Mem.Store.DataLoadAcc acc) (memory : Mem.Store.MemPremises u)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ Mem.Store.inQuantity16 va n) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va n acc pair u) :=
  S3StraddleRead.memReadP_lane0_runOK2 hW ha64 h scope faults noHalves data memory notOrdered width pair misaligned
    crosses

/-- `MemWritePremise`'s straddle disjunct: `Mem_set`, plain or ordered. -/
theorem memWrite_straddle_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (exclusive : acc.exclusive = false) (atomic : acc.atomicop = false) (noRcw : acc.rcw = false)
    (isWrite : acc.write = true) (notRead : acc.read = false) (memory : Mem.Store.MemPremises u)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (crosses : ¬ Mem.Store.inQuantity16 va n) (value : BitVec (n * 8)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set va n acc value u) := by
  cases ordered : (acc.acqsc || acc.acqpc || acc.relsc)
  · obtain ⟨nonByte, misaligned⟩ := Translate.Proof.orderedCross_width width crosses
    have plain := ordered
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at plain
    obtain ⟨⟨hAq, hAp⟩, hRl⟩ := plain
    exact S3StraddleStore.memSet_lane0_runOK2 hW ha64 h scope faults
      ⟨data, isWrite, notRead, ⟨exclusive, atomic, hAq, hAp, hRl, noRcw⟩⟩ memory noHalves value nonByte misaligned
      crosses little
  · exact S3StraddleStoreOrd.memSet_ordered_lane0_runOK2 hW ha64 h scope faults data noHalves exclusive atomic noRcw
      memory value width ordered little crosses

/-- `MemWritePPremise`'s straddle disjunct: `Mem_set__1` at pair = true, byte-crossing. -/
theorem memWriteP_straddle_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (faults : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (store : Mem.Store.StoreAcc acc) (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (misaligned : IsAligned__1 va (if true then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ Mem.Store.inQuantity16 va n) (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (value : BitVec (n * 8)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__1 va n acc true value u) := by
  unfold Mem_set__1
  exact S3StraddleStore.memSet2_lane0_runOK2 hW ha64 h scope faults store memory noHalves _ width true misaligned
    crosses little

end

end IsaWitness.Std.Cycle.Proof.S3StraddleCall
