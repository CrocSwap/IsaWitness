/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadPOrdered
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
public import IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs
public import IsaWitness.Chip.GB10.S3StraddleCallSat
public import IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3StraddleCallSat
import all IsaWitness.Chip.GB10.S3StraddleSat
import all IsaWitness.Chip.GB10.S3GapReadArgsSat
import all IsaWitness.Chip.GB10.S3AtomicCallSat
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3MemPremises

/-!
# Satisfiability of the ordered `.readP` call obligations (plan item 3.7)

On GB10's witnesses, for an acquire GPR pair read (`LDAXP`-style descriptor, `pair = true`):
* in one 16-byte quantity: VA 0 of the mapped state of `S3ReadTagFreeOkSat`, whose walks succeed, meets every
  hypothesis of `memReadP_orderedData_runOK2V` (`OrderedPHypsV`), and the call obligation holds;
* straddling VA bit 55 at `vaP` (not aligned to its 4-byte half): the hypotheses of `memReadP_ordered_lane0_runOK2`
  hold, the producer `memReadPPremise_of_readPQ_any` gives `MemReadPPremise` and the consumer
  `memReadP_runOK2_of_premise` closes the call;
* `memRead1_false_eq` at width 8.
-/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Chip.GB10.S3ReadPOrderedSat
set_option autoImplicit false

open IsaWitness.Chip.GB10.S3AtomicCallSat IsaWitness.Chip.GB10.CycleL2Sat IsaWitness.Chip.GB10.S3GapReadArgsSat
  IsaWitness.Chip.GB10.S3StraddleSat IsaWitness.Chip.GB10.S3StraddleCallSat in
/-- The acquire `.readP` pair view of the witness's acquire GPR read. -/
private theorem rdo_readPQ : ReadPQ witSt 8 (rdAcc false true .AccessType_GPR) true := by
  obtain ⟨hW, hTy, hWr, hRd, hAt, hRcw, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32, -⟩ := gprQ8 false true
  exact ⟨hW, fun _ => Or.inl rfl, ⟨hTy, hWr, hRd, ⟨rfl, hAt, hRcw⟩⟩, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32⟩

public section

/-- `memRead1_false_eq` at width 8. -/
theorem memRead1_false_eq_sat : ∃ (va : BitVec 64) (acc : AccessDescriptor),
    Mem_read__1 va 8 acc false = Mem_read va 8 acc :=
  ⟨0#64, default, memRead1_false_eq _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

/-- The full hypothesis set of `memReadP_orderedData_runOK2V`. -/
def OrderedPHypsV (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (c : Translate.Cfg) (pair : Bool) : Prop :=
  WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ Translate.InScope u va acc c ∧
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
    DataLoadAcc acc ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ MemPremises u ∧
    runVal (BigEndian acc.acctype) u = some false ∧
    (¬ inQuantity16 va n → IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false) ∧
    (inQuantity16 va n →
      ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)))) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
            ReadBacked n pa {u with mem := applyUpdate c.ee u.mem alt.update}) ∧
    (¬ inQuantity16 va n → ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c) ∧
    (¬ inQuantity16 va n → ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.WalkUpdated c acc va n u.mem t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update})

/-- Inside one quantity the crossing hypotheses are vacuous. -/
theorem orderedPHypsV_of_quantity {W : Footprint} {sX u : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} {pair : Bool} (hW : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (hI : ExecInvW W sX u) (hs : Translate.InScope u va acc c)
    (hh : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (hd : DataLoadAcc acc)
    (ho : (acc.acqsc || acc.acqpc || acc.relsc) = true) (hw : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hm : MemPremises u) (hl : runVal (BigEndian acc.acctype) u = some false) (hq : inQuantity16 va n)
    (whole : ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)))) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {u with mem := applyUpdate c.ee u.mem alt.update}) :
    OrderedPHypsV W sX u va n acc c pair :=
  ⟨hW, ha, hI, hs, hh, hd, ho, hw, hm, hl, fun h => absurd hq h, fun _ => whole, fun h => absurd hq h,
    fun h => absurd hq h⟩

/-- `OrderedPHypsV` gives the call obligation. -/
theorem runOK2_of_orderedPHypsV {W : Footprint} {sX u : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} {pair : Bool} (H : OrderedPHypsV W sX u va n acc c pair) :
    OrderedPHypsV W sX u va n acc c pair ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va n acc pair u) := by
  refine ⟨H, ?_⟩
  obtain ⟨hW, ha, hI, hs, hh, hd, ho, hw, hm, hl, hmis, hwh, hla, hby⟩ := H
  exact memReadP_orderedData_runOK2V hW ha hI pair hs hh hd ho hw hm hl hmis hwh hla hby

open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3ReadTagFreeOkSat in
set_option maxRecDepth 100000 in
/-- **In one quantity**: the acquire GPR pair read of VA 0 (8 bytes) on the mapped state meets every hypothesis of
`memReadP_orderedData_runOK2V`, and the call obligation holds. -/
theorem gb10_readP_ordered_quantity_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      OrderedPHypsV W sX u va n acc c true ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va n acc true u) := by
  have hw : (8 = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have noH : ((rd .AccessType_GPR true false).acctype == .AccessType_ASIMD && 8 == 16 && IsAligned__1 0#64 8) =
      false := rfl
  have ord : ((rd .AccessType_GPR true false).acqsc || (rd .AccessType_GPR true false).acqpc ||
      (rd .AccessType_GPR true false).relsc) = true := by decide +kernel
  have H : OrderedPHypsV [] s1 s1 0#64 8 (rd .AccessType_GPR true false) c1 true :=
    orderedPHypsV_of_quantity witFp s1_nRW s1_inv (scope .AccessType_GPR true false (.inl rfl)) noH
      (rdData .AccessType_GPR true (.inl rfl)) ord hw MappedRW.memPremises
      (rdLittle .AccessType_GPR true false (.inl rfl)) (q0 8 hw)
      (backedRam .AccessType_GPR true false _ (.inl rfl) 8 (by decide))
  exact ⟨[], s1, s1, 0#64, 8, rd .AccessType_GPR true false, c1, runOK2_of_orderedPHypsV H⟩

open IsaWitness.Chip.GB10.S3AtomicCallSat IsaWitness.Chip.GB10.CycleL2Sat IsaWitness.Chip.GB10.S3GapReadArgsSat
  IsaWitness.Chip.GB10.S3StraddleSat IsaWitness.Chip.GB10.S3StraddleCallSat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **Straddling VA bit 55**: the acquire GPR pair read at `vaP` meets every hypothesis of
`memReadP_ordered_lane0_runOK2`; `memReadPPremise_of_readPQ_any` gives its premise and `memReadP_runOK2_of_premise`
closes the call. -/
theorem gb10_readP_ordered_straddle_sat :
    ∃ (W : Footprint) (sX u : State) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ ¬ NoVaRangeStraddle vaP 8 ∧
      ReadPQ u 8 acc true ∧ Translate.InScope u vaP acc c ∧
      (∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf acc aligned) vaP).alts,
        ∃ kind level, alt.outcome = .fault kind level) ∧
      (acc.acctype == .AccessType_ASIMD && 8 == 16 && IsAligned__1 vaP 8) = false ∧
      DataLoadAcc acc ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true ∧ MemPremises u ∧
      IsAligned__1 vaP (if true then Int.toNatChecked (((8 : Nat) : Int).ediv 2) else ((8 : Nat) : Int)) = false ∧
      ¬ inQuantity16 vaP 8 ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 vaP 8 acc true u) ∧
      MemReadPPremise u vaP 8 acc true ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_read__1 vaP 8 acc true u) := by
  have hI := witSt_execInvW
  have hB : DataMemoryBacked witSt := Mapped.dataBacked
  have hM : MemPremises witSt := Mapped.memPremises
  have hk : EL0E0pd1 witSt.regs := hI.1.1.2.2.1.e0pd1
  have hMu := memPremises_of_execInvW hB hI hM
  obtain ⟨hW, hTy, hWr, hRd, hAt, hRcw, -⟩ := gprQ8 false true
  have hD : DataLoadAcc (rdAcc false true .AccessType_GPR) := ⟨hTy, hWr, hRd, ⟨rfl, hAt, hRcw⟩⟩
  obtain ⟨c, hSc⟩ := readQ_scope hB hI (gprQ8 false true) vaP
  have hF : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf (rdAcc false true .AccessType_GPR) aligned)
      vaP).alts, ∃ kind level, alt.outcome = .fault kind level :=
    fun m _ => S3StraddleBlocked.straddle_faults hSc.cfg (by decide) vaP_straddles hk m _
  have hMis : IsAligned__1 vaP (if true then Int.toNatChecked (((8 : Nat) : Int).ediv 2) else ((8 : Nat) : Int))
      = false := by
    simp only [ite_true]
    exact (readAlignment_eq vaP (n := 4) (by simp)).trans (by decide)
  have hP := memReadPPremise_of_readPQ_any (va := vaP) hB hM hI rdo_readPQ
  exact ⟨[], witSt, witSt, _, c, S3StraddleSat.witFp, witSt_nRW, hI, vaP_straddles, rdo_readPQ, hSc, hF, rfl, hD,
    rfl, hMu, hMis, vaP_crosses,
    memReadP_ordered_lane0_runOK2 S3StraddleSat.witFp witSt_nRW hI true hSc hF rfl hD rfl hW hMu hMis vaP_crosses,
    hP, memReadP_runOK2_of_premise S3StraddleSat.witFp witSt_nRW hI hP⟩

end

end IsaWitness.Chip.GB10.S3ReadPOrderedSat
