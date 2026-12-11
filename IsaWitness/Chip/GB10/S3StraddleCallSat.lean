/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.S3StraddleSat
public import IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs
public import IsaWitness.Std.Cycle.Proof.S3StraddleCall
import all IsaWitness.Chip.GB10.S3StraddleSat
import all IsaWitness.Chip.GB10.S3GapReadArgsSat
import all IsaWitness.Chip.GB10.S3AtomicCallSat
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3GapStoreArgs
import all IsaWitness.Std.Cycle.Proof.S3MemPremises

/-!
# Satisfiability of the straddle call obligations and premise producers (plan item 3.6)

On GB10's mapped witness (`Mapped.st false`), for 8-byte accesses straddling VA bit 55:
* a plain read, an ordered (acquire) read, a plain `.readP`, a plain store, an ordered (release) store and a GPR pair
  store not aligned to its half meet every hypothesis of their straddle closers (`S3StraddleCall`,
  `S3StraddleReadOrd`, `S3StraddleStoreOrd`, `S3StraddleStore`), and the closers' conclusions hold;
* the premise producers without `NoVaRangeStraddle` (`S3GapStraddleArgs`) give each premise there, and the premise
  consumers (`S3PartTaken`) close the call from it.
-/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Chip.GB10.S3AtomicCallSat IsaWitness.Chip.GB10.CycleL2Sat IsaWitness.Chip.GB10.S3GapReadArgsSat
open IsaWitness.Chip.GB10.S3StraddleSat

namespace IsaWitness.Chip.GB10.S3StraddleCallSat
set_option autoImplicit false

/-- A plain (`r = false`) or release (`r = true`) GPR store descriptor of the witness. -/
private noncomputable def wrAcc (r : Bool) : AccessDescriptor :=
  { witAcc with read := false, atomicop := false, relsc := r }

set_option maxRecDepth 100000 in
private theorem wrAcc_writeQ (r : Bool) : WriteQ 8 (wrAcc r) := by
  have hS := witAcc_inScope
  exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hS.el0, hS.nonsecure, Or.inl rfl, hS.plain.1, hS.plain.2.1,
    hS.plain.2.2.1, hS.plain.2.2.2.1, hS.plain.2.2.2.2.1, hS.plain.2.2.2.2.2, rfl, rfl, rfl, rfl, fun _ => rfl,
    fun _ => rfl⟩

set_option maxRecDepth 100000 in
private theorem wrAcc_writePQ : WritePQ 8 (wrAcc false) true := by
  have hS := witAcc_inScope
  exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hS.el0, hS.nonsecure, Or.inl rfl, hS.plain.1, hS.plain.2.1,
    hS.plain.2.2.1, hS.plain.2.2.2.1, hS.plain.2.2.2.2.1, hS.plain.2.2.2.2.2, rfl, rfl, rfl, rfl, fun _ => rfl,
    fun _ => Or.inl rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun h => (Bool.false_ne_true h).elim, rfl⟩

/-- The plain `.readP` (pair = false) view of the witness's plain GPR read. -/
private theorem rd_readPQ : ReadPQ witSt 8 (rdAcc false false .AccessType_GPR) false := by
  obtain ⟨hW, hTy, hWr, hRd, hAt, hRcw, hEl, hSs, hTx, hNf, hFf, hLs, hTa, hA32, -⟩ := gprQ8 false false
  exact ⟨hW, fun h => (Bool.false_ne_true h).elim, ⟨hTy, hWr, hRd, ⟨rfl, hAt, hRcw⟩⟩, hEl, hSs, hTx, hNf, hFf, hLs,
    hTa, hA32⟩

public section

/-- A pair store address not aligned to its 4-byte half, straddling VA bit 55. -/
abbrev vaP : BitVec 64 := 0x007FFFFFFFFFFFFD#64

theorem vaP_straddles : ¬ NoVaRangeStraddle vaP 8 := by unfold NoVaRangeStraddle; decide

theorem vaP_crosses : ¬ inQuantity16 vaP 8 := fun h => by
  have := inQuantity16_toNat h (by decide) (by decide)
  simp at this


set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **Reads.** At `vaS` on the witness: the plain read's premise comes from `memReadPremise_of_readQ_any`, its
straddle disjunct holds, and `memRead_runOK2_of_premise` / `memRead_straddle_runOK2` close the call; the ordered read
meets `memRead_ordered_lane0_runOK2`; the plain `.readP` meets `memReadP_straddle_runOK2` and
`memReadPPremise_of_readPQ_any`. -/
theorem gb10_straddle_reads_sat :
    ∃ (W : Footprint) (sX u : State) (acc acco : AccessDescriptor) (c c' : Translate.Cfg),
      ExecInvW W sX u ∧ ¬ NoVaRangeStraddle vaS 8 ∧ ReadQ u 8 acc ∧ ReadQ u 8 acco ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = false ∧ (acco.acqsc || acco.acqpc || acco.relsc) = true ∧
      Translate.InScope u vaS acc c ∧
      Translate.InScope u vaS acco c' ∧
      MemReadPremise u vaS 8 acc ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_read vaS 8 acc u) ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read vaS 8 acco u) ∧
      MemReadPPremise u vaS 8 acc false ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX)
        (Mem_read__1 vaS 8 acc false u) := by
  have hI := witSt_execInvW
  have hB : DataMemoryBacked witSt := Mapped.dataBacked
  have hM : MemPremises witSt := Mapped.memPremises
  have hk : EL0E0pd1 witSt.regs := hI.1.1.2.2.1.e0pd1
  have hMu := memPremises_of_execInvW hB hI hM
  obtain ⟨c, hSc⟩ := readQ_scope hB hI (gprQ8 false false) vaS
  obtain ⟨c', hSc'⟩ := readQ_scope hB hI (gprQ8 false true) vaS
  have hF : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf (rdAcc false false .AccessType_GPR) aligned)
      vaS).alts, ∃ kind level, alt.outcome = .fault kind level :=
    fun m _ => S3StraddleBlocked.straddle_faults hSc.cfg (by decide) vaS_straddles hk m _
  have hF' : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c' m (accessOf (rdAcc false true .AccessType_GPR) aligned)
      vaS).alts, ∃ kind level, alt.outcome = .fault kind level :=
    fun m _ => S3StraddleBlocked.straddle_faults hSc'.cfg (by decide) vaS_straddles hk m _
  obtain ⟨hW, hTy, hWr, hRd, hAt, hRcw, -⟩ := gprQ8 false false
  have hD : DataLoadAcc (rdAcc false false .AccessType_GPR) := ⟨hTy, hWr, hRd, ⟨rfl, hAt, hRcw⟩⟩
  obtain ⟨-, hTy', hWr', hRd', hAt', hRcw', -⟩ := gprQ8 false true
  have hD' : DataLoadAcc (rdAcc false true .AccessType_GPR) := ⟨hTy', hWr', hRd', ⟨rfl, hAt', hRcw'⟩⟩
  have hP : MemReadPremise witSt vaS 8 (rdAcc false false .AccessType_GPR) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hSc, hF, rfl, hD, hMu, hW, vaS_crosses⟩)))))
  have hMis : IsAligned__1 vaS (if false then Int.toNatChecked (((8 : Nat) : Int).ediv 2) else ((8 : Nat) : Int))
      = false := by
    simpa only [Bool.false_eq_true, ite_false] using misaligned_of_cross hW vaS_crosses
  exact ⟨[], witSt, witSt, _, _, c, c', hI, vaS_straddles, gprQ8 false false, gprQ8 false true, rfl, rfl, hSc, hSc',
    memReadPremise_of_readQ_any hB hM hI (gprQ8 false false),
    memRead_runOK2_of_premise S3StraddleSat.witFp witSt_nRW hI hP,
    S3StraddleReadOrd.memRead_ordered_lane0_runOK2 S3StraddleSat.witFp witSt_nRW hI hSc' hF' rfl hD' rfl hW hMu vaS_crosses,
    memReadPPremise_of_readPQ_any hB hM hI rd_readPQ,
    S3StraddleCall.memReadP_straddle_runOK2 S3StraddleSat.witFp witSt_nRW hI hSc hF rfl hD hMu rfl
      (width_of_cross hW vaS_crosses) hMis vaS_crosses⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **Stores.** At `vaS` on the witness: the plain and the release store meet `memWrite_straddle_runOK2` (and the
store closers `memSet_lane0_runOK2` / `memSet_ordered_lane0_runOK2` it dispatches to); the plain store's premise comes
from `memWritePremise_of_writeQ_any` and `memWrite_runOK2_of_premise` closes it. At `vaP` the GPR pair store meets
`memWriteP_straddle_runOK2` and `memWritePPremise_of_writePQ_any`. -/
theorem gb10_straddle_stores_sat :
    ∃ (W : Footprint) (sX u : State) (acc acco : AccessDescriptor) (c c' cp : Translate.Cfg),
      ExecInvW W sX u ∧ ¬ NoVaRangeStraddle vaS 8 ∧ ¬ NoVaRangeStraddle vaP 8 ∧
      WriteQ 8 acc ∧ WriteQ 8 acco ∧ (acco.acqsc || acco.acqpc || acco.relsc) = true ∧ WritePQ 8 acc true ∧
      Translate.InScope u vaS acc c ∧ Translate.InScope u vaS acco c' ∧
      Translate.InScope u vaP acc cp ∧
      ∀ v : BitVec (8 * 8),
        MemWritePremise u vaS 8 acc v ∧
        RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set vaS 8 acc v u) ∧
        RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set vaS 8 acc v u) ∧
        RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set vaS 8 acco v u) ∧
        MemWritePPremise u vaP 8 acc true v ∧
        RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__1 vaP 8 acc true v u) := by
  have hI := witSt_execInvW
  have hB : DataMemoryBacked witSt := Mapped.dataBacked
  have hM : MemPremises witSt := Mapped.memPremises
  have hk : EL0E0pd1 witSt.regs := hI.1.1.2.2.1.e0pd1
  have hMu := memPremises_of_execInvW hB hI hM
  obtain ⟨c, hSc⟩ := writeQ_scope hB hI (wrAcc_writeQ false) vaS
  obtain ⟨c', hSc'⟩ := writeQ_scope hB hI (wrAcc_writeQ true) vaS
  obtain ⟨cp, hScp⟩ := writePQ_scope hB hI wrAcc_writePQ vaP
  have hF : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c m (accessOf (wrAcc false) aligned) vaS).alts,
      ∃ kind level, alt.outcome = .fault kind level :=
    fun m _ => S3StraddleBlocked.straddle_faults hSc.cfg (by decide) vaS_straddles hk m _
  have hF' : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate c' m (accessOf (wrAcc true) aligned) vaS).alts,
      ∃ kind level, alt.outcome = .fault kind level :=
    fun m _ => S3StraddleBlocked.straddle_faults hSc'.cfg (by decide) vaS_straddles hk m _
  have hFp : ∀ (m : PhysMem) aligned, ∀ alt ∈ (translate cp m (accessOf (wrAcc false) aligned) vaP).alts,
      ∃ kind level, alt.outcome = .fault kind level :=
    fun m _ => S3StraddleBlocked.straddle_faults hScp.cfg (by decide) vaP_straddles hk m _
  have hGpr : (wrAcc false).acctype = .AccessType_GPR ∨ (wrAcc false).acctype = .AccessType_ASIMD := Or.inl rfl
  have hGpr' : (wrAcc true).acctype = .AccessType_GPR ∨ (wrAcc true).acctype = .AccessType_ASIMD := Or.inl rfl
  have hL := bigEndian_false_of_execInvW hB hI _ (wNotNV2 hGpr)
  have hL' := bigEndian_false_of_execInvW hB hI _ (wNotNV2 hGpr')
  have hW8 : (8 : Nat) = 1 ∨ (8 : Nat) = 2 ∨ (8 : Nat) = 4 ∨ (8 : Nat) = 8 ∨ (8 : Nat) = 16 :=
    Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hSt : StoreAcc (wrAcc false) := ⟨hGpr, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hAl : isAligned vaP (8 / 2) = false := by decide
  have hMisP : IsAligned__1 vaP (if true then Int.toNatChecked (((8 : Nat) : Int).ediv 2) else ((8 : Nat) : Int))
      = false := isAligned1_false vaP 4 (by decide) hAl
  refine ⟨[], witSt, witSt, wrAcc false, wrAcc true, c, c', cp, hI, vaS_straddles, vaP_straddles,
    wrAcc_writeQ false, wrAcc_writeQ true, rfl, wrAcc_writePQ, hSc, hSc', hScp, fun v => ⟨memWritePremise_of_writeQ_any S3StraddleSat.witFp witSt_nRW hB hM hI v
      (wrAcc_writeQ false), ?_, ?_, ?_, memWritePPremise_of_writePQ_any S3StraddleSat.witFp witSt_nRW hB hM hI v wrAcc_writePQ,
      S3StraddleCall.memWriteP_straddle_runOK2 S3StraddleSat.witFp witSt_nRW hI hScp hFp hSt hMu rfl (Or.inr (Or.inr (Or.inl rfl)))
        hMisP vaP_crosses (bigEndian_false_of_execInvW hB hI _ (wNotNV2 hGpr)) v⟩⟩
  · exact memWrite_runOK2_of_premise S3StraddleSat.witFp witSt_nRW hB hI
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hSc, hF, hGpr, rfl, rfl, rfl, rfl, rfl, rfl, hMu, hW8, hL,
        vaS_crosses⟩)))))
  · exact S3StraddleStore.memSet_lane0_runOK2 S3StraddleSat.witFp witSt_nRW hI hSc hF hSt hMu rfl v (Or.inr (Or.inr (Or.inl rfl)))
      (misaligned_of_cross hW8 vaS_crosses) vaS_crosses hL
  · exact S3StraddleStoreOrd.memSet_ordered_lane0_runOK2 S3StraddleSat.witFp witSt_nRW hI hSc' hF' hGpr' rfl rfl rfl rfl hMu v hW8
      rfl hL' vaS_crosses

end

end IsaWitness.Chip.GB10.S3StraddleCallSat
