/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.S3AtomicCallSat
public import IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Chip.GB10.S3AtomicCallSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.CycleL2Cfg
import all IsaWitness.Std.Cycle.Proof.S3MemPremises

/-!
# Satisfiability of Gap 4's single-quantity and exclusive discharges on GB10's mapped witness

Every hypothesis of `memReadPremise_inQuantity` (resp. `memReadPremise_exclusive`), including `DataMemoryBacked sX`,
`MemPremises sX`, `ExecInvW` and the read clause `ReadQ`, holds at `Mapped.st false` with an 8-byte plain
(resp. exclusive) GPR read at VA 0, and the conclusion `MemReadPremise` follows there.
-/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Chip.GB10.S3AtomicCallSat IsaWitness.Chip.GB10.CycleL2Sat

namespace IsaWitness.Chip.GB10.S3GapReadArgsSat
set_option autoImplicit false

public section

private noncomputable def rdAcc (x o : Bool) (k : AccessType) : AccessDescriptor :=
  { witAcc with write := false, atomicop := false, exclusive := x, acqpc := o, acctype := k }

set_option maxRecDepth 100000 in
private theorem rdAcc_readQ (x o : Bool) (k : AccessType) (n : Nat) (hn : n = 8 ∨ n = 16)
    (hk : k = .AccessType_GPR ∨ k = .AccessType_ASIMD) (hx : x = true → k = .AccessType_GPR) :
    ReadQ witSt n (rdAcc x o k) := by
  have hS := witAcc_inScope
  have hI := witSt_execInvW
  have hSec : Mem.security0 witSt.regs = SecurityState.SS_NonSecure := by
    have hNonSec := hI.1.1.1.2
    unfold Mem.security0
    simp only [hNonSec.1, hNonSec.2.1, hNonSec.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  have hTme : Mem.tmeFlag witSt.regs = false := by
    have hNoTme : featureAt witSt.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
    unfold Mem.tmeFlag
    rw [hNoTme]; rfl
  refine ⟨by rcases hn with rfl | rfl <;> simp, hk, rfl, rfl, rfl, hS.plain.2.2.2.2.2 ▸ rfl,
    Or.inl (hS.el0.trans hI.1.1.1.1.user.el0.symm), Or.inl (hS.nonsecure.trans hSec.symm),
    Or.inl (hS.plain.1.trans hTme.symm),
    hS.plain.2.1, hS.plain.2.2.1, hS.plain.2.2.2.1, hS.plain.2.2.2.2.1, hS.plain.2.2.2.2.2, hx⟩

private theorem gprQ8 (x o : Bool) : ReadQ witSt 8 (rdAcc x o .AccessType_GPR) :=
  rdAcc_readQ x o _ 8 (Or.inl rfl) (Or.inl rfl) (fun _ => rfl)

set_option maxRecDepth 100000 in
/-- **Non-vacuous satisfiability of Gap 4's discharges**: the hypothesis sets of `memReadPremise_inQuantity`,
`memReadPremise_exclusive`, `memReadPremise_crossing`, `memReadPremise_ordered`, `memReadPremise_simdHalves`,
`memReadPremise_simdMid` and `memReadPremise_of_readQ` all hold on GB10's mapped witness, and so does the conclusion. -/
theorem gb10_memReadArgs_sat :
    (∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor),
      DataMemoryBacked sX ∧ MemPremises sX ∧ ExecInvW W sX u ∧ ReadQ u n acc ∧
      acc.exclusive = false ∧ (acc.acqsc || acc.acqpc || acc.relsc) = false ∧ inQuantity16 va n ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      NoVaRangeStraddle va n ∧
      MemReadPremise u va n acc) ∧
    (∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor),
      DataMemoryBacked sX ∧ MemPremises sX ∧ ExecInvW W sX u ∧ ReadQ u n acc ∧ acc.exclusive = true ∧
      MemReadPremise u va n acc) ∧
    (∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor),
      DataMemoryBacked sX ∧ MemPremises sX ∧ ExecInvW W sX u ∧ ReadQ u n acc ∧
      acc.exclusive = false ∧ (acc.acqsc || acc.acqpc || acc.relsc) = false ∧ ¬ inQuantity16 va n ∧
      NoVaRangeStraddle va n ∧ (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      MemReadPremise u va n acc) ∧
    (∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor),
      DataMemoryBacked sX ∧ MemPremises sX ∧ ExecInvW W sX u ∧ ReadQ u n acc ∧
      acc.exclusive = false ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true ∧ NoVaRangeStraddle va n ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      MemReadPremise u va n acc) ∧
    (∃ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor),
      DataMemoryBacked sX ∧ MemPremises sX ∧ ExecInvW W sX u ∧ ReadQ u 16 acc ∧
      acc.exclusive = false ∧ acc.acctype = .AccessType_ASIMD ∧ IsAligned__1 va 8 = true ∧
      ((acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va 16 = true) ∧ NoVaRangeStraddle va 16 ∧
      MemReadPremise u va 16 acc) ∧
    (∃ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor),
      DataMemoryBacked sX ∧ MemPremises sX ∧ ExecInvW W sX u ∧ ReadQ u 16 acc ∧
      acc.exclusive = false ∧ acc.acctype = .AccessType_ASIMD ∧ IsAligned__1 va 8 = true ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = true ∧ IsAligned__1 va 16 = false ∧ NoVaRangeStraddle va 16 ∧
      MemReadPremise u va 16 acc) := by
  have hI := witSt_execInvW
  have hB : DataMemoryBacked witSt := Mapped.dataBacked
  have hM : MemPremises witSt := Mapped.memPremises
  have hIn : inQuantity16 0#64 8 := inQuantity16_of (by decide) (by decide)
  have hNH (x o : Bool) (va : BitVec 64) :
      ((rdAcc x o .AccessType_GPR).acctype == .AccessType_ASIMD && 8 == 16 && IsAligned__1 va 8) = false := rfl
  have hCr : ¬ inQuantity16 12#64 8 := fun h => by
    have := inQuantity16_toNat h (by decide) (by decide)
    simp at this
  have hNS8 : NoVaRangeStraddle 0#64 8 := by unfold NoVaRangeStraddle; decide
  have hNS12 : NoVaRangeStraddle 12#64 8 := by unfold NoVaRangeStraddle; decide
  have hNS16 : NoVaRangeStraddle 0#64 16 := by unfold NoVaRangeStraddle; decide
  have hAl8 : IsAligned__1 0#64 8 = true := isAligned1_of 0#64 8 (by decide) (by decide)
  have hQs : ReadQ witSt 16 (rdAcc false false .AccessType_ASIMD) :=
    rdAcc_readQ false false _ 16 (Or.inr rfl) (Or.inr rfl) (fun h => by cases h)
  have hO16 : ((rdAcc false false .AccessType_ASIMD).acqsc || (rdAcc false false .AccessType_ASIMD).acqpc ||
      (rdAcc false false .AccessType_ASIMD).relsc) = true → IsAligned__1 0#64 16 = true := fun h => by
    simp [rdAcc, witAcc] at h
  have hQm : ReadQ witSt 16 (rdAcc false true .AccessType_ASIMD) :=
    rdAcc_readQ false true _ 16 (Or.inr rfl) (Or.inr rfl) (fun h => by cases h)
  have hOm : ((rdAcc false true .AccessType_ASIMD).acqsc || (rdAcc false true .AccessType_ASIMD).acqpc ||
      (rdAcc false true .AccessType_ASIMD).relsc) = true := by simp [rdAcc, witAcc]
  have hM8 : IsAligned__1 8#64 8 = true := isAligned1_of 8#64 8 (by decide) (by decide)
  have hM16 : IsAligned__1 8#64 16 = false := isAligned1_false 8#64 16 (by simp) (by unfold isAligned; decide)
  have hNSm : NoVaRangeStraddle 8#64 16 := by unfold NoVaRangeStraddle; decide
  exact ⟨⟨[], witSt, witSt, 0#64, 8, _, hB, hM, hI, gprQ8 false false, rfl, rfl, hIn, hNH _ _ _, hNS8,
      memReadPremise_of_readQ hB hM hI (gprQ8 false false) hNS8⟩,
    ⟨[], witSt, witSt, 0#64, 8, _, hB, hM, hI, gprQ8 true false, rfl,
      memReadPremise_exclusive hB hM hI (gprQ8 true false) rfl⟩,
    ⟨[], witSt, witSt, 12#64, 8, _, hB, hM, hI, gprQ8 false false, rfl, rfl, hCr, hNS12, hNH _ _ _,
      memReadPremise_crossing hB hM hI (gprQ8 false false) rfl rfl hCr hNS12 (hNH _ _ _)⟩,
    ⟨[], witSt, witSt, 0#64, 8, _, hB, hM, hI, gprQ8 false true, rfl, rfl, hNS8, hNH _ _ _,
      memReadPremise_ordered hB hM hI (gprQ8 false true) rfl rfl hNS8 (hNH _ _ _)⟩,
    ⟨[], witSt, witSt, 0#64, _, hB, hM, hI, hQs, rfl, rfl, hAl8, hO16, hNS16,
      memReadPremise_simdHalves hB hM hI hQs rfl rfl hAl8 hO16 hNS16⟩,
    ⟨[], witSt, witSt, 8#64, _, hB, hM, hI, hQm, rfl, rfl, hM8, hOm, hM16, hNSm,
      memReadPremise_simdMid hB hM hI hQm rfl rfl hM8 hOm hM16 hNSm⟩⟩

private theorem readPQ_of_readQ {n : Nat} {acc : AccessDescriptor} (pair : Bool) (hQ : ReadQ witSt n acc)
    (hx : acc.exclusive = false) (hp : pair = true → n = 8 ∨ n = 16) :
    ReadPQ witSt n acc pair := by
  obtain ⟨w, d, wr, rd, ao, rcw, el, ss, tx, nf, ff, ls, ta, a32, -⟩ := hQ
  exact ⟨w, hp, ⟨d, wr, rd, hx, ao, rcw⟩, el, ss, tx, nf, ff, ls, ta, a32⟩

set_option maxRecDepth 100000 in
/-- **Non-vacuous satisfiability of Gap 4's `.readP` discharges** (decision 113 P4a/P4b): the hypothesis sets of
`memReadPPremise_of_readPQ` (LDP X at 8 mod 16, the pair aligned-half crossing), `pairCrossReadArgs_of` (LDP S at
12 mod 16, an AdvSIMD pair) and `simdReadArgs_of` hold on GB10's mapped witness, and so do their conclusions. -/
theorem gb10_memReadPArgs_sat :
    (∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair : Bool),
      DataMemoryBacked sX ∧ MemPremises sX ∧ ExecInvW W sX u ∧ ReadPQ u n acc pair ∧ pair = true ∧
      ¬ inQuantity16 va n ∧ NoVaRangeStraddle va n ∧ ¬ OrderedOffHalvesP va n acc pair ∧
      MemReadPPremise u va n acc pair) ∧
    (∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      DataMemoryBacked sX ∧ MemPremises sX ∧ ExecInvW W sX u ∧ Translate.InScope u va acc c ∧ DataLoadAcc acc ∧
      acc.acctype = .AccessType_ASIMD ∧ (n = 8 ∨ n = 16) ∧ isAligned va (n / 2) = true ∧ ¬ inQuantity16 va n ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧ NoVaRangeStraddle va n ∧
      PairCrossReadArgs u va n acc c ∧ MemReadPPremise u va n acc true) ∧
    (∃ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (pair : Bool) (c : Translate.Cfg),
      DataMemoryBacked sX ∧ MemPremises sX ∧ ExecInvW W sX u ∧ Translate.InScope u va acc c ∧ DataLoadAcc acc ∧
      acc.acctype = .AccessType_ASIMD ∧ IsAligned__1 va 8 = true ∧
      ((acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va (if pair then 8 else 16) = true) ∧
      NoVaRangeStraddle va 16 ∧ SimdReadArgs u va acc c pair) := by
  have hI := witSt_execInvW
  have hB : DataMemoryBacked witSt := Mapped.dataBacked
  have hM : MemPremises witSt := Mapped.memPremises
  have hO (k : AccessType) : ((rdAcc false false k).acqsc || (rdAcc false false k).acqpc ||
      (rdAcc false false k).relsc) = false := by simp [rdAcc, witAcc]
  -- (1) LDP X at 8: pair, n = 16, crossing the quantity at 16
  have hQx : ReadPQ witSt 16 (rdAcc false false .AccessType_GPR) true :=
    readPQ_of_readQ true (rdAcc_readQ false false _ 16 (Or.inr rfl) (Or.inl rfl) (fun _ => rfl)) rfl
      (fun _ => Or.inr rfl)
  have hCx : ¬ inQuantity16 8#64 16 := fun h => by
    have := inQuantity16_toNat h (by decide) (by decide)
    simp at this
  have hNSx : NoVaRangeStraddle 8#64 16 := by unfold NoVaRangeStraddle; decide
  have hOffx : ¬ OrderedOffHalvesP 8#64 16 (rdAcc false false .AccessType_GPR) true := fun ⟨h, _⟩ => by
    rw [hO] at h; cases h
  -- (2) LDP S at 12: AdvSIMD pair, n = 8, crossing the quantity at 16
  have hQs : ReadPQ witSt 8 (rdAcc false false .AccessType_ASIMD) true :=
    readPQ_of_readQ true (rdAcc_readQ false false _ 8 (Or.inl rfl) (Or.inr rfl) (fun h => by cases h)) rfl
      (fun _ => Or.inl rfl)
  obtain ⟨cs, hScs⟩ := readPQ_scope hB hI hQs 12#64
  have hDs : DataLoadAcc (rdAcc false false .AccessType_ASIMD) := hQs.2.2.1
  have hCs : ¬ inQuantity16 12#64 8 := fun h => by
    have := inQuantity16_toNat h (by decide) (by decide)
    simp at this
  have hNSs : NoVaRangeStraddle 12#64 8 := by unfold NoVaRangeStraddle; decide
  have hAls : isAligned 12#64 (8 / 2) = true := by unfold isAligned; decide
  have hNHs : ((rdAcc false false .AccessType_ASIMD).acctype == .AccessType_ASIMD && 8 == 16 &&
      IsAligned__1 12#64 8) = false := by simp
  have hPCs := pairCrossReadArgs_of hB hM hI hScs hDs (Or.inl rfl) hAls hCs hNHs hNSs
  -- (3) LDR Q at 0: the AdvSIMD 16-byte halves
  have hQq : ReadPQ witSt 16 (rdAcc false false .AccessType_ASIMD) false :=
    readPQ_of_readQ false (rdAcc_readQ false false _ 16 (Or.inr rfl) (Or.inr rfl) (fun h => by cases h)) rfl
      (fun h => by cases h)
  obtain ⟨cq, hScq⟩ := readPQ_scope hB hI hQq 0#64
  have hAl8 : IsAligned__1 0#64 8 = true := isAligned1_of 0#64 8 (by decide) (by decide)
  have hNS16 : NoVaRangeStraddle 0#64 16 := by unfold NoVaRangeStraddle; decide
  have hOq : ((rdAcc false false .AccessType_ASIMD).acqsc || (rdAcc false false .AccessType_ASIMD).acqpc ||
      (rdAcc false false .AccessType_ASIMD).relsc) = true →
      IsAligned__1 0#64 (if false = true then 8 else 16) = true := fun h => by rw [hO] at h; cases h
  exact ⟨⟨[], witSt, witSt, 8#64, 16, _, true, hB, hM, hI, hQx, rfl, hCx, hNSx, hOffx,
      memReadPPremise_of_readPQ hB hM hI hQx hNSx hOffx⟩,
    ⟨[], witSt, witSt, 12#64, 8, _, cs, hB, hM, hI, hScs, hDs, rfl, Or.inl rfl, hAls, hCs, hNHs, hNSs, hPCs,
      by unfold MemReadPPremise; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, cs, hPCs⟩)))⟩,
    ⟨[], witSt, witSt, 0#64, _, false, cq, hB, hM, hI, hScq, hQq.2.2.1, rfl, hAl8, hOq, hNS16,
      simdReadArgs_of hB hM hI hScq hQq.2.2.1 rfl hAl8 hOq hNS16⟩⟩

end

end IsaWitness.Chip.GB10.S3GapReadArgsSat
