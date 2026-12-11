/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CycleL2Sat
public import IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
public import IsaWitness.Chip.GB10.CycleL2Cfg
public import IsaWitness.Std.Cycle.Proof.S3StoreOrderedCross
public import IsaWitness.Std.Cycle.Proof.S3StoreCross
public import IsaWitness.Std.Cycle.Proof.S3StoreSimd
import all IsaWitness.Chip.GB10.CycleL2Sat
import IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import IsaWitness.Std.Arch.Fetch.FetchWord
import IsaWitness.Std.Arch.Fetch.FetchTransport
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import IsaWitness.Std.Arch.Translate.Internal.L2.S1Top
import IsaWitness.Std.Arch.Translate.Internal.Facts
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.S3OorWitness

/-!
# Satisfiability of the store call obligations' hypotheses on the GB10 mapped state

The hypotheses `DataMemoryBacked sX` of the store call obligations (`S3StoreCall`, `S3StoreCross`, `S3StoreSimd`,
`S3StoreOrdered`, `S3StoreByteCross`, `S3StoreOrderedCross`) are witnessed by launch-1's GB10 mapped state
`CycleL2Sat.Mapped.st false` (`Mapped.dataBacked`). It is both the instruction start and the call state, with an
empty write footprint. The store is a plain EL0 data store to an address outside the configured input range
(`vaOutOfRange`), so every walk faults at level 0 without reading memory; that is what makes the per-chunk tag
premises (stated for every state with the call's registers) hold, and every obligation takes its abort branch.
The state's one mapped page is EL0 read-only, so no store on it completes. The shared witness lemmas are in `S3OorWitness`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Chip.GB10.CycleL2Sat

public section

namespace IsaWitness.Chip.GB10.S3StoreCallsSat
set_option autoImplicit false
/-! ## Plain stores within a quantity (`S3StoreCall`) -/

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memSet2_runOK2` (the store at `B` faults; `ram` and `htags` hold
because no alternative is ok and the call aborts). -/
theorem memSet2_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      StoreAcc acc ∧ MemPremises u ∧ (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ inQuantity16 va n ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) ∧
      (∀ (v : BitVec (n * 8)) t, Mem_set__2 va n acc false false v u = .ok () t → t.tags = u.tags) := by
  have hq : inQuantity16 (B + BitVec.ofNat 64 0) 8 := by unfold inQuantity16; decide +kernel
  have width : (8 = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16) := by decide
  have nh : ((dacc .AccessType_GPR false).acctype == .AccessType_ASIMD && 8 == 16 &&
      IsAligned__1 (B + BitVec.ofNat 64 0) 8) = false := rfl
  refine ⟨[], s0, s0, B + BitVec.ofNat 64 0, 8, dacc .AccessType_GPR false, c0, witFp, s0_urc.aarch64,
    Mapped.dataBacked, s0_inv, witScope 0 (by decide) gprData false, witStoreAcc, s0_memory, nh, width, hq,
    little _, fun alt hm pa a g p hok => (noOk_oor _ (oorAt 0 (by decide) gprData false _) alt hm pa a g p hok).elim,
    fun v t h => ?_⟩
  obtain ⟨tE, herr, _⟩ := memSet2_fault_entry witFp s0_urc.aarch64 s0_inv (witScope 0 (by decide) gprData false)
    witStoreAcc s0_memory nh width hq (little _) v (faults_oor _ (oorAt 0 (by decide) gprData false _))
  rw [herr] at h

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hB, hI, hs, hst, hm, hh, hw, hq, hl, hr, ht⟩ := memSet2_runOK2_sat
  have _ := memSet2_runOK2 hW ha hB hI hs hst hm hh hw hq hl 0 hr (ht 0)
  trivial

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memSet2Pair_runOK2` (a 16-byte pair store at `B`). -/
theorem memSet2Pair_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      StoreAcc acc ∧ acc.acctype = .AccessType_GPR ∧ MemPremises u ∧ (n = 8 ∨ n = 16) ∧ inQuantity16 va n ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (isAligned va (n / 2))) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) ∧
      (∀ (v : BitVec (n * 8)) t, Mem_set__2 va n acc true false v u = .ok () t → t.tags = u.tags) := by
  have hq : inQuantity16 (B + BitVec.ofNat 64 0) 16 := by unfold inQuantity16; decide +kernel
  refine ⟨[], s0, s0, B + BitVec.ofNat 64 0, 16, dacc .AccessType_GPR false, c0, witFp, s0_urc.aarch64,
    Mapped.dataBacked, s0_inv, witScope 0 (by decide) gprData false, witStoreAcc, rfl, s0_memory, Or.inr rfl, hq,
    little _, fun alt hm pa a g p hok => (noOk_oor _ (oorAt 0 (by decide) gprData false _) alt hm pa a g p hok).elim,
    fun v t h => ?_⟩
  obtain ⟨tE, herr, _⟩ := memSet2Pair_fault_entry witFp s0_urc.aarch64 s0_inv
    (witScope 0 (by decide) gprData false) witStoreAcc rfl s0_memory (Or.inr rfl) hq (little _) v
    (faults_oor _ (oorAt 0 (by decide) gprData false _))
  rw [herr] at h

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hB, hI, hs, hst, hg, hm, hw, hq, hl, hr, ht⟩ := memSet2Pair_runOK2_sat
  have _ := memSet2Pair_runOK2 hW ha hB hI hs hst hg hm hw hq hl 0 hr (ht 0)
  trivial

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memSet_runOK2`, `memSet1_runOK2` (the 8-byte store at `B`). -/
theorem memSet_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      StoreAcc acc ∧ MemPremises u ∧ (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ inQuantity16 va n ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) ∧
      (∀ (v : BitVec (n * 8)) t, Mem_set va n acc v u = .ok () t → t.tags = u.tags) ∧
      (∀ (v : BitVec (n * 8)) t, Mem_set__1 va n acc false v u = .ok () t → t.tags = u.tags) := by
  have hq : inQuantity16 (B + BitVec.ofNat 64 0) 8 := by unfold inQuantity16; decide +kernel
  have width : (8 = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16) := by decide
  have nh : ((dacc .AccessType_GPR false).acctype == .AccessType_ASIMD && 8 == 16 &&
      IsAligned__1 (B + BitVec.ofNat 64 0) 8) = false := rfl
  have err (w : BitVec (8 * 8)) (t : State)
      (h : Mem_set__2 (B + BitVec.ofNat 64 0) 8 (dacc .AccessType_GPR false) false false w s0 = .ok () t) :
      False := by
    obtain ⟨tE, herr, _⟩ := memSet2_fault_entry witFp s0_urc.aarch64 s0_inv
      (witScope 0 (by decide) gprData false) witStoreAcc s0_memory nh width hq (little _) w
      (faults_oor _ (oorAt 0 (by decide) gprData false _))
    rw [herr] at h
    cases h
  refine ⟨[], s0, s0, B + BitVec.ofNat 64 0, 8, dacc .AccessType_GPR false, c0, witFp, s0_urc.aarch64,
    Mapped.dataBacked, s0_inv, witScope 0 (by decide) gprData false, witStoreAcc, s0_memory, nh, width, hq,
    little _, fun alt hm pa a g p hok => (noOk_oor _ (oorAt 0 (by decide) gprData false _) alt hm pa a g p hok).elim,
    fun v t h => by unfold Mem_set at h; exact (err _ t h).elim,
    fun v t h => by unfold Mem_set__1 at h; exact (err _ t h).elim⟩

/-- The witness is a genuine instance (of both). -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hB, hI, hs, hst, hm, hh, hw, hq, hl, hr, ht, ht1⟩ := memSet_runOK2_sat
  have _ := memSet_runOK2 hW ha hB hI hs hst hm hh hw hq hl 0 hr (ht 0)
  have _ := memSet1_runOK2 hW ha hB hI hs hst hm hh hw hq hl 0 hr (ht1 0)
  trivial

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memSet1Pair_runOK2` (the 16-byte pair store at `B`). -/
theorem memSet1Pair_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      StoreAcc acc ∧ acc.acctype = .AccessType_GPR ∧ MemPremises u ∧ (n = 8 ∨ n = 16) ∧ inQuantity16 va n ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (isAligned va (n / 2))) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) ∧
      (∀ (v : BitVec (n * 8)) t, Mem_set__1 va n acc true v u = .ok () t → t.tags = u.tags) := by
  have hq : inQuantity16 (B + BitVec.ofNat 64 0) 16 := by unfold inQuantity16; decide +kernel
  refine ⟨[], s0, s0, B + BitVec.ofNat 64 0, 16, dacc .AccessType_GPR false, c0, witFp, s0_urc.aarch64,
    Mapped.dataBacked, s0_inv, witScope 0 (by decide) gprData false, witStoreAcc, rfl, s0_memory, Or.inr rfl, hq,
    little _, fun alt hm pa a g p hok => (noOk_oor _ (oorAt 0 (by decide) gprData false _) alt hm pa a g p hok).elim,
    fun v t h => ?_⟩
  have err (w : BitVec (16 * 8)) (t : State)
      (h : Mem_set__2 (B + BitVec.ofNat 64 0) 16 (dacc .AccessType_GPR false) true false w s0 = .ok () t) :
      False := by
    obtain ⟨tE, herr, _⟩ := memSet2Pair_fault_entry witFp s0_urc.aarch64 s0_inv
      (witScope 0 (by decide) gprData false) witStoreAcc rfl s0_memory (Or.inr rfl) hq (little _) w
      (faults_oor _ (oorAt 0 (by decide) gprData false _))
    rw [herr] at h
    cases h
  unfold Mem_set__1 at h
  exact (err _ t h).elim

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hB, hI, hs, hst, hg, hm, hw, hq, hl, hr, ht⟩ := memSet1Pair_runOK2_sat
  have _ := memSet1Pair_runOK2 hW ha hB hI hs hst hg hm hw hq hl 0 hr (ht 0)
  trivial

/-! ## Crossing and SIMD halves (`S3StoreCross`, `S3StoreSimd`) -/

private theorem half8 : BitVec.addInt (B + BitVec.ofNat 64 8) 8 = B + BitVec.ofNat 64 16 := by decide +kernel
private theorem half8' :
    BitVec.addInt (B + BitVec.ofNat 64 8) (readHalf 16) = B + BitVec.ofNat 64 16 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memSet2PairCross_runOK2`: a 16-byte pair store at `B + 8`, whose
8-byte halves cross the quantity. -/
theorem memSet2PairCross_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      StoreAcc acc ∧ acc.acctype = .AccessType_GPR ∧ MemPremises u ∧ (n = 8 ∨ n = 16) ∧
      isAligned va (n / 2) = true ∧ ¬ inQuantity16 va n ∧ runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc true) va).alts, ∀ pa attrs ng gp,
        alt.outcome = .ok pa attrs ng gp →
          (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56) ∧
      (∀ low t, StorePost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) low t →
        InScope t (BitVec.addInt va (readHalf n)) acc c ∧
          ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
            ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
              (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56) ∧
      (∀ (a : BitVec 64), (a = va ∨ a = BitVec.addInt va (readHalf n)) →
        ∀ (value : BitVec (readHalf n * 8)) (t t' : State), t.regs = u.regs →
          AArch64_MemSingle_set__1 a (readHalf n) acc true false value t = .ok () t' → t'.tags = t.tags) := by
  refine ⟨[], s0, s0, B + BitVec.ofNat 64 8, 16, dacc .AccessType_GPR false, c0, witFp, s0_urc.aarch64,
    Mapped.dataBacked, s0_inv, witScope 8 (by decide) gprData false, witStoreAcc, rfl, s0_memory, Or.inr rfl,
    by decide +kernel, by unfold inQuantity16; decide +kernel, little _,
    fun alt hm pa a g p hok => (noOk_oor _ (oorAt 8 (by decide) gprData false _) alt hm pa a g p hok).elim,
    fun low t post => ?_, fun a ha value t t' regs h => ?_⟩
  · obtain ⟨alt, member, pa, a, g, p, ok, _⟩ := post
    exact (noOk_oor _ (oorAt 8 (by decide) gprData false _) alt member pa a g p ok).elim
  · rcases ha with rfl | rfl
    · exact (set1_error regs 8 (by decide) gprData false true false value (by decide)
        (by unfold inQuantity16; decide +kernel) t' h).elim
    · rw [half8'] at h
      first
        | done
        | exact (set1_error regs 16 (by decide) gprData false true false value (by decide)
            (by unfold inQuantity16; decide +kernel) t' h).elim

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hB, hI, hs, hst, hg, hm, hw, hal, hc, hl, h1, h2, ht⟩ :=
    memSet2PairCross_runOK2_sat
  have _ := memSet2PairCross_runOK2 hW ha hB hI hs hst hg hm hw hal hc hl 0 h1 h2
  trivial

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memSet2SimdHalves_runOK2`: a 16-byte SIMD store at `B + 8`. -/
theorem memSet2SimdHalves_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg) (pair : Bool),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      StoreAcc acc ∧ MemPremises u ∧ va.toNat % 8 = 0 ∧ acc.acctype = .AccessType_ASIMD ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) ∧
      (∀ low t, PairPost u (translate c (memOf u) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va)
          c.ee 8 low t →
        InScope t (BitVec.addInt va 8) acc c ∧
          ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
            (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
              (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) ∧
      (∀ (a : BitVec 64), (a = va ∨ a = BitVec.addInt va 8) → ∀ (v : BitVec 64) (t t' : State),
        t.regs = u.regs →
        AArch64_MemSingle_set__1 a 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair v t = .ok () t' →
          t'.tags = t.tags) := by
  refine ⟨[], s0, s0, B + BitVec.ofNat 64 8, dacc .AccessType_ASIMD false, c0, false, witFp, s0_urc.aarch64,
    Mapped.dataBacked, s0_inv, witScope 8 (by decide) simdData false, witSimdAcc, s0_memory, by decide +kernel, rfl,
    little _,
    fun alt hm pa a g p hok => (noOk_oor _ (oorAt 8 (by decide) simdData false _) alt hm pa a g p hok).elim,
    fun low t post => ?_, fun a ha v t t' regs h => ?_⟩
  · obtain ⟨alt, member, pa, a, g, p, ok, _⟩ := post
    exact (noOk_oor _ (oorAt 8 (by decide) simdData false _) alt member pa a g p ok).elim
  · rcases ha with rfl | rfl
    · exact (set1_error regs 8 (by decide) simdData false _ false (n := 8) v (by decide)
        (by unfold inQuantity16; decide +kernel) t' h).elim
    · rw [half8] at h
      first
        | done
        | exact (set1_error regs 16 (by decide) simdData false _ false (n := 8) v (by decide)
            (by unfold inQuantity16; decide +kernel) t' h).elim

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, u, va, acc, c, pair, hW, ha, hB, hI, hs, hst, hm, h8, hsimd, hl, h1, h2, ht⟩ :=
    memSet2SimdHalves_runOK2_sat
  have _ := memSet2SimdHalves_runOK2 hW ha hB hI hs hst hm pair h8 hsimd hl 0 h1 h2
  trivial

set_option maxRecDepth 100000 in
/-- **Satisfiability of `MemWritePremise` disjunct 5** (decision 132): the 16-byte SIMD store at `B + 8` with
pair = false, the hypotheses `memSet2SimdHalves_runOK2` takes there, and the premise itself. -/
theorem memWritePremise_simdHalves_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      StoreAcc acc ∧ MemPremises u ∧ va.toNat % 8 = 0 ∧ acc.acctype = .AccessType_ASIMD ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va 16)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) ∧
      (∀ low t, PairPost u (translate c (memOf u) (accessOf acc (IsAligned__1 va 16)) va) c.ee 8 low t →
        InScope t (BitVec.addInt va 8) acc c ∧
          ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va 16)) (BitVec.addInt va 8)).alts,
            ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
              (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) ∧
      ∀ v : BitVec (16 * 8), MemWritePremise u (B + BitVec.ofNat 64 8) 16 (dacc .AccessType_ASIMD false) v := by
  have hS := witScope 8 (by decide) simdData false
  have h8 : (B + BitVec.ofNat 64 8).toNat % 8 = 0 := by decide +kernel
  have h1 : ∀ alt ∈ (translate c0 (memOf s0) (accessOf (dacc .AccessType_ASIMD false)
      (IsAligned__1 (B + BitVec.ofNat 64 8) 16)) (B + BitVec.ofNat 64 8)).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 :=
    fun alt hm pa a g p hok => (noOk_oor _ (oorAt 8 (by decide) simdData false _) alt hm pa a g p hok).elim
  have h2 : ∀ low t, PairPost s0 (translate c0 (memOf s0) (accessOf (dacc .AccessType_ASIMD false)
      (IsAligned__1 (B + BitVec.ofNat 64 8) 16)) (B + BitVec.ofNat 64 8)) c0.ee 8 low t →
      InScope t (BitVec.addInt (B + BitVec.ofNat 64 8) 8) (dacc .AccessType_ASIMD false) c0 ∧
        ∀ alt ∈ (translate c0 (memOf t) (accessOf (dacc .AccessType_ASIMD false)
          (IsAligned__1 (B + BitVec.ofNat 64 8) 16)) (BitVec.addInt (B + BitVec.ofNat 64 8) 8)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 := by
    intro low t post
    obtain ⟨alt, member, pa, a, g, p, ok, _⟩ := post
    exact (noOk_oor _ (oorAt 8 (by decide) simdData false _) alt member pa a g p ok).elim
  refine ⟨[], s0, s0, B + BitVec.ofNat 64 8, dacc .AccessType_ASIMD false, c0, witFp, s0_urc.aarch64,
    Mapped.dataBacked, s0_inv, hS, witSimdAcc, s0_memory, h8, rfl, little _, h1, h2, fun v => ?_⟩
  unfold MemWritePremise
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, c0, hS, witSimdAcc, s0_memory, h8, rfl, little _, h1, h2⟩)))

/-- The disjunct 5 witness is a genuine instance of `memSet2SimdHalves_runOK2` at pair = false. -/
example : True := by
  obtain ⟨W, sX, u, va, acc, c, hW, ha, hB, hI, hs, hst, hm, h8, hsimd, hl, h1, h2, -⟩ :=
    memWritePremise_simdHalves_sat
  have _ := memSet2SimdHalves_runOK2 hW ha hB hI hs hst hm false h8 hsimd hl 0 h1 h2
  trivial

/-! ## Ordered stores (`S3StoreOrdered`, `S3StoreOrderedCross`) -/

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memSetOrderedQ_runOK2`: an 8-byte store-release at `B`. -/
theorem memSetOrderedQ_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      acc.acctype = .AccessType_GPR ∧ acc.exclusive = false ∧ acc.atomicop = false ∧ acc.rcw = false ∧
      acc.write = true ∧ MemPremises u ∧ (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = true ∧ runVal (BigEndian acc.acctype) u = some false ∧
      inQuantity16 va n ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) ∧
      (∀ (v : BitVec (n * 8)) (t t' : State), t.regs = u.regs →
        AArch64_MemSingle_set__1 va n acc (IsAligned__1 va n) false v t = .ok () t' → t'.tags = t.tags) := by
  refine ⟨[], s0, s0, B + BitVec.ofNat 64 0, 8, dacc .AccessType_GPR true, c0, witFp, s0_urc.aarch64,
    Mapped.dataBacked, s0_inv, witScope 0 (by decide) gprData true, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl, s0_memory, by decide, by decide +kernel, littleR _,
    by unfold inQuantity16; decide +kernel,
    fun alt hm pa a g p hok => (noOk_oor _ (oorAt 0 (by decide) gprData true _) alt hm pa a g p hok).elim,
    fun v t t' regs h => (set1_error regs 0 (by decide) gprData true _ false v (by decide)
      (by unfold inQuantity16; decide +kernel) t' h).elim⟩

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hB, hI, hs, hg, he, hat, hr, hwr, hm, hw, ho, hl, hq, hwh, ht⟩ :=
    memSetOrderedQ_runOK2_sat
  have _ := memSetOrderedQ_runOK2 hW ha hB hI hs hg he hat hr hwr hm 0 hw ho hl hq hwh
  trivial

private theorem lane15 (i : Nat) (hi : i < 2) :
    (B + BitVec.ofNat 64 15) + BitVec.ofNat 64 i = B + BitVec.ofNat 64 (15 + i) := by
  match i, hi with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel

private theorem lanesQ (i : Nat) (hi : i < 2) : inQuantity16 (B + BitVec.ofNat 64 (15 + i)) 1 := by
  match i, hi with
  | 0, _ => unfold inQuantity16; decide +kernel
  | 1, _ => unfold inQuantity16; decide +kernel

private theorem crosses15 : ¬ inQuantity16 (B + BitVec.ofNat 64 15) 2 := by unfold inQuantity16; decide +kernel

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memSetOrdered_runOK2`: a 2-byte store-release at `B + 15`, crossing the
quantity (the byte-lane branch). -/
theorem memSetOrdered_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      acc.acctype = .AccessType_GPR ∧ acc.exclusive = false ∧ acc.atomicop = false ∧ acc.rcw = false ∧
      acc.write = true ∧ MemPremises u ∧ (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = true ∧ runVal (BigEndian acc.acctype) u = some false ∧
      (¬ inQuantity16 va n → ∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧
      (inQuantity16 va n →
        ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) ∧
      (¬ inQuantity16 va n → ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
        CrossingReadMemory u c acc va n t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p → isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
            ∀ j < n, ∀ a ∈ (translate c (memOf u) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
              ∀ k < 8, pa ≠ a + k) ∧
      (inQuantity16 va n → ∀ (v : BitVec (n * 8)) (t t' : State), t.regs = u.regs →
        AArch64_MemSingle_set__1 va n acc (IsAligned__1 va n) false v t = .ok () t' → t'.tags = t.tags) ∧
      (¬ inQuantity16 va n → ∀ i < n, ∀ (aligned : Bool) (byte : BitVec 8) (t t' : State),
        t.regs = u.regs →
        AArch64_MemSingle_set__1 (va + BitVec.ofNat 64 i) 1 acc aligned false byte t = .ok () t' →
          t'.tags = t.tags) := by
  refine ⟨[], s0, s0, B + BitVec.ofNat 64 15, 2, dacc .AccessType_GPR true, c0, witFp, s0_urc.aarch64,
    Mapped.dataBacked, s0_inv, witScope 15 (by decide) gprData true, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl, s0_memory, by decide, by decide +kernel, littleR _,
    fun _ i hi => ?_, fun q => (crosses15 q).elim, fun _ i hi al t _ _ alt hm pa a g p hok => ?_,
    fun q => (crosses15 q).elim, fun _ i hi al byte t t' regs h => ?_⟩
  · rw [lane15 i hi]; exact witScope (15 + i) (by omega) gprData true
  · rw [lane15 i hi] at hm
    first | done | exact (noOk_oor _ (oorAt (15 + i) (by omega) gprData true al) alt hm pa a g p hok).elim
  · rw [lane15 i hi] at h
    first | done | exact (set1_error regs (15 + i) (by omega) gprData true al false (n := 1) byte (by decide) (lanesQ i hi) t' h).elim

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hB, hI, hs, hg, he, hat, hr, hwr, hm, hw, ho, hl, hln, hwh, hby, hqt,
    hlt⟩ := memSetOrdered_runOK2_sat
  have _ := memSetOrdered_runOK2 hW ha hB hI hs hg he hat hr hwr hm 0 hw ho hl hln hwh hby
  trivial


end IsaWitness.Chip.GB10.S3StoreCallsSat

end
