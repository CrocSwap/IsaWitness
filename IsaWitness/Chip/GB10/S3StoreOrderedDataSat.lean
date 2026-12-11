/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreOrderedData
public import IsaWitness.Chip.GB10.S3StoreByteCrossValueSat
import all IsaWitness.Std.Cycle.Proof.S3StoreOrderedData
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
import all IsaWitness.Chip.GB10.S3StoreByteCrossValueSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat

/-!
# Satisfiability of `memSetOrderedData_runOK2V`

An ASIMD store-release (`relsc`, the `STLUR` SIMD&FP descriptor shape) of 2 bytes at VA `0xF` on the writable GB10
mapped state (`S3StoreOkSat.MappedRW`), crossing the 16-byte quantity into VA `0x10`. Both lanes' walks succeed
(`S3StoreByteCrossValueSat`). The walk access (`accessOf`) depends only on the IFETCH test, read and write, so the
lane facts proved there for the plain GPR store descriptor hold for this one unchanged, and the `StoreWalked` backing
premise is exercised by real alternatives.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10

namespace IsaWitness.Chip.GB10.S3StoreOrderedDataSat
set_option autoImplicit false

open IsaWitness.Chip.GB10.S3StoreOkSat

/-- The mapped-state store descriptor as an ASIMD store-release. -/
private noncomputable def oacc : AccessDescriptor := { dacc with acctype := .AccessType_ASIMD, relsc := true }

private theorem access_eq (al : Bool) : accessOf oacc al = accessOf dacc al := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem scopeAt (va : BitVec 64) (hc : cfgAt s1 va = some c1)
    (hr : readsOk (translate c1 S3StoreByteCrossValueSat.L (accessOf oacc true) va).reads = true) :
    InScope s1 va oacc c1 where
  cfg := hc
  el0 := by decide +kernel
  nonsecure := MappedRW.accNS
  kind := Or.inr (Or.inr rfl)
  plain := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := by decide +kernel
  noA32 := by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  curSS := MappedRW.curSS
  noSPE := by decide +kernel
  debugQuiet := ⟨by
    rcases MappedRW.genDbg with h | h
    · exact ⟨true, h, Or.inr MappedRW.mde0⟩
    · exact ⟨false, h, Or.inr MappedRW.mde0⟩, MappedRW.noHaltBW⟩
  descMem := by
    intro a ha i hi
    rw [MappedRW.memOf_st] at ha
    have h := List.all_eq_true.mp hr a ha
    have h2 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
    obtain ⟨⟨h1, h2⟩, h3⟩ := h2
    exact ⟨by rw [MappedRW.get?_st]; exact h1, h2, h3⟩

private theorem scopes : ∀ i < 2, InScope s1 (0xF#64 + BitVec.ofNat 64 i) oacc c1 := by
  intro i hi
  rcases S3ReadCrossValueSat.lane i hi with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv]
  · exact scopeAt _ (S3ReadCrossValueSat.cfgLow _ (by decide)) S3StoreByteCrossValueSat.readsF
  · exact scopeAt _ (S3ReadCrossValueSat.cfgLow _ (by decide)) S3StoreByteCrossValueSat.reads10

private theorem walked_iff {b m : Std.ExtHashMap Nat (BitVec 8)} :
    StoreWalked c1 oacc 0xF#64 2 b m ↔ StoreWalked c1 dacc 0xF#64 2 b m := Iff.rfl

private theorem crossing_iff {m : Std.ExtHashMap Nat (BitVec 8)} :
    CrossingReadMemory s1 c1 oacc 0xF#64 2 m ↔ CrossingReadMemory s1 c1 dacc 0xF#64 2 m := Iff.rfl

private theorem ram : ∀ i < 2, ∀ aligned (t : State), t.regs = s1.regs →
    CrossingReadMemory s1 c1 oacc 0xF#64 2 t.mem → StoreWalked c1 oacc 0xF#64 2 s1.mem t.mem →
    ∀ alt ∈ (translate c1 (memOf t) (accessOf oacc aligned) (0xF#64 + BitVec.ofNat 64 i)).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
        ∀ j < 2, ∀ a ∈ (translate c1 (memOf s1) (accessOf oacc true) (0xF#64 + BitVec.ofNat 64 j)).reads,
          ∀ k < 8, pa ≠ a + k := by
  intro i hi al t hr hc hw
  simp only [access_eq]
  exact S3StoreByteCrossValueSat.ram i hi al t hr (crossing_iff.1 hc) (walked_iff.1 hw)

private theorem little : runVal (BigEndian oacc.acctype) s1 = some false := by
  show runVal (BigEndian .AccessType_ASIMD) s1 = some false
  decide +kernel

public section

set_option maxRecDepth 100000 in
/-- **Satisfiability of the hypotheses of `memSetOrderedData_runOK2V`, successful walks**: a 2-byte EL0 ASIMD
store-release at VA `0xF` on the writable mapped state, crossing into VA `0x10`; both lanes' walks are successes. -/
theorem memSetOrderedData_runOK2V_okSat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg)
      (_value : BitVec (n * 8)),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      acc.acctype = .AccessType_ASIMD ∧
      (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      acc.exclusive = false ∧ acc.atomicop = false ∧ acc.rcw = false ∧ acc.write = true ∧ MemPremises u ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      ¬ inQuantity16 va n ∧
      (¬ inQuantity16 va n → ∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧
      (inQuantity16 va n →
        ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) ∧
      (¬ inQuantity16 va n → ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
        CrossingReadMemory u c acc va n t.mem → StoreWalked c acc va n u.mem t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p → isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
            ∀ j < n, ∀ a ∈ (translate c (memOf u) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
              ∀ k < 8, pa ≠ a + k) ∧
      ∀ i < n, ∀ alt ∈ (translate c (memOf u) (accessOf acc true) (va + BitVec.ofNat 64 i)).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p := by
  refine ⟨[], s1, s1, 0xF#64, 2, oacc, c1, 0#16, witFp, rfl, MappedRW.dataBacked, s1_inv,
    scopeAt _ (S3ReadCrossValueSat.cfgLow _ (by decide)) S3StoreByteCrossValueSat.readsF, rfl, Or.inr rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    MappedRW.memPremises, Or.inr (Or.inl rfl), by decide +kernel, little, S3StoreByteCrossValueSat.crossesF,
    fun _ => scopes, fun h => absurd h S3StoreByteCrossValueSat.crossesF, fun _ => ram, ?_⟩
  intro i hi alt h
  simp only [access_eq] at h
  exact S3StoreByteCrossValueSat.lanesOk i hi alt h

end

/-- On this state the crossing store-release takes the model's alignment fault (`SCTLR_EL1.nAA = 0`), so the
witness also exercises the fault path of `memSetOrderedData_runOK2V`. -/
example : Translate.Proof.orderedAlignmentFault s1 0xF#64 2 = true := by decide +kernel

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, v, hW, ha, hB, hI, hs, _, hd, hh, he, hat, hr, hwr, hm, hw, ho, hl, _, hln, hwh,
    hby, -⟩ := memSetOrderedData_runOK2V_okSat
  have _ := memSetOrderedData_runOK2V hW ha hB hI hs hd hh he hat hr hwr hm v hw ho hl hln hwh hby
  trivial


end IsaWitness.Chip.GB10.S3StoreOrderedDataSat
