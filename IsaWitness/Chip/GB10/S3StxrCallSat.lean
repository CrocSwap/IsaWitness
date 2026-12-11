/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.S3StoreCallsSat
public import IsaWitness.Std.Cycle.Proof.S3StxrCall
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Proof.S3StxrCall
import all IsaWitness.Std.Cycle.Proof.S3StoreOrdered
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal

/-!
# Satisfiability of `S3StxrCall.exclusiveMemStore_runOK2` (GB10 Mapped Witness with `DataMemoryBacked`)

Instantiates all hypotheses of `exclusiveMemStore_runOK2` — including `hB : DataMemoryBacked sX`
via `CycleL2Sat.Mapped.dataBacked` — on GB10's mapped witness state `S3StoreCallsSat.s0` with an
out-of-range VA `B + 0` and an exclusive GPR store descriptor (`exclusive := true`, `write := true`,
`rcw := false`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Chip.GB10.CycleL2Sat IsaWitness.Chip.GB10.S3StoreCallsSat

namespace IsaWitness.Chip.GB10.S3StxrCallSat
set_option autoImplicit false

public section

private noncomputable def eacc : AccessDescriptor :=
  { dacc .AccessType_GPR false with exclusive := true }

private theorem accessOf_eacc (al : Bool) :
    accessOf eacc al = accessOf (dacc .AccessType_GPR false) al := by
  unfold accessOf eacc; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem eacc_scope : InScope s0 (B + BitVec.ofNat 64 0) eacc c0 where
  cfg := cfg_B 0 (by decide)
  el0 := Mapped.inScope.el0
  nonsecure := Mapped.inScope.nonsecure
  kind := .inl rfl
  plain := Mapped.inScope.plain
  s1on := s1on_kind gprData
  execEL0 := Mapped.inScope.execEL0
  aarch64 := Mapped.inScope.aarch64
  aa64el0 := Mapped.inScope.aa64el0
  noA32 := Mapped.inScope.noA32
  curSS := Mapped.inScope.curSS
  noSPE := Mapped.inScope.noSPE
  debugQuiet := Mapped.inScope.debugQuiet
  descMem := by
    intro a ha
    rw [accessOf_eacc, reads_oor _ (oorAt 0 (by decide) gprData false true)] at ha
    cases ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem eacc_set1_error {t : IsaWitness.Std.State} (regs : t.regs = s0.regs) (al : Bool)
    (v : BitVec (8 * 8)) (t' : IsaWitness.Std.State) :
    AArch64_MemSingle_set__1 (B + BitVec.ofNat 64 0) 8 eacc al false v t ≠ .ok () t' := by
  have hReads : (translate c0 (memOf t) (accessOf eacc true) (B + BitVec.ofNat 64 0)).reads = [] := by
    rw [accessOf_eacc]; exact reads_oor _ (oorAt 0 (by decide) gprData false true)
  have scope : InScope t (B + BitVec.ofNat 64 0) eacc c0 :=
    inScope_noReads eacc_scope regs hReads
  have hFaults : ∀ alt ∈ (translate c0 (memOf t) (accessOf eacc al) (B + BitVec.ofNat 64 0)).alts,
      ∃ k l, alt.outcome = .fault k l := by
    intro alt hm; rw [accessOf_eacc] at hm; exact faults_oor _ (oorAt 0 (by decide) gprData false al) alt hm
  obtain ⟨f, herr, _⟩ := memSingleSet_fault_taken_with_terminal (ReadAbortDone [] t) t _ 8 _ al false v
    (by decide) (by unfold inQuantity16; decide +kernel)
    (by rw [regs]; exact s0_memory.lse2) (by rw [regs]; exact s0_memory.noMTE2)
    (translateData_fault_taken_mem scope gprData al hFaults
      (readAbort_entry witFp (by rw [regs]; exact s0_urc.aarch64) (inv_of_regs regs) al scope (by unfold eacc dacc; rfl)))
  intro h
  rw [herr] at h
  cases h

set_option maxRecDepth 100000 in
/-- **Non-vacuous satisfiability of `S3StxrCall.exclusiveMemStore_runOK2`** on GB10's mapped witness
state `S3StoreCallsSat.s0` (`Mapped.dataBacked`), with an exclusive GPR store descriptor at `B + 0`. -/
theorem exclusiveMemStore_runOK2_sat :
    ∃ (W : Footprint) (sX u : IsaWitness.Std.State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
      (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      acc.acctype = .AccessType_GPR ∧ acc.exclusive = true ∧ acc.rcw = false ∧ acc.write = true ∧
      MemPremises u ∧ runVal (BigEndian acc.acctype) u = some false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      (inQuantity16 va n →
        ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) ∧
      (∀ (v : BitVec (n * 8)) (t t' : IsaWitness.Std.State), t.regs = u.regs →
        AArch64_MemSingle_set__1 va n acc (IsAligned__1 va n) false v t = .ok () t' → t'.tags = t.tags) := by
  refine ⟨[], s0, s0, B + BitVec.ofNat 64 0, 8, eacc, c0, witFp, s0_urc.aarch64, Mapped.dataBacked,
    s0_inv, eacc_scope, rfl, rfl, by decide +kernel, rfl, s0_memory, Mapped.dataBacked.littleEndian _,
    by decide, fun _ alt hm pa a g p hok => ?_,
    fun v t t' regs h => (eacc_set1_error regs _ v t' h).elim⟩
  rw [accessOf_eacc] at hm
  exact (noOk_oor _ (oorAt 0 (by decide) gprData false _) alt hm pa a g p hok).elim

/-- The GB10 witness is a genuine instance of `S3StxrCall.exclusiveMemStore_runOK2`. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hB, hI, hs, hg, he, hr, hwr, hm, hl, hw, hbk, htg⟩ :=
    exclusiveMemStore_runOK2_sat
  have _ := exclusiveMemStore_runOK2 hW ha hB hI hs hg he hr hwr hm 0 hl hw hbk
  trivial


end

end IsaWitness.Chip.GB10.S3StxrCallSat
