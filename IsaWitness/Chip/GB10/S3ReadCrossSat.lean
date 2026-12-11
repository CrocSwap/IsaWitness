/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.S3OorWitness
public import IsaWitness.Std.Cycle.Proof.S3ReadCross
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal

/-!
# Satisfiability of the crossing byte-by-byte read obligations (`S3ReadCross`)

The witness is burn-5's out-of-range-VA state (`S3OorWitness`): a 2-byte EL0 load at `B + 15` crossing the
16-byte quantity, from the GB10 mapped state `s0`. Each byte read's walk faults at level 0 without reading memory,
so from every state with the call registers the byte read takes the data abort (`read1_error`). The per-lane
backing premise is vacuous (no walk outcome is `ok`) and the per-lane tags premise holds because no lane completes.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Chip.GB10.CycleL2Sat IsaWitness.Chip.GB10.S3StoreCallsSat
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Chip.GB10.S3ReadCrossSat
set_option autoImplicit false

/-- A plain GPR load descriptor of the mapped state's descriptor. -/
private noncomputable def racc : AccessDescriptor :=
  { Mapped.wAcc false with acctype := .AccessType_GPR, read := true, write := false, relsc := false }

set_option maxRecDepth 100000 in
private theorem raccData : DataLoadAcc racc where
  data := .inl rfl
  write := rfl
  read := rfl
  plain := by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem raccNotOrdered : (racc.acqsc || racc.acqpc || racc.relsc) = false := by decide +kernel

private theorem raccOor (k : Nat) (hk : k < 32) (al : Bool) :
    c0.vaOutOfRange (accessOf racc al) (B + BitVec.ofNat 64 k) = true := by
  rw [oor_fetch _ (b := accessOf (dacc .AccessType_GPR false) true) (by unfold accessOf racc dacc; rfl)]
  exact (oor_B k hk).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem raccScope (k : Nat) (hk : k < 32) : InScope s0 (B + BitVec.ofNat 64 k) racc c0 where
  cfg := cfg_B k hk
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
    rw [reads_oor _ (raccOor k hk true)] at ha
    cases ha

/-- **No byte read at `B + k` completes**, from any state with the call state's registers. -/
private theorem read1_error {t : State} (regs : t.regs = s0.regs) (k : Nat) (hk : k < 32) (al : Bool)
    (v : BitVec (1 * 8)) (t' : State) :
    AArch64_MemSingle_read (B + BitVec.ofNat 64 k) 1 racc al t ≠ .ok v t' := by
  have scope : InScope t (B + BitVec.ofNat 64 k) racc c0 :=
    inScope_noReads (raccScope k hk) regs (reads_oor _ (raccOor k hk true))
  obtain ⟨f, herr, _⟩ := memSingleRead_fault_taken_with_terminal (ReadAbortDone [] t) t _ 1 racc al false
    (Or.inl rfl) (inQuantity16_of_aligned (Or.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl))
    (by rw [regs]; exact s0_memory.lse2) (by rw [regs]; exact s0_memory.noMTE2)
    (translateData_fault_taken_mem scope raccData.data al (faults_oor _ (raccOor k hk al))
      (readAbort_entry witFp (by rw [regs]; exact s0_urc.aarch64) (inv_of_regs regs) al scope rfl))
  intro h
  unfold AArch64_MemSingle_read at h
  simp only [Functor.map, EStateM.map, herr] at h
  cases h

private theorem lane15 (i : Nat) (hi : i < 2) :
    (B + BitVec.ofNat 64 15) + BitVec.ofNat 64 i = B + BitVec.ofNat 64 (15 + i) := by
  match i, hi with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel

private theorem crosses15 : ¬ inQuantity16 (B + BitVec.ofNat 64 15) 2 := by unfold inQuantity16; decide +kernel

public section

end


end IsaWitness.Chip.GB10.S3ReadCrossSat
