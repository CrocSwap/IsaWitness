/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.L1ReadinessWitnesses
public import IsaWitness.Std.UserView.Leak.FlatV1
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs

/-!
# Satisfiability of the A27 store premise (`WriteReady`)

An aligned 8-byte EL0 store to `va = 0` on the GB10 mapped state meets `WriteReady`: every byte is in translation
scope with the same configuration, the write plan exists and avoids MMIO and the walked descriptors, and the
state is little-endian.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Chip.GB10.TranslateScope IsaWitness.Chip.GB10.StoreWitness

namespace IsaWitness.Chip.GB10.FlatV1Sat
set_option autoImplicit false

private theorem bit55 (i : Nat) (hi : i < 8) : (0#64 + BitVec.ofNat 64 i).getLsbD 55 = (0#64).getLsbD 55 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem reads_same : (List.range 8).all (fun i =>
    (translate mappedCfg mappedMem (accessOf storeAcc true) (0#64 + BitVec.ofNat 64 i)).reads ==
      (translate mappedCfg mappedMem (accessOf storeAcc true) 0#64).reads) = true := by
  decide +kernel

private theorem byteScope (i : Nat) (hi : i < 8) : InScope mappedState (0#64 + BitVec.ofNat 64 i) storeAcc mappedCfg where
  cfg := by rw [UserView.cfgAt_sameVARange mappedState _ 0#64 (bit55 i hi)]; exact mappedCfg_eq
  el0 := gb10_inScope_store.el0
  nonsecure := gb10_inScope_store.nonsecure
  kind := gb10_inScope_store.kind
  plain := gb10_inScope_store.plain
  s1on := gb10_inScope_store.s1on
  execEL0 := gb10_inScope_store.execEL0
  aarch64 := gb10_inScope_store.aarch64
  aa64el0 := gb10_inScope_store.aa64el0
  noA32 := gb10_inScope_store.noA32
  curSS := gb10_inScope_store.curSS
  noSPE := gb10_inScope_store.noSPE
  debugQuiet := gb10_inScope_store.debugQuiet
  descMem := fun a ha => by
    have h := List.all_eq_true.mp reads_same i (List.mem_range.mpr hi)
    rw [memOf_mapped, beq_iff_eq.mp h] at ha
    rw [← memOf_mapped] at ha
    exact gb10_inScope_store.descMem a ha

public section

/-- **`WriteReady` is satisfiable**: the aligned 8-byte EL0 store to `0` on the GB10 mapped state. -/
theorem gb10_writeReady : Leak.WriteReady mappedState 0#64 storeAcc 8 false false :=
  ⟨mappedCfg, storePlan, gb10_inScope_store, Chip.GB10.gb10_data_store_acc, gb10_memPremises,
    by decide, by simp, byteScope, storePlan_eq, Chip.GB10.gb10_store_plan_ok, gb10_littleEndian,
    fun _ => by decide +kernel, by decide, by decide⟩

/-- Negative control: a 3-byte access is no `WriteReady` access (sizes are 1, 2, 4, 8, 16). -/
theorem writeReady_size_control : ¬ Leak.WriteReady mappedState 0#64 storeAcc 3 false false := by
  rintro ⟨_, _, _, _, _, hsize, _⟩
  omega

/-- Negative control: an upper-half (bit 55 set) address is no `WriteReady` access. -/
theorem writeReady_upper_control : ¬ Leak.WriteReady mappedState (BitVec.ofNat 64 (2 ^ 55)) storeAcc 8 false false := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hlow⟩

end

end IsaWitness.Chip.GB10.FlatV1Sat
