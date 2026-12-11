/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.TranslateScope
public import IsaWitness.Std.Arch.Memory.Internal.StoreProof
public import IsaWitness.Std.Arch.Memory.Internal.StoreLocal

@[expose] public section

/-!
# GB10: a store witness (store package, wmm-1)

On the mapped GB10 witness state `mappedState` (the evidence-backed VHE register file with a level-0 table and a
level-1 block descriptor `0x40000741`: EL0 read/write, Access flag set), an EL0 `STR Xt, [0]` (8 bytes, aligned)
satisfies every premise of `StoreGPRAligned` (S2a). The premises on the concrete state are decided by the kernel
(`decide +kernel`); the store's result follows from `storeGPRAligned_holds`. The write plan puts byte `i` at
`0x40000000 + i`, with no leaf update (the descriptor is already accessed and writable).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Chip.GB10.TranslateScope

namespace IsaWitness.Chip.GB10.StoreWitness

set_option autoImplicit false

/-- A NonSecure EL0 plain data write. -/
def storeAcc : AccessDescriptor :=
  { scopeAcc with
    read := false
    write := true
    exclusive := false
    atomicop := false
    acqsc := false
    acqpc := false
    relsc := false
    rcw := false }

theorem storeAcc_store : StoreAcc storeAcc := ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `InScope` for the write: every field but the access's read/write flags is the read witness's. -/
theorem gb10_inScope_store : InScope mappedState 0#64 storeAcc mappedCfg where
  cfg := mappedCfg_eq
  el0 := rfl
  nonsecure := rfl
  kind := Or.inl rfl
  plain := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  s1on := gb10_inScope_mapped.s1on
  execEL0 := gb10_inScope_mapped.execEL0
  aarch64 := gb10_inScope_mapped.aarch64
  aa64el0 := gb10_inScope_mapped.aa64el0
  noA32 := gb10_inScope_mapped.noA32
  curSS := gb10_inScope_mapped.curSS
  noSPE := gb10_inScope_mapped.noSPE
  debugQuiet := gb10_inScope_mapped.debugQuiet
  descMem := fun a ha => gb10_inScope_mapped.descMem a
    (by rwa [reads_acc_irrel _ _ (accessOf storeAcc true) (accessOf scopeAcc true) _ rfl] at ha)

theorem gb10_memPremises : MemPremises mappedState where
  lse2 := by decide +kernel
  noMTE2 := by decide +kernel
  noAlignCheck := by decide +kernel

theorem gb10_littleEndian : runVal (BigEndian storeAcc.acctype) mappedState = some false := by decide +kernel

/-- The write plan with the descriptor memory as a total function (the kernel reduces this form). -/
noncomputable def planM : Option (List (Nat × Option LeafUpdate)) :=
  (List.range 8).mapM fun i => (cfgAt mappedState (0#64 + BitVec.ofNat 64 i)).bind fun c =>
    okResult (translate c mappedMem { fetch := false, read := false, write := true, aligned := true }
      (0#64 + BitVec.ofNat 64 i))

theorem writePlan_eq : writePlan mappedState 0#64 8 = planM := by
  unfold writePlan writeAt? planM
  rw [memOf_mapped]
  rfl

theorem planM_isSome : planM.isSome = true := by decide +kernel

/-- The write plan of the witness store. -/
noncomputable def storePlan : List (Nat × Option LeafUpdate) := planM.get planM_isSome

theorem storePlan_eq : writePlan mappedState 0#64 8 = some storePlan := by
  rw [writePlan_eq]; exact (Option.some_get _).symm

/-- Byte `i` goes to physical address `0x40000000 + i`. -/
theorem storePlan_pas : storePlan.map Prod.fst = (List.range 8).map (0x40000000 + ·) := by decide +kernel

/-- No byte needs a leaf update (the Access flag is set and the block is writable). -/
theorem storePlan_noUpdate : storePlan.all (fun p => p.2.isNone) = true := by decide +kernel

theorem storePlan_ok : storePlan.all (fun p => !isMMIO p.1 && decide (p.1 + 1 < 2 ^ 56)) = true := by
  decide +kernel

theorem storePlan_desc : (List.range 8).all (fun i => match cfgAt mappedState (0#64 + BitVec.ofNat 64 i) with
    | none => true
    | some c' => (translate c' mappedMem (accessOf storeAcc true) (0#64 + BitVec.ofNat 64 i)).reads.all fun a =>
        (List.range 8).all fun j => storePlan.all fun p => p.1 != a + j) = true := by
  decide +kernel

/-- **GB10 store witness.** An aligned 8-byte EL0 store of any `v` to `va = 0` on the mapped GB10 state succeeds:
PSTATE and every translation configuration are kept, and memory is the plan's bytes written in order. -/
theorem gb10_store_witness (v : BitVec 64) :
    ∃ s', Mem_set__2 0#64 8 storeAcc false false v mappedState = .ok () s' ∧
      s'.regs.PSTATE = mappedState.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt mappedState x) ∧
      s'.mem = (storePlan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate mappedCfg.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * 8)).extractLsb' (8 * i) 8)) mappedState.mem := by
  have hok := List.all_eq_true.mp storePlan_ok
  obtain ⟨s', h1, -, h3, h4, h5, -⟩ := storeGPRAligned_holds mappedState 0#64 storeAcc 8 false v mappedCfg
    storePlan gb10_inScope_store storeAcc_store gb10_memPremises (by decide) (by decide) (by unfold inQuantity16; decide +kernel)
    storePlan_eq
    (fun p hp => by have := hok p hp; simp only [Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.1)
    (fun p hp => by have := hok p hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact Nat.le_of_lt this.2)
    (by
      intro i hi c' hc a ha j hj p hp
      have := List.all_eq_true.mp storePlan_desc i (List.mem_range.mpr hi)
      rw [hc, memOf_mapped] at *
      simp only [List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at this
      exact this a ha j hj p hp)
    gb10_littleEndian rfl
  exact ⟨s', h1, h3, h4, h5⟩


end IsaWitness.Chip.GB10.StoreWitness
