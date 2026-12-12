/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.ReadableLeaf
public import IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import IsaWitness.Std.Arch.Fetch.FetchWord
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SplitStore
set_option autoImplicit false
set_option maxRecDepth 50000

open IsaWitness.Std.Release IsaWitness.Std.UserView
set_option maxHeartbeats 1200000

private def checkLeaf (c : Cfg) (m : PhysMem) (x : BitVec 64) : Bool :=
  !c.vaOutOfRange readAccess x &&
    match (c.walkFrom m x 4 c.startLevel c.tableBase0 {}).2 with
    | .ok (_, _, d, t) => (c.el0Perms t d.toNat).r
    | .error _ => false

private theorem four_leaves {s : State} {c : Cfg} (pc : s.regs._PC = 0#64)
    (hc : cfgAt s 0#64 = some c)
    (test : ∀ i : Fin 4, checkLeaf c (memOf s) (BitVec.ofNat 64 i.val) = true) :
    ∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val) := by
  intro i
  rw [pc, BitVec.zero_add]
  intro d hd
  have bit : ∀ j : Fin 4, (BitVec.ofNat 64 j.val).getLsbD 55 = (0#64).getLsbD 55 := by decide +kernel
  rw [cfgAt_sameVARange _ _ _ (bit i), hc] at hd
  cases hd
  have h := test i
  unfold checkLeaf at h
  obtain ⟨valid, leaf⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨by simpa using valid, ?_⟩
  intro reads l a desc t hw
  rw [hw] at leaf
  exact leaf

public theorem readable_leaf_sat :
    ∃ s, DataMemoryBacked s ∧ ∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val) := by
  refine ⟨s1, dataBacked, four_leaves (s := s1) rfl cfg_eq ?_⟩
  rw [memOf_st]
  decide +kernel

end IsaWitness.Chip.GB10.SplitStore

