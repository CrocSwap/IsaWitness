/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SplitStoreDisjoint
public import IsaWitness.Chip.GB10.SplitStoreChain
import IsaWitness.Std.Arch.Fetch.FetchWord
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.SplitStoreDisjoint
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SplitStore
set_option autoImplicit false
set_option maxRecDepth 50000

private theorem split_offset {x : BitVec 64} {pa : Nat} (hp : el0ReadPA? (st false) x = some pa) :
    pa = 0x20000 + x.toNat % 2^56 := by
  obtain ⟨c, hc, a, ha, attrs, ng, gp, ok⟩ := split_pa hp
  have L := split_layout hc
  obtain ⟨hlo, hpa⟩ := chain_low L ha ok
  obtain ⟨_, _, _, _, _, good, _⟩ := ok_alt_src ha ok
  have low : upperHalf x = false := by
    cases h : upperHalf x with
    | false => rfl
    | true =>
      have off : (cfgAt (st false) 0xffff000000000000#64).any (fun d => d.e0pd) = true := by decide +kernel
      rw [← UserView.cfgAt_sameVARange _ x 0xffff000000000000#64 (by change upperHalf x = _; rw [h]; decide), hc] at off
      have he : c.e0pd = true := off
      simp [he] at good
  have ia := (chainLayout_iff.mp L).2.1
  have valid : c.vaOutOfRange UserView.readAccess x = false := by
    simpa [Bool.or_eq_true] using (show c.vaOutOfRange UserView.readAccess x ≠ true from
      fun h => good (by simp [h]))
  have top : c.addrTop UserView.readAccess = 55 ∨ c.addrTop UserView.readAccess = 63 := by
    unfold Cfg.addrTop
    split <;> first | simp | split <;> simp
  rcases top with ht | ht <;>
    simp [Cfg.vaOutOfRange, ht, ia, low, field, Nat.shiftRight_eq_div_pow] at valid <;> omega

private theorem split_inj (S : BitVec 64 → Prop) : El0PAInjOn (st false) S := by
  intro x _ y pa hx hy
  exact Nat.add_left_cancel ((split_offset hy).symm.trans (split_offset hx))

public theorem split_map_sat :
    ∃ s, DescDisjoint s ∧ DataMemoryBacked s ∧ El0PAInjOn s (fun _ => True) :=
  ⟨st false, split_disjoint, dataBacked, split_inj _⟩

end IsaWitness.Chip.GB10.SplitStore

