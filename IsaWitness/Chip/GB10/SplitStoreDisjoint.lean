/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.Cycle.ChainWalk
public import IsaWitness.Chip.GB10.S3StoreOkSat
public import IsaWitness.Std.Arch.Fetch.FetchReadAgree
import all IsaWitness.Std.Cycle.ChainWalk.Defs
import all IsaWitness.Chip.GB10.S3StoreOkSat
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SplitStore
set_option autoImplicit false
set_option maxRecDepth 50000

private theorem split_layout {y : BitVec 64} {c : Cfg} (hc : cfgAt (st false) y = some c) :
    ChainLayout c (memOf (st false)) tbM tbM 0x20000 := by
  rcases cfg_half (u := false) y with h | h <;> rw [h] at hc
  · have := chainOk_lo; rw [hc] at this; exact layout_of_ok c this
  · have := chainOk_hi; rw [hc] at this; exact layout_of_ok c this

private theorem split_pa {x : BitVec 64} {pa : Nat} (hp : el0ReadPA? (st false) x = some pa) :
    ∃ c, cfgAt (st false) x = some c ∧
      ∃ a ∈ (translate c (memOf (st false)) UserView.readAccess x).alts,
        ∃ attrs ng gp, a.outcome = .ok pa attrs ng gp := by
  unfold el0ReadPA? at hp
  cases hc : cfgAt (st false) x with
  | none => simp [hc] at hp
  | some c =>
    rw [hc] at hp
    change (okResult (translate c (memOf (st false)) UserView.readAccess x)).bind
      (fun p => some p.1) = some pa at hp
    cases h : okResult (translate c (memOf (st false)) UserView.readAccess x) with
    | none => rw [h] at hp; contradiction
    | some r =>
      obtain ⟨p, u⟩ := r
      rw [h] at hp
      cases hp
      obtain ⟨attrs, ng, gp, ha⟩ := UserView.okResult_some h
      refine ⟨c, rfl, ⟨.ok p attrs ng gp, u⟩, ?_, attrs, ng, gp, rfl⟩
      rw [ha]; exact List.mem_singleton_self _

private theorem split_disjoint : DescDisjoint (st false) := by
  intro x y c pa hc hp a ha i hi
  obtain ⟨d, hd, b, hb, _, _, _, ok⟩ := split_pa hp
  have hpage := chain_ok_page (split_layout hd) hb ok
  obtain ⟨l, hl, _, bound, _⟩ := chain_reads (split_layout hc) _ y a ha
  unfold tbM at bound
  omega

public theorem split_disjoint_sat : ∃ s, DescDisjoint s ∧ DataMemoryBacked s :=
  ⟨st false, split_disjoint, dataBacked⟩

end IsaWitness.Chip.GB10.SplitStore

