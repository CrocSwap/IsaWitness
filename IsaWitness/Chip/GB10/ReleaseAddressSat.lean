/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReadableStartSat
import all IsaWitness.Chip.GB10.ReadableStartSat
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.Cycle.ChainWalk
public import IsaWitness.Chip.GB10.SplitStoreChain
public import IsaWitness.Std.Arch.Fetch.FetchReadAgree
import all IsaWitness.Std.Cycle.ChainWalk.Defs
import IsaWitness.Std.Arch.Fetch.FetchWord
public import IsaWitness.Chip.GB10.ReadableLeafSat
public import IsaWitness.Std.Release.Premises.ApiV2357S
public import IsaWitness.Chip.GB10.W11CfgScopeSatT
import all IsaWitness.Chip.GB10.ReadableLeafSat
import all IsaWitness.Chip.GB10.W11CfgScopeSatT
import all IsaWitness.Chip.GB10.W11TdccRegs
import all IsaWitness.Chip.GB10.W11TdccMapped
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Proof.S3Word357Defs
import all IsaWitness.Std.Cycle.Proof.S3Word357FetchDefs
import all IsaWitness.Std.Cycle.Proof.S3LandScopeWords
import all IsaWitness.Std.Cycle.Proof.S3PmxevReadScope
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3W11CfgAtoms
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Chip.GB10.W11TdccL2Sat IsaWitness.Chip.GB10.W11TdccL2Sat.Mapped
namespace IsaWitness.Chip.GB10.SplitStore
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000

private theorem split_layout {y : BitVec 64} {c : Cfg} (hc : cfgAt (st false) y = some c) :
    ChainLayout c (memOf (st false)) tbM tbM 0x20000 := by
  rcases cfg_half (u := false) y with h | h <;> rw [h] at hc
  · have := chainOk_lo (u := false); rw [hc] at this; exact layout_of_ok c this
  · have := chainOk_hi (u := false); rw [hc] at this; exact layout_of_ok c this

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

/-- The four readable instruction bytes, scoped configuration and a release
start with canonical inventory hold simultaneously on the mapped ADD state. -/
public theorem release_address_sat :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      L1CycleStartPremises357S fullInventory s c acc ∧ CfgScope s ∧
      DescDisjoint s ∧ El0PAInjOn s (fun _ => True) ∧
      (∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val)) := by
  have h : S3Hyp fullInventory (Mapped.st false) (Mapped.wCfg false) (Mapped.wAcc false) :=
    { toS3HypBase := mapped_baseT, hdataBacked := Mapped.dataBacked }
  refine ⟨_, _, _, L1CycleStartPremises357S.ofS3Hyp h ?_, ?_, split_disjoint, split_inj _, readable_code⟩
  · intro alt halt pa a g p hok
    rw [Mapped.wordOf halt hok]
    unfold WordOK357S regFields357S read357S write357S NotImpDefEnc SysImpOut NotPmxevCntrEnc
      NotDbgTempxtEnc NotGicTempxtEnc NotPmuTempxtEnc
    decide +kernel
  · unfold CfgScope
    decide +kernel

end IsaWitness.Chip.GB10.SplitStore
