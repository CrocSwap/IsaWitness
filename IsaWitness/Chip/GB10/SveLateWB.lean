/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Std.UserView.Leak.Internal.Leak.WBMapTranslate
public import IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.ChainWalk.Defs
import all IsaWitness.Chip.GB10.S3StoreOkSat

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.SveLate
set_option autoImplicit false
set_option maxRecDepth 20000

private theorem mappedWB {word : BitVec 32} : WBMap (SveWordExample.st word) := by
  intro va c hc ac hf _ alt ha pa a ng gp ho
  have layout : ChainLayout c (memOf (SveWordExample.st word)) tbM tbM 0x20000 := by
    rcases SveWordExample.cfg_half (u := word) va with h | h <;> rw [h] at hc
    · have := SveWordExample.chain_lo (u := word); rw [hc] at this; exact SveWordExample.layout_of_ok c this
    · have := SveWordExample.chain_hi (u := word); rw [hc] at this; exact SveWordExample.layout_of_ok c this
  obtain ⟨r, level, addr, d, t, _, hw, rfl⟩ := ok_alt_src ha ho
  obtain ⟨rfl, rfl, rfl⟩ := (walk_good layout va).2 level addr d t (by rw [hw])
  simp only [okAltOf, Outcome.ok.injEq] at ho
  obtain ⟨_, rfl, _⟩ := ho
  have cache : c.dcache = true ∧ c.mair = 0x000000040044ffff#64 ∧ c.ee = false := by
    have htest : ∀ v ∈ [0#64, 0xFFFF000000000000#64],
        (cfgAt (SveWordExample.st word) v).any (fun k => k.dcache && k.mair == 0x000000040044ffff#64 && !k.ee) = true := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rw [Translate.Proof.cfgAt_regs_only (SveWordExample.st 0xe400e000#32) (SveWordExample.st word) _ rfl]
      rcases hv with rfl | rfl <;> decide +kernel
    rcases SveWordExample.cfg_half (u := word) va with h | h <;> rw [h] at hc
    · have H := htest 0#64 (by simp)
      simpa only [hc, Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] using H
    · have H := htest 0xFFFF000000000000#64 (by simp)
      simpa only [hc, Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] using H
  rw [SveWordExample.memOf_st, cache.2.2]
  have same : readDesc (fun x => (lookupList (SveWordExample.descs word) x).getD 0) false (tbM 3) =
      readDesc (fun x => (lookupList (SveFetchExample.descs false) x).getD 0) false (tbM 3) := by
    apply readDesc_congr
    intro i hi
    rw [SveWordExample.below _ _ (by have h : tbM 3 = 0x3000 := rfl; omega)]
  rw [same]
  simp only [Cfg.attrs, hf, cache.1, cache.2.1, Bool.false_eq_true, ↓reduceIte]
  decide +kernel

private theorem wb {word : BitVec 32} {s : State} (cfg : ∀ va, cfgAt s va = cfgAt CntbRegistry.start va)
    (hm : s.mem = (SveWordExample.st word).mem) : WBMap s := by
  intro va c hc ac hf hw alt hal pa a ng gp ho
  have me : memOf s = memOf (SveWordExample.st word) := by unfold memOf; rw [hm]
  rw [me] at hal
  have ce : cfgAt (SveWordExample.st word) va = cfgAt CntbRegistry.start va :=
    Ld1bRegistry.cfg_setup 1 0 (-1) (some 123) rfl va
  exact mappedWB va c (ce.trans ((cfg _).symm.trans hc)) ac hf hw alt hal pa a ng gp ho

end IsaWitness.Chip.GB10.SveLate
