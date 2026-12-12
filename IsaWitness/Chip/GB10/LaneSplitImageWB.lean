/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.LaneSplitImage
import all IsaWitness.Chip.GB10.LaneSplitImage
public import IsaWitness.Std.UserView.Leak.Internal.Leak.WBMapTranslate
public import IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.ChainWalk.Defs
import all IsaWitness.Chip.GB10.S3StoreOkSat
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.LaneSplit
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 650000

private theorem imageWB : WBMap image := by
  intro va c hc ac hf _ alt ha pa a ng gp ho
  have layout : ChainLayout c (memOf image) tbM tbM 0x20000 := by
    rcases LaneSplit.cfg_half va with h | h <;> rw [h] at hc
    · have := chain_lo; rw [hc] at this; exact LaneSplit.layout_of_ok c this
    · have := chain_hi; rw [hc] at this; exact LaneSplit.layout_of_ok c this
  obtain ⟨r, level, addr, d, t, _, hw, rfl⟩ := ok_alt_src ha ho
  obtain ⟨rfl, rfl, rfl⟩ := (walk_good layout va).2 level addr d t (by rw [hw])
  simp only [okAltOf, Outcome.ok.injEq] at ho
  obtain ⟨_, rfl, _⟩ := ho
  have cache : c.dcache = true ∧ c.mair = 0x000000040044ffff#64 ∧ c.ee = false := by
    have htest : ∀ v ∈ [0#64, 0xFFFF000000000000#64],
        (cfgAt image v).any (fun k => k.dcache && k.mair == 0x000000040044ffff#64 && !k.ee) = true := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> decide +kernel
    rcases LaneSplit.cfg_half va with h | h <;> rw [h] at hc
    · have H := htest 0#64 (by simp)
      simpa only [hc, Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] using H
    · have H := htest 0xFFFF000000000000#64 (by simp)
      simpa only [hc, Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] using H
  rw [imageMem, cache.2.2]
  simp only [Cfg.attrs, hf, cache.1, cache.2.1, Bool.false_eq_true, ↓reduceIte]
  decide +kernel

end IsaWitness.Chip.GB10.LaneSplit
