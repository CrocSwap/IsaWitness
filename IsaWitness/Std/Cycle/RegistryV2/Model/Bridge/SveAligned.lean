/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.PatternRank
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SveLaw
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Target
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.GroupSound

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail ArmFull IsaWitness.Std.Decode.SimdRouting
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

private theorem checked (p : Pattern model)
    (top : groupCert p.descriptor.mask p.descriptor.value groupCases = some .sve)
    (cert : selectTarget p.descriptor.mask p.descriptor.value none p.descriptor.seeIndex []
        sveRoutes = true) : PatternRank p := by
  intro real inst w see pin lt
  rw [group_sound pin top, sve_law real w see]
  exact rank_target sveRoutes pin (by intro j h; cases h) lt (by intro x hx; cases hx) cert

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem aligned_whilelo : PatternRank ⟨whileloKey, whilelo⟩ :=
  checked _ (by rfl) (by rfl)

private theorem aligned_cntb : PatternRank ⟨cntbKey, cntb⟩ :=
  checked _ (by rfl) (by rfl)

private theorem aligned_dup : PatternRank ⟨dupKey, dup⟩ :=
  checked _ (by rfl) (by rfl)

private theorem aligned_ptrue : PatternRank ⟨ptrueKey, ptrue⟩ :=
  checked _ (by rfl) (by rfl)

private theorem aligned_ld1bBr : PatternRank ⟨ld1bBrKey, ld1bBr⟩ :=
  checked _ (by rfl) (by rfl)

private theorem aligned_ld1bBi : PatternRank ⟨ld1bBiKey, ld1bBi⟩ :=
  checked _ (by rfl) (by rfl)

private theorem aligned_st1bBr : PatternRank ⟨st1bBrKey, st1bBr⟩ :=
  checked _ (by rfl) (by rfl)

private theorem aligned_st1bBi : PatternRank ⟨st1bBiKey, st1bBi⟩ :=
  checked _ (by rfl) (by rfl)

theorem pattern_rank {p : Pattern model} (hp : p ∈ patterns) : PatternRank p := by
  simp only [patterns, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact aligned_whilelo
  · exact aligned_cntb
  · exact aligned_dup
  · exact aligned_ptrue
  · exact aligned_ld1bBr
  · exact aligned_ld1bBi
  · exact aligned_st1bBr
  · exact aligned_st1bBi

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
