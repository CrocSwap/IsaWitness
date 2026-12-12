/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Partition
public import IsaWitness.Std.Cycle.RegistryV2.Bind.ScopedDecoder
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Retry

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

private theorem source_iff (q : RetryQuery) (out : Option Form) :
    retryDecoder.source q out ↔ retryDecoder.select q = out := by
  cases q with
  | initial w => rw [select_initial]; rfl
  | above w i => rw [select_above]; rfl

theorem paths (q : RetryQuery) (out : Option (Key model)) :
    (keyedDecoder Empty pinnedGroup true).source q out ↔
      (keyedDecoder Empty pinnedGroup true).select q = out := by
  simp only [keyedDecoder, source_iff, ite_true]
  cases h : retryDecoder.select q with
  | none => simp [eq_comm]
  | some f => simp [eq_comm]

theorem scoped_partition : DecoderPartitionSound scopedDecoder := by
  refine ⟨fun x => paths x.query, ?_⟩
  intro x noneHit
  obtain ⟨k, hk⟩ := x.hit
  have eq := ((paths x.query none).mp noneHit).symm.trans ((paths x.query _).mp hk)
  cases eq

end Bind

end
end IsaWitness.Std.RegistryV2
