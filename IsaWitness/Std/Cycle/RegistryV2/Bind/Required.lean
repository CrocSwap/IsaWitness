/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.ScopedProof

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

open IsaWitness.Std.Cycle.Proof

/-- Removing any enabled registration, even by replacing it with an explicit
but unapproved exclusion, breaks source coverage. This holds for an arbitrary
replacement snapshot, without a local-census assumption. -/
theorem required {k : Key model} {e : Entry k}
    (old : lookup (scopedInventory fullInventory bundle) k = some e)
    {other : Snapshot (fun j : Key model => Entry j) Omission}
    (missing : lookup other k = none) : ¬ Coverage scopedDecoder other := by
  intro cover
  obtain ⟨x, source⟩ := scoped_realized k e old
  have hit := (scoped_partition.exactPath x _).mp source
  have ok : k ≠ omitted :=
    (present_iff (q := x.query) hit).mp ⟨e, (scoped_lookup k).symm.trans old⟩
  rcases cover x k hit with ⟨p, hp⟩ | ⟨_, _, approved⟩
  · rw [missing] at hp
    cases hp
  · exact ok approved

private theorem missing_slot {k : Key model} {q : RetryQuery}
    (hit : (keyedDecoder Empty pinnedGroup true).select q = some k)
    {other : Snapshot (fun j : Key model => Entry j) Omission} (missing : other k = none) :
    ¬ Coverage scopedDecoder other := by
  intro cover
  let x : Classified := ⟨q, k, (paths q _).mpr hit⟩
  rcases cover x k hit with ⟨p, hp⟩ | ⟨r, hr, _⟩
  · rw [lookup_iff, missing] at hp
    cases hp
  · rw [missing] at hr
    cases hr

/-- The named inherited exclusion itself remains mandatory. -/
theorem omission_required {other : Snapshot (fun j : Key model => Entry j) Omission}
    (missing : other omitted = none) : ¬ Coverage scopedDecoder other :=
  missing_slot (old_query Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary») missing

end Bind

end
end IsaWitness.Std.RegistryV2
