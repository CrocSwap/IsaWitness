/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.T3NLaunchMem
/-!
# IsaWitness.Release.Export.D2049.T3NLaunchW

D2049 joint witnesses for `T3NLaunchMem`. `layout`: VA 0 has a configuration at `launch`
(`total`). `backed`: PA 0 is in the table pages.
-/
@[expose] public section
namespace IsaWitness.Release.Export.D2049.T3NLaunchW
open IsaWitness.Release.Export.T3NLaunch IsaWitness.Std.Translate
set_option autoImplicit false

theorem w_layout : ∃ (va : BitVec 64) (c : Cfg), cfgAt launch va = some c := by
  obtain ⟨c, h⟩ := Option.isSome_iff_exists.mp (total 0#64)
  exact ⟨0#64, c, h⟩

theorem w_backed : ∃ (x : Nat), x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000) :=
  ⟨0, .inl (by decide)⟩

end IsaWitness.Release.Export.D2049.T3NLaunchW
