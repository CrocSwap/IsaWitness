/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FetchOnly

/-! A nonempty walk and fetch, with a nonempty singleton execution predicate. -/
public section
namespace IsaWitness.Release.Export.D2049.FetchOnlyW
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

private def sample : HwTrace :=
  ⟨[.memRead 0 8 none (.AK_ttw ()) false, .memRead 8 4 none (.AK_ifetch ()) false],
    ∅, fun _ => 0, True⟩

private theorem ok : ∀ e ∈ sample.log, FetchOnly e := by
  simp [sample, FetchOnly, Thread.armCls]

theorem w_covered : ∃ e, FetchOnly e :=
  ⟨.memRead 8 4 none (.AK_ifetch ()) false, fetchOnly_scope.2.1⟩

theorem w_log : ∃ es : List Sail.ConcurrencyInterfaceV1.Event, ∀ e ∈ es, FetchOnly e :=
  ⟨sample.log, ok⟩

theorem w_realizes : ∃ (_ : Variant) (x : HwTrace), ∀ e ∈ x.log, FetchOnly e :=
  ⟨Variant.el0Mixed, sample, ok⟩

theorem w_conforms : ∃ (_ : ChipMemConfig) (E : Conformance.HwTrace → Prop),
    ∀ tr, E tr → ∃ x : HwTrace, tr = toIface x ∧ ∀ e ∈ x.log, FetchOnly e := by
  refine ⟨⟨Variant.el0Mixed, ?_⟩, (· = toIface sample), fun _ eq => ⟨sample, eq, ok⟩⟩
  simp [Variant.Admissible, Variant.el0Mixed, Variant.el0Default]

end IsaWitness.Release.Export.D2049.FetchOnlyW
