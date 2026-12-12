/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.PinnedFacts
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Preserve
public import IsaWitness.Std.Cycle.RegistryV2.WordResult

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.RegistryV2.Sve

variable {f : Form} {w : FormWitness f} {s : State}

theorem legacy_lookup (hit : fullInventory f = some w) :
    lookup (both pinnedGroup fullInventory bundle) (legacyKey pinnedGroup f) =
      some (legacyEntry pinnedGroup f w) := by
  unfold both
  rw [installed_lookup (legacyKey_injective pinnedGroup), hit]
  rfl

/-- Apply the registered step at the given V1 fields and case. This is a
program theorem, with no assertion that arbitrary fields win classifier priority. -/
theorem legacy_step (hit : fullInventory f = some w) (hs : UserReady f s)
    {c : Case w.spec.Fields} (hc : c ∈ w.spec.cases) (ctx : c.ctx.Holds s.regs)
    (real : Type) [SailReal real] (laws : w.spec.lawful = true → SailReal.Laws real)
    (fields : w.spec.Fields) (pc : Int) :
    (__DecodeA64 (real := real) pc (w.spec.encode fields) : SailM Unit) s =
      (c.prog real fields).run s := by
  have step : Step (legacyEntry pinnedGroup f w).program :=
    (pinned_facts _ _ (legacy_lookup hit)).outcomes
  have ready := (ready_iff model (pinnedGroup f)).mpr hs
  unfold Step at step
  split at step
  · rename_i h
    letI := laws h
    exact step c hc real fields pc s ready ctx
  · exact step c hc real fields pc s ready ctx

/-- Recover the exact installed payload, its effects and a covered run at
the original encoded fields. No additional unreserved-cube premise. -/
theorem legacy_run (hit : fullInventory f = some w) (hs : UserReady f s)
    (fields : w.spec.Fields) :
    lookup (both pinnedGroup fullInventory bundle) (legacyKey pinnedGroup f) =
      some (legacyEntry pinnedGroup f w) ∧
    Effects (legacyEntry pinnedGroup f w).program ∧
    WordResult (legacyEntry pinnedGroup f w) (w.spec.encode fields) s := by
  have key := legacy_lookup hit
  have facts := pinned_facts _ _ key
  have region : Region (legacyEntry pinnedGroup f w).program := facts.region
  obtain ⟨c, hc, ctx⟩ := region.covers s ((ready_iff model (pinnedGroup f)).mpr hs)
  exact ⟨key, facts.footprint, fields, rfl, fun _ eq => region.injective eq,
    c, hc, ctx, fun real _ laws _ => legacy_step hit hs hc ctx real laws fields _⟩

end
end IsaWitness.Std.RegistryV2.Bind
