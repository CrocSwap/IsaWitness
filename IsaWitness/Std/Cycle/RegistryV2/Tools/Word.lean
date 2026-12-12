/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.LocalPolicy
public import IsaWitness.Std.Cycle.RegistryV2.WordEntry
public import IsaWitness.Std.Cycle.RegistryV2.WordResult
public import IsaWitness.Std.Cycle.RegistryV2.ClassFacts
public import IsaWitness.Std.Cycle.RegistryV2.Census

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
variable {model : String} {k : Key model} {e : Entry k} {w : BitVec 32} {s : State}
variable {census draws encProgs : (j : Key model) → Entry j → Prop}

/-- Apply the selected class without evaluating its implementation. -/
theorem wordResult (facts : ClassFacts (localPolicy census draws encProgs) k e)
    (entry : WordEntry e w s) : WordResult e w s := by
  have region : Region e.program := facts.region
  have step : Step e.program := facts.outcomes
  obtain ⟨x, hx⟩ := region.onto w entry.matchesMask entry.unreserved
  obtain ⟨c, hc, hctx⟩ := region.covers s entry.ready
  refine ⟨x, hx, fun _ hy => region.injective (hy.trans hx.symm), c, hc, hctx, ?_⟩
  intro real _ laws pc
  rw [← hx]
  unfold Step at step
  by_cases h : e.program.lawful = true
  · rw [ite_eq_left h] at step
    letI := laws h
    exact step c hc real x pc s entry.ready hctx
  · rw [ite_eq_right h] at step
    exact step c hc real x pc s entry.ready hctx

theorem registeredWord {R : Type} {snap : Snapshot (fun j : Key model => Entry j) R}
    (all : Census snap (ClassFacts (localPolicy census draws encProgs)))
    (hit : lookup snap k = some e) (entry : WordEntry e w s) :
    WordResult e w s ∧ Effects e.program ∧ census k e ∧ draws k e ∧ encProgs k e := by
  have facts := all k e hit
  exact ⟨wordResult facts entry, facts.footprint, facts.census, facts.draws, facts.encProgs⟩

end
end IsaWitness.Std.RegistryV2
