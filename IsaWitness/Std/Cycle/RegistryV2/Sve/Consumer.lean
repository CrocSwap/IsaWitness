/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Coverage
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Census
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Word

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

namespace Sve

variable {R : Type} {base : Snapshot (fun k : Key model => Entry k) R}

variable {census draws encProgs : (k : Key model) → Entry k → Prop}

theorem leaf {k : Key model} {d : Descriptor k} (p : Program d)
    (region : Region p) (effects : Effects p) (step : Step p)
    (hc : census k ⟨d, p⟩) (hd : draws k ⟨d, p⟩) (he : encProgs k ⟨d, p⟩) :
    ClassFacts (localPolicy census draws encProgs) k ⟨d, p⟩ :=
  ⟨region, effects, step, hc, hd, he⟩

theorem empty {A : (k : Key model) → Entry k → Prop} :
    Census (fun _ => none : Snapshot (fun k : Key model => Entry k) R) A := by
  intro k e h
  cases h

/-- Consume the selected program at a concrete word and state. -/
theorem registered_word {p : Programs} {k : Key model} {w : BitVec 32} {s : State}
    (cert : Census (install base p) (ClassFacts (localPolicy census draws encProgs)))
    (member : k ∈ keys)
    (entry : ∀ e, lookup (install base p) k = some e → WordEntry e w s) :
    ∃ e, lookup (install base p) k = some e ∧ WordResult e w s ∧ Effects e.program ∧
          census k e ∧ draws k e ∧ encProgs k e := by
  obtain ⟨e, hit⟩ := installed (base := base) p member
  exact ⟨e, hit, registeredWord cert hit (entry e hit)⟩

end Sve

end
end IsaWitness.Std.RegistryV2
