/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Program
public import IsaWitness.Std.Cycle.RegistryV2.Region
public import IsaWitness.Std.Cycle.RegistryV2.Effects
public import IsaWitness.Std.Cycle.RegistryV2.Step

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
variable (model group : String) {f : Form}

/-- Both directions are needed for satisfiability and for use at an actual entry. -/
theorem ready_iff {s : State} : Ready (ofForm model group f) s ↔ UserReady f s := by
  constructor <;> intro h <;>
    exact ⟨h.el0, h.aarch64, h.aa64el0, h.seeLt, h.seeGe, h.noAArch32Above,
      h.implementationParameters, h.securityEncoding, h.census⟩

theorem region_ofWitness (w : FormWitness f) : Region (ofWitness model group w) := by
  refine ⟨w.spec.encode_mask, w.spec.encode_inj, w.spec.encode_onto, ?_, ?_, w.spec.lawful_fp⟩
  · intro c hc
    obtain ⟨s, hs, hctx⟩ := w.spec.sat c hc
    exact ⟨s, (ready_iff model group).mpr hs, hctx⟩
  · intro s hs
    exact w.spec.covers s ((ready_iff model group).mp hs)

theorem effects_ofWitness (w : FormWitness f) : Effects (ofWitness model group w) :=
  ⟨w.spec.reads_ok, w.effects.writes_ok, w.effects.calls_ok, w.effects.choices_ok,
    w.effects.raises_ok, w.effects.raiseKinds_ok, w.effects.invisible_sub⟩

/-- The full result equality is transported without executing either program. -/
theorem step_ofWitness (w : FormWitness f) : Step (ofWitness model group w) := by
  have h := w.step
  unfold FormSpec.Step at h
  unfold Step
  by_cases lawful : w.spec.lawful = true
  · rw [ite_eq_left lawful] at h
    rw [ite_eq_left (show (ofWitness model group w).lawful = true from lawful)]
    intro c hc real _ _ x pc s hs hctx
    exact h c hc real x pc s ((ready_iff model group).mp hs) hctx
  · rw [ite_eq_right lawful] at h
    rw [ite_eq_right (show ¬ (ofWitness model group w).lawful = true from lawful)]
    intro c hc real _ x pc s hs hctx
    exact h c hc real x pc s ((ready_iff model group).mp hs) hctx

end
end IsaWitness.Std.RegistryV2
