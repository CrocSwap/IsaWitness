/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Choice.Defs.DeadDrawDet
import IsaWitness.ModelIface.Arch.Choice.Defs.DeadDrawDet
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Choice.Internal.DeadDraw
public import IsaWitness.ModelIface.Arch.Translate.Internal.Det

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Dead draws from the lockstep judgement

`Translate.Proof.DetH m m s0 R` runs `m` from any two states with the registers of `s0`: both fail,
or both succeed
with framed final states and `R`-related values. Oracle variants share their registers, and a framed
final state has
the non-oracle part of its start, so `DetH` of a function with itself gives `DeadDraw` for every
output that `R`
determines. `DeadDrawOn P` is the form restricted to states satisfying `P` (for judgements that hold
only under
register facts, such as a valid translation-granule encoding).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate.Proof (DetH Frame)
namespace IsaWitness.Std
set_option autoImplicit false

theorem DeadDrawOn.univ {α β : Type} {m : SailM α} {out : α → State → β} (h : DeadDrawOn (fun _ =>
    True) m out) :
    DeadDraw m out := fun s s' hs => h s s' trivial hs

/-- A framed final state keeps the non-oracle part of its start. -/
theorem obs_of_frame {s u : State} (h : Frame s u) : obs u = obs s := by
  obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := h
  simp only [obs, h1, h2, h3, h5, h6, h7]

/-- The lockstep judgement of `m` with itself, under `P`, makes its draws dead for every value
output `R`
determines and for the non-oracle final state. -/
theorem DeadDrawOn.of_detH {α β : Type} {P : State → Prop} {m : SailM α} {R : α → α → Prop} {out : α
    → β}
    (h : ∀ s0, P s0 → DetH m m s0 R) (hR : ∀ v v', R v v' → out v = out v') :
    DeadDrawOn P m fun v u => (out v, obs u) := by
  intro s s' hP hs
  rcases h s hP s s' rfl hs.regs.symm with ⟨v, u, v', u', h1, h2, f1, f2,
      r⟩ | ⟨e, u, e', u', h1, h2⟩
  · refine .inl ⟨v, u, v', u', h1, h2, ?_⟩
    show (out v, obs u) = (out v', obs u')
    rw [hR v v' r, obs_of_frame f1, obs_of_frame f2, hs]
  · exact .inr ⟨e, u, e', u', h1, h2⟩

/-- Unconditional form. -/
theorem DeadDraw.of_detH {α β : Type} {m : SailM α} {R : α → α → Prop} {out : α → β}
    (h : ∀ s0, DetH m m s0 R) (hR : ∀ v v', R v v' → out v = out v') :
    DeadDraw m fun v u => (out v, obs u) :=
  DeadDrawOn.univ (DeadDrawOn.of_detH (P := fun _ => True) (fun s0 _ => h s0) hR)

/-- With equal values: the draws of `m` are dead for its value and non-oracle final state. -/
theorem DeadDraw.obs_of_detH {α : Type} {m : SailM α} (h : ∀ s0, DetH m m s0 (· = ·)) : DeadDraw.Obs
    m :=
  DeadDraw.of_detH (out := id) h fun _ _ e => e

end IsaWitness.Std

