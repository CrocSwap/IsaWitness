/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.ReturnsOfNil
public import IsaWitness.Cycle.Interface.S3.Calls

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `LateReturns` — `ErrorQuiet` from `ViewQuietTS` and `Raises []` -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- A late suffix has no calls. If the enclosing program also excludes raises and its draws
are safe, the suffix returns even after a visible write or terminal call (`LateReturns`). -/
theorem prog_errorQuiet_of_viewQuietTS {R : List Loc}
    {Term : ∀ {α : Type}, Call α → Prop} {p : Prog}
    (view : Prog.ViewQuietTS R Term p) (hr : p.Raises []) (safe : p.DrawsSafe) :
    Prog.ErrorQuiet R Term p := by
  induction hr with
  | done => trivial
  | raise hm => simp at hm
  | setRegs r ih =>
    simp only [Prog.ViewQuietTS] at view
    simp only [Prog.ErrorQuiet]
    rcases view with ⟨apart, h⟩ | late
    · exact .inl ⟨apart, ih h safe⟩
    · exact .inr (Prog.returns_of_nil late.1 r safe)
  | bump _ ih | skip _ ih => exact ih view safe
  | peek _ ih => exact fun v => ih v (view v) (safe v)
  | choose _ ih =>
    simp only [Prog.DrawsSafe] at safe
    exact fun v => ih v (view v) (safe.2 v)
  | test _ _ it ie =>
    simp only [Prog.ViewQuietTS, Prog.DrawsSafe] at view safe
    exact ⟨it view.1 safe.1, ie view.2 safe.2⟩
  | call r ih =>
    simp only [Prog.ViewQuietTS] at view
    simp only [Prog.ErrorQuiet]
    rcases view with ⟨mid, h⟩ | ⟨last, late⟩
    · exact .inl ⟨mid, fun v => ih v (h v) (safe v)⟩
    · exact .inr ⟨last, fun v => Prog.returns_of_nil (late v).1 (r v) (safe v)⟩

/-- Monotonicity of `Prog.ErrorQuiet` under shrinking the read footprint `R`. -/
theorem prog_errorQuiet_mono {R R' : List Loc} {Term : ∀ {α : Type}, Call α → Prop} {p : Prog}
    (hsub : ∀ r ∈ R', r ∈ R) (h : Prog.ErrorQuiet R Term p) :
    Prog.ErrorQuiet R' Term p := by
  induction p with
  | done | raise => trivial
  | setRegs g fp k ih =>
    simp only [Prog.ErrorQuiet] at h ⊢
    rcases h with ⟨apart, hk⟩ | ret
    · exact .inl ⟨fun r hr l hl => apart r (hsub r hr) l hl, ih hk⟩
    · exact .inr ret
  | bump _ _ ih | skip _ _ ih => exact ih h
  | peek _ _ ih => exact fun v => ih v (h v)
  | choose _ _ _ ih => exact fun v => ih v (h v)
  | test _ _ _ it ie => exact ⟨it h.1, ie h.2⟩
  | call _ _ ih =>
    simp only [Prog.ErrorQuiet] at h ⊢
    rcases h with ⟨nt, hk⟩ | ⟨tr, ret⟩
    · exact .inl ⟨nt, fun v => ih v (hk v)⟩
    · exact .inr ⟨tr, ret⟩

end IsaWitness.Cycle.Proof.User.Syndrome
