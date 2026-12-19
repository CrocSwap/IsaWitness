/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.ErrorQuiet

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `ErrorQuietWrites` — `ErrorQuiet` from disjoint writes and calls -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Effects

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Prove `Prog.ErrorQuiet R Term p` by recursion from disjoint declared writes `ws` and
non-terminal calls (`ErrorQuietWrites`). -/
theorem prog_errorQuiet_of_writes_calls {R : List Loc} {ws : List Loc}
    {Term : ∀ {α : Type}, Call α → Prop} {p : Prog}
    (hw : p.Writes ws)
    (hdisj : ∀ r ∈ R, ∀ l ∈ ws, UserView.LocAlg.overlap r l = false)
    (hnt : ∀ {α : Type} (c : Call α), ¬ Term c) :
    Prog.ErrorQuiet R Term p := by
  induction hw with
  | done | raise => trivial
  | setRegs hfp _ ih =>
    exact .inl ⟨fun r hr l hl => hdisj r hr l (hfp l hl), ih⟩
  | bump _ ih | skip _ ih => exact ih
  | peek _ ih | choose _ ih => exact fun v => ih v
  | test _ _ it ie => exact ⟨it, ie⟩
  | call _ ih => exact .inl ⟨fun _ => hnt _, fun v => ih v⟩

/-- `Prog.ErrorQuiet` is preserved by `setRegs` when the footprint is disjoint from `R`. -/
theorem prog_errorQuiet_setRegs_disj {R : List Loc} {Term : ∀ {α : Type}, Call α → Prop}
    {g fp k} (hdisj : ∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false)
    (hk : Prog.ErrorQuiet R Term k) :
    Prog.ErrorQuiet R Term (.setRegs g fp k) :=
  .inl ⟨hdisj, hk⟩

/-- `Prog.ErrorQuiet` is preserved by `call` when the call is non-terminal. -/
theorem prog_errorQuiet_call_nonTerm {R : List Loc} {Term : ∀ {α : Type}, Call α → Prop}
    {α : Type} {c : State → Call α} {k : α → Prog}
    (hnt : ∀ s, ¬ Term (c s)) (hk : ∀ v, Prog.ErrorQuiet R Term (k v)) :
    Prog.ErrorQuiet R Term (.call c k) :=
  .inl ⟨hnt, hk⟩

end IsaWitness.Cycle.Proof.User.Syndrome
