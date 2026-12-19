/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.ErrorQuiet

/-! # L5B (`M3`): `ErrorQuietWrites` — `Prog.ErrorQuiet` from `Writes` + `Calls` (D1124) -/

@[expose] public noncomputable section

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Effects

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

theorem errorQuiet_of_writes {R ws : List Loc} {cs : List CallKind}
    {Term : ∀ {α : Type}, Call α → Prop}
    (dis : ∀ r ∈ R, ∀ l ∈ ws, LocAlg.overlap r l = false)
    (nonterm : ∀ {α : Type} (c : Call α), c.kind ∈ cs → ¬ Term c)
    {p : Prog} (hw : p.Writes ws) (hc : p.Calls cs) : Prog.ErrorQuiet R Term p := by
  induction hw with
  | done => exact True.intro
  | setRegs sub _ ih =>
    cases hc with | setRegs ck =>
      exact Or.inl ⟨fun r hr l hl => dis r hr l (sub l hl), ih ck⟩
  | bump _ ih => cases hc with | bump ck => exact ih ck
  | skip _ ih => cases hc with | skip ck => exact ih ck
  | peek _ ih => cases hc with | peek ck => exact fun v => ih v (ck v)
  | choose _ ih => cases hc with | choose ck => exact fun v => ih v (ck v)
  | test _ _ it ie => cases hc with | test ct ce => exact And.intro (it ct) (ie ce)
  | call _ ih =>
    cases hc with | call mem ck =>
      exact Or.inl ⟨fun s => nonterm _ (mem s), fun v => ih v (ck v)⟩
  | raise => exact True.intro

end IsaWitness.Cycle.Proof.User.Faults
