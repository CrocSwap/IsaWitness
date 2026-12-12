module
public import IsaWitness.Std.Cycle.Proof.ErrorQuiet
import all IsaWitness.Std.Cycle.Proof.ErrorQuiet
import all IsaWitness.Std.Base.Schema.Defs
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public theorem errorQuiet_of_writes {R ws : List Loc} {cs : List CallKind}
    {Term : ∀ {α : Type}, Call α → Prop}
    (dis : ∀ r ∈ R, ∀ l ∈ ws, LocAlg.overlap r l = false)
    (nonterm : ∀ {α : Type} (c : Call α), c.kind ∈ cs → ¬ Term c)
    {p : Prog} (hw : p.Writes ws) (hc : p.Calls cs) : p.ErrorQuiet R Term := by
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

end IsaWitness.Std.Cycle.Proof
