/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.ReturnsOfNil
import all IsaWitness.Std.Cycle.Proof.ErrorQuiet
import all IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Base.Schema.Defs

namespace IsaWitness.Std
set_option autoImplicit false

/-- A late suffix has no calls. If the enclosing program also excludes raises
and its draws are safe, the suffix returns even after a visible write or
terminal call. The premises are inhabited by Prog.done for every R and Term. -/
public theorem Prog.errorQuiet_of_viewQuietTS {R : List Loc}
    {Term : ∀ {α : Type}, Call α → Prop} {p : Prog}
    (view : p.ViewQuietTS R Term) (hr : p.Raises []) (safe : p.DrawsSafe) :
    p.ErrorQuiet R Term := by
  induction hr with
  | done | raise => trivial
  | setRegs r ih =>
    simp only [Prog.ViewQuietTS] at view
    simp only [Prog.ErrorQuiet]
    rcases view with ⟨apart,h⟩ | late
    · exact .inl ⟨apart,ih h safe⟩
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
    rcases view with ⟨mid,h⟩ | ⟨last,late⟩
    · exact .inl ⟨mid,fun v => ih v (h v) (safe v)⟩
    · exact .inr ⟨last,fun v => Prog.returns_of_nil (late v).1 (r v) (safe v)⟩

end IsaWitness.Std
