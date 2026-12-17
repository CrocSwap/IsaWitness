/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebRetAvoid
/-!
# `Release.TwoRun.CalleeSummary.DecRef.AvoidBl`: the rebuild avoid obligation at a BL (D2309 C3)

`calls_of_blL`: `SvebM1b.calls_of_retL` extended with BL's `gcsPush` (`ws = []`,
`GcsCallsPT.gcsPushPT_user`). `formAvoidsOkPL_bl`: `hav` at such a word from per-word Boolean
checks. `lean_dec_ref_cold`'s `bl mi_free` is the first BL on a callee trace.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CycleKeepsUserSplitPL IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.GcsCallsPT
open IsaWitness.Release.Export.ProfileCallOk IsaWitness.Release.Export.SvebM1b
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export
set_option autoImplicit false

/-- `calls_of_retL` with BL's `gcsPush`. -/
theorem calls_of_blL {ls : List Loc} {w : BitVec 32}
    (hb : ((allForms.filter (matchesForm · w)).all fun f =>
      match IsaWitness.Release.Export.L6Retry.fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k =>
        decide (k = .branchTargetException) || decide (k = .gcsPop) ||
          decide (k = .profile) || decide (k = .gcsPush)) = true)
    (hp : ∀ y ∈ profileWs, ∀ l ∈ ls, y.overlaps l = false) :
    ∀ d : DecodedForm IsaWitness.Release.Export.L6Retry.fullInventory,
      (classify IsaWitness.Release.Export.L6Retry.fullInventory w = some d ∨
        ∃ see, classifyAbove IsaWitness.Release.Export.L6Retry.fullInventory see w = some d) →
      ∀ k ∈ d.witness.effects.calls, ∃ ws, (CallFrames k ws ∨ CallOkUnder @scallPT userPcall k ws)
        ∧ ∀ y ∈ ws, ∀ l ∈ ls, y.overlaps l = false := by
  intro d hd k hk
  have hc := List.all_eq_true.1 hb d.form (form_mem_filter hd)
  rw [d.inInv] at hc
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc k hk with ((e | e) | e) | e <;> subst e
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl)
      (IsaWitness.Release.Export.ExcCallOk.excCallOk_bti _ _
        fun _ h => IsaWitness.Release.Export.ExcCallOk.excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1)),
      by simp⟩
  · exact ⟨[], .inr gcsPopPT_user, by simp⟩
  · exact ⟨_, .inr profilePT_user, hp⟩
  · exact ⟨[], .inr gcsPushPT_user, by simp⟩

/-- **`hav` at a BL word**: `formAvoidsOkPL_of_checkL` with `calls_of_blL`. -/
theorem formAvoidsOkPL_bl {ls : List Loc} {w : BitVec 32} (hw : writesOkL ls w = true)
    (hb : ((allForms.filter (matchesForm · w)).all fun f =>
      match IsaWitness.Release.Export.L6Retry.fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k =>
        decide (k = .branchTargetException) || decide (k = .gcsPop) ||
          decide (k = .profile) || decide (k = .gcsPush)) = true)
    (hp : ∀ y ∈ profileWs, ∀ l ∈ ls, y.overlaps l = false) :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory ls w :=
  formAvoidsOkPL_of_checkL hw (calls_of_blL hb hp)

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
