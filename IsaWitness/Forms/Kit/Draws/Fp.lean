module
public import IsaWitness.Forms.Kit.Draws.Rules

/-!
# Draw safety of lowered FP effect trees

Every draw of an FP effect tree carries its purity (`Effects.choose`'s `pureDraw`), and a pure draw
is safe (`safe_of_pure`), so `m.lower k` is draw-safe whenever its continuation is: no FP kernel
library is needed (unlike the raise kinds).
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Draws.Fp
public section
open IsaWitness.Forms.Kit.Draws.Rules

/-- A pure draw is safe: a `range` draw with an empty range throws, so it is not pure. -/
theorem safe_of_pure {α : Type} (u : Undef α) (h : u.Pure) : u.Safe := by
  cases u with
  | model g => exact h
  | range lo hi =>
    show lo ≤ hi
    refine Classical.byContradiction fun hlt => ?_
    obtain ⟨v, hv⟩ := h default default
    simp [Undef.run, RegGet.PreSail_undefined_range_at_def, hlt, throw, throwThe,
      MonadExceptOf.throw, EStateM.throw] at hv
  | bits _ => trivial
  | bool => trivial
  | int => trivial
  | nat => trivial
  | real => trivial

theorem processException (except : Model.FPExc) (fpcr : BitVec 64) {k : Prog} (h : k.DrawsSafe) :
    (Forms.ScalarFP.processException except fpcr k).DrawsSafe := by
  have takeR (el : BitVec 2) (rec : Model.ExceptionRecord) :
      (Forms.ScalarFP.take el rec).DrawsSafe :=
    call fun _ => done
  have enterR (rec : Model.ExceptionRecord) : (Forms.ScalarFP.enter rec).DrawsSafe := by
    apply askEL2
    intro enabled
    cases enabled
    · exact takeR _ _
    · exact test (takeR _ _) (takeR _ _)
  have trap (acc : BitVec 8) : (Forms.ScalarFP.trapProgram acc).DrawsSafe := by
    unfold Forms.ScalarFP.trapProgram
    simp only [Prog.DrawsSafe, Undef.Safe, true_and]
    exact ⟨pure_ExceptionRecord, fun _ => ⟨pure_PASpace, fun _ _ _ => enterR _⟩⟩
  have signal : (Forms.ScalarFP.takeFP except).DrawsSafe := by
    unfold Forms.ScalarFP.takeFP
    exact choose (by first | trivial | exact pure_ExceptionRecord) fun _ => bump (trap _)
  have sticky : (Forms.ScalarFP.setFlag except k).DrawsSafe := setRegs h
  apply bump
  unfold Forms.ScalarFP.exceptionGate
  cases Forms.ScalarFP.trapEnabled except fpcr
  · exact sticky
  · refine test (askFullA64 fun full => ?_) signal
    cases full
    · exact sticky
    · exact signal

theorem lower {α : Type} {m : Forms.ScalarFP.Effects α} {k : α → Prog}
    (tail : ∀ a, (k a).DrawsSafe) : (m.lower k).DrawsSafe := by
  induction m with
  | pure a => exact tail a
  | alternate next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact peek fun b => ih b
  | query control next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    cases control <;> simp only [Forms.ScalarFP.ControlQuery.lower]
    · exact ih false
    · exact peek fun b => ih b
    · exact askFullA64 fun b => ih b
  | ufc next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact setRegs ih
  | tinyRound fpexc next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    cases fpexc
    · exact ih
    · exact setRegs ih
  | bump site next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact bump ih
  | choose site generator h recorded next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact choose (safe_of_pure _ h) fun a => ih a
  | fpException except fpcr next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact processException except fpcr ih
  | raise e =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact raise

end
end IsaWitness.Forms.Kit.Draws.Fp
