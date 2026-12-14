module
public import IsaWitness.Forms.Kit.Choices.Rules

/-!
# Choice-site membership of lowered FP effect trees
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Choices.Fp
public section
open IsaWitness.Forms.Kit.Choices.Rules

theorem processException {cs : List Nat} (except : Model.FPExc) (fpcr : BitVec 64) {k : Prog}
    (h : k.ChoiceSites cs) (h721 : 721 ∈ cs) (h137 : 137 ∈ cs) (h6 : 6 ∈ cs) :
    (Forms.ScalarFP.processException except fpcr k).ChoiceSites cs := by
  have takeR (el : BitVec 2) (rec : Model.ExceptionRecord) :
      (Forms.ScalarFP.take el rec).ChoiceSites cs :=
    .call fun _ => .done
  have enterR (rec : Model.ExceptionRecord) : (Forms.ScalarFP.enter rec).ChoiceSites cs := by
    apply askEL2
    intro enabled
    cases enabled
    · exact takeR _ _
    · exact .test (takeR _ _) (takeR _ _)
  have trap (acc : BitVec 8) : (Forms.ScalarFP.trapProgram acc).ChoiceSites cs := by
    unfold Forms.ScalarFP.trapProgram
    exact .choose h721 fun _ => .choose h137 fun _ => .choose h6 fun _ =>
      .choose h6 fun _ => enterR _
  have signal : (Forms.ScalarFP.takeFP except).ChoiceSites cs := by
    unfold Forms.ScalarFP.takeFP
    exact .choose h6 fun _ => .bump (trap _)
  have sticky : (Forms.ScalarFP.setFlag except k).ChoiceSites cs := .setRegs h
  apply bump
  unfold Forms.ScalarFP.exceptionGate
  cases Forms.ScalarFP.trapEnabled except fpcr
  · exact sticky
  · refine .test (askFullA64 fun full => ?_) signal
    cases full
    · exact sticky
    · exact signal

class ArithChoices (cs : List Nat) : Prop where
  arith : ∀ s ∈ Forms.ScalarFP.arithmeticChoiceSites, s ∈ cs
  h721 : 721 ∈ cs
  h137 : 137 ∈ cs
  h6 : 6 ∈ cs

instance arithChoices_base : ArithChoices Forms.ScalarFP.choices where
  arith := fun s hs => of_decide_eq_true (List.all_eq_true.mp (by decide :
    Forms.ScalarFP.arithmeticChoiceSites.all (· ∈ Forms.ScalarFP.choices) = true) s hs)
  h721 := by decide
  h137 := by decide
  h6 := by decide

instance arithChoices_cons {a : Nat} {cs : List Nat} [h : ArithChoices cs] :
    ArithChoices (a :: cs) where
  arith := fun s hs => .tail a (h.arith s hs)
  h721 := .tail a h.h721
  h137 := .tail a h.h137
  h6 := .tail a h.h6

theorem lower {cs : List Nat} {α : Type} {m : Forms.ScalarFP.Effects α} {k : α → Prog}
    (tail : ∀ a, (k a).ChoiceSites cs)
    (h : ArithChoices cs) :
    (m.lower k).ChoiceSites cs := by
  induction m with
  | pure a => exact tail a
  | alternate next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact .peek fun b => ih b
  | query control next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    cases control <;> simp only [Forms.ScalarFP.ControlQuery.lower]
    · exact ih false
    · exact .peek fun b => ih b
    · exact askFullA64 fun b => ih b
  | ufc next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact .setRegs ih
  | tinyRound fpexc next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    cases fpexc
    · exact ih
    · exact .setRegs ih
  | bump site next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact .bump ih
  | choose site generator hgen recorded next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact .choose (h.arith site recorded) fun a => ih a
  | fpException except fpcr next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact processException except fpcr ih h.h721 h.h137 h.h6
  | raise e =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact .raise

end
end IsaWitness.Forms.Kit.Choices.Fp
