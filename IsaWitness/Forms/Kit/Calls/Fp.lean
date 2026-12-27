module
public import IsaWitness.Forms.Kit.Calls.Rules

/-!
# Call-kind membership of lowered FP effect trees

An FP effect tree emits calls only in `processException` (`CallKind.takeException`), so
`m.lower k` satisfies `Prog.Calls cs` whenever `k` does and `.takeException ∈ cs`.
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Calls.Fp
public section
open IsaWitness.Forms.Kit.Calls.Rules

theorem processException {cs : List CallKind} (except : Model.FPExc) (fpcr : BitVec 64) {k : Prog}
    (h : k.Calls cs) (_ht : CallKind.takeException ∈ cs) :
    (Forms.ScalarFP.processException except fpcr k).Calls cs := by
  have signal : (Forms.ScalarFP.skipTrap k).Calls cs := .choose fun _ => h
  have sticky : (Forms.ScalarFP.setFlag except k).Calls cs := .setRegs h
  apply bump
  unfold Forms.ScalarFP.exceptionGate
  cases Forms.ScalarFP.trapEnabled except fpcr
  · exact sticky
  · refine .test (askFullA64 fun full => ?_) signal
    cases full
    · exact sticky
    · exact signal

theorem lower {cs : List CallKind} {α : Type} {m : Forms.ScalarFP.Effects α} {k : α → Prog}
    (tail : ∀ a, (k a).Calls cs) (ht : CallKind.takeException ∈ cs) :
    (m.lower k).Calls cs := by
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
  | choose site generator h recorded next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact .choose fun a => ih a
  | fpException except fpcr next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact processException except fpcr ih ht
  | raise e =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact .raise

end
end IsaWitness.Forms.Kit.Calls.Fp
