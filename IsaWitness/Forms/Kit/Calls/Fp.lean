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
    (h : k.Calls cs) (ht : CallKind.takeException ∈ cs) :
    (Forms.ScalarFP.processException except fpcr k).Calls cs := by
  have takeR (el : BitVec 2) (rec : Model.ExceptionRecord) :
      (Forms.ScalarFP.take el rec).Calls cs :=
    .call (fun _ => ht) (fun _ => .done)
  have enterR (rec : Model.ExceptionRecord) : (Forms.ScalarFP.enter rec).Calls cs := by
    apply askEL2
    intro enabled
    cases enabled
    · exact takeR _ _
    · exact .test (takeR _ _) (takeR _ _)
  have trap (acc : BitVec 8) : (Forms.ScalarFP.trapProgram acc).Calls cs := by
    unfold Forms.ScalarFP.trapProgram
    exact .choose fun _ => .choose fun _ => .choose fun _ => .choose fun _ => enterR _
  have signal : (Forms.ScalarFP.takeFP except).Calls cs := by
    unfold Forms.ScalarFP.takeFP
    exact .choose fun _ => .bump (trap _)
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
