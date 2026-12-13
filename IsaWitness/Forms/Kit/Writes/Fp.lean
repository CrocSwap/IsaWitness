module
public import IsaWitness.Forms.Kit.Writes.Rules

/-!
# Write-footprint membership of lowered FP effect trees

An FP effect tree writes only `Loc.field RField.FPSR` (in `ufc`, `tinyRound`, and `setFlag`), so
`m.lower k` satisfies `Prog.Writes ws` whenever `k` does and `Loc.field RField.FPSR ∈ ws`.
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Writes.Fp
public section
open IsaWitness.Forms.Kit.Writes.Rules

theorem processException {ws : List Loc} (except : Model.FPExc) (fpcr : BitVec 64) {k : Prog}
    (h : k.Writes ws) (hf : Loc.field RField.FPSR ∈ ws) :
    (Forms.ScalarFP.processException except fpcr k).Writes ws := by
  have takeR (el : BitVec 2) (rec : Model.ExceptionRecord) :
      (Forms.ScalarFP.take el rec).Writes ws :=
    .call fun _ => .done
  have enterR (rec : Model.ExceptionRecord) : (Forms.ScalarFP.enter rec).Writes ws := by
    apply askEL2
    intro enabled
    cases enabled
    · exact takeR _ _
    · exact .test (takeR _ _) (takeR _ _)
  have trap (acc : BitVec 8) : (Forms.ScalarFP.trapProgram acc).Writes ws := by
    unfold Forms.ScalarFP.trapProgram
    exact .choose fun _ => .choose fun _ => .choose fun _ => .choose fun _ => enterR _
  have signal : (Forms.ScalarFP.takeFP except).Writes ws := by
    unfold Forms.ScalarFP.takeFP
    exact .choose fun _ => .bump (trap _)
  have sticky : (Forms.ScalarFP.setFlag except k).Writes ws :=
    .setRegs (sub_cons hf sub_nil) h
  apply bump
  unfold Forms.ScalarFP.exceptionGate
  cases Forms.ScalarFP.trapEnabled except fpcr
  · exact sticky
  · refine .test (askFullA64 fun full => ?_) signal
    cases full
    · exact sticky
    · exact signal

theorem lower {ws : List Loc} {α : Type} {m : Forms.ScalarFP.Effects α} {k : α → Prog}
    (tail : ∀ a, (k a).Writes ws) (hf : Loc.field RField.FPSR ∈ ws) :
    (m.lower k).Writes ws := by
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
    exact .setRegs (sub_cons hf sub_nil) ih
  | tinyRound fpexc next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    cases fpexc
    · exact ih
    · exact .setRegs (sub_cons hf sub_nil) ih
  | bump site next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact .bump ih
  | choose site generator h recorded next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact .choose fun a => ih a
  | fpException except fpcr next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact processException except fpcr ih hf
  | raise e =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact .raise

end
end IsaWitness.Forms.Kit.Writes.Fp
