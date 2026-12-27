module
public import IsaWitness.Forms.Kit.Frames.Rules

/-!
# Frame preservation of lowered FP effect trees

Every `setRegs` in an FP effect tree uses `setUfc` or `setCumulative`, whose frame lemmas
(`setUfc_frames`, `setCumulative_frames`) are already proved in `Forms.Common.Data1`.
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Frames.Fp
public section
open IsaWitness.Forms.Kit.Frames.Rules

theorem processException (except : Model.FPExc) (fpcr : BitVec 64) {k : Prog} (h : k.FramesOK) :
    (Forms.ScalarFP.processException except fpcr k).FramesOK := by
  have signal : (Forms.ScalarFP.skipTrap k).FramesOK := .choose fun _ => h
  have sticky : (Forms.ScalarFP.setFlag except k).FramesOK :=
    .setRegs (fun _ => Forms.ScalarFP.setCumulative_frames except) h
  apply bump
  unfold Forms.ScalarFP.exceptionGate
  cases Forms.ScalarFP.trapEnabled except fpcr
  · exact sticky
  · refine .test (askFullA64 fun full => ?_) signal
    cases full
    · exact sticky
    · exact signal

theorem lower {α : Type} {m : Forms.ScalarFP.Effects α} {k : α → Prog}
    (tail : ∀ a, (k a).FramesOK) : (m.lower k).FramesOK := by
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
    exact .setRegs (fun _ => Forms.ScalarFP.setUfc_frames) ih
  | tinyRound fpexc next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    cases fpexc
    · exact ih
    · exact .setRegs (fun _ => Forms.ScalarFP.setUfc_frames) ih
  | bump site next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact .bump ih
  | choose site generator h recorded next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact .choose fun a => ih a
  | fpException except fpcr next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact processException except fpcr ih
  | raise e =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact .raise

end
end IsaWitness.Forms.Kit.Frames.Fp
