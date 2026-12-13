module
public import IsaWitness.Forms.Kit.ViewQuiet.Rules

/-!
# View-quietness of lowered FP effect trees

An FP effect tree writes only `FPSR` (disjoint from `entryReadLocs`) and makes only
`takeException` calls (non-terminal for `PartTakenTerm`), so `m.lower k` is view-quiet whenever `k`
is.
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.ViewQuiet.Fp
public section
open IsaWitness.Forms.Kit.ViewQuiet.Rules

theorem processException (except : Model.FPExc) (fpcr : BitVec 64) {k : Prog} (h : VQ k) :
    VQ (Forms.ScalarFP.processException except fpcr k) := by
  have takeR (el : BitVec 2) (rec : Model.ExceptionRecord) :
      VQ (Forms.ScalarFP.take el rec) :=
    call_nonTerm (fun _ h => h) (fun _ => done)
  have enterR (rec : Model.ExceptionRecord) : VQ (Forms.ScalarFP.enter rec) := by
    apply askEL2
    intro enabled
    cases enabled
    · exact takeR _ _
    · exact test (takeR _ _) (takeR _ _)
  have trap (acc : BitVec 8) : VQ (Forms.ScalarFP.trapProgram acc) := by
    unfold Forms.ScalarFP.trapProgram
    exact choose fun _ => choose fun _ => choose fun _ => choose fun _ => enterR _
  have signal : VQ (Forms.ScalarFP.takeFP except) := by
    unfold Forms.ScalarFP.takeFP
    exact choose fun _ => bump (trap _)
  have sticky : VQ (Forms.ScalarFP.setFlag except k) :=
    setRegs_disj disj_fpsr h
  apply bump
  unfold Forms.ScalarFP.exceptionGate
  cases Forms.ScalarFP.trapEnabled except fpcr
  · exact sticky
  · refine test (askFullA64 fun full => ?_) signal
    cases full
    · exact sticky
    · exact signal

theorem lower {α : Type} {m : Forms.ScalarFP.Effects α} {k : α → Prog}
    (tail : ∀ a, VQ (k a)) : VQ (m.lower k) := by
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
    exact setRegs_disj disj_fpsr ih
  | tinyRound fpexc next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    cases fpexc
    · exact ih
    · exact setRegs_disj disj_fpsr ih
  | bump site next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact bump ih
  | choose site generator h recorded next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact choose fun a => ih a
  | fpException except fpcr next ih =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact processException except fpcr ih
  | raise e =>
    simp only [Forms.ScalarFP.Effects.lower]
    exact raise

end
end IsaWitness.Forms.Kit.ViewQuiet.Fp
