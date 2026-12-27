module
public import IsaWitness.Forms.Kit.CallArgs.Rules

/-!
# Call-argument validity of lowered FP effect trees

An FP effect tree makes calls only in `processException` (`Forms.ScalarFP.take` at EL1 or, under
`el2At`, at EL2, with `Exception_FPTrappedException` and `pavalid = false`).
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Forms

namespace IsaWitness.Forms.Kit.CallArgs.Fp
public section
open IsaWitness.Forms.Kit.CallArgs.Rules

theorem processException (except : Model.FPExc) (fpcr : BitVec 64) {k : Prog} (h : CA0 k) :
    CA0 (Impl.Forms.ScalarFP.processException except fpcr k) := by
  have signal : CA0 (Impl.Forms.ScalarFP.skipTrap k) := choose fun _ => h
  have sticky : CA0 (Impl.Forms.ScalarFP.setFlag except k) := setRegs h
  apply bump
  unfold Impl.Forms.ScalarFP.exceptionGate
  cases Impl.Forms.ScalarFP.trapEnabled except fpcr
  · exact sticky
  · refine test (askFullA64 fun full => ?_) signal
    cases full
    · exact sticky
    · exact signal

theorem lower {α : Type} {m : Impl.Forms.ScalarFP.Effects α} {k : α → Prog}
    (tail : ∀ a, CA0 (k a)) : CA0 (m.lower k) := by
  induction m with
  | pure a => exact tail a
  | alternate next ih =>
    simp only [Impl.Forms.ScalarFP.Effects.lower]
    exact peek fun b => ih b
  | query control next ih =>
    simp only [Impl.Forms.ScalarFP.Effects.lower]
    cases control <;> simp only [Impl.Forms.ScalarFP.ControlQuery.lower]
    · exact ih false
    · exact peek fun b => ih b
    · exact askFullA64 fun b => ih b
  | ufc next ih =>
    simp only [Impl.Forms.ScalarFP.Effects.lower]
    exact setRegs ih
  | tinyRound fpexc next ih =>
    simp only [Impl.Forms.ScalarFP.Effects.lower]
    cases fpexc
    · exact ih
    · exact setRegs ih
  | bump site next ih =>
    simp only [Impl.Forms.ScalarFP.Effects.lower]
    exact bump ih
  | choose site generator h recorded next ih =>
    simp only [Impl.Forms.ScalarFP.Effects.lower]
    exact choose fun a => ih a
  | fpException except fpcr next ih =>
    simp only [Impl.Forms.ScalarFP.Effects.lower]
    exact processException except fpcr ih
  | raise e =>
    simp only [Impl.Forms.ScalarFP.Effects.lower]
    exact raise

end
end IsaWitness.Forms.Kit.CallArgs.Fp
