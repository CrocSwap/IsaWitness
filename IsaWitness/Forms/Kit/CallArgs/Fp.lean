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
  have rec_ok (rec : Model.ExceptionRecord) (ht : rec.exceptype = .Exception_FPTrappedException)
      (hp : rec.pavalid = false) :
      EntryLivenessKindExt rec.exceptype ∧ rec.pavalid = false ∧
      Exception.reportsFar rec.exceptype = false ∧
      (ExceptionClass.ofException rec.exceptype).writesFar = false := by
    rw [ht]
    exact ⟨Or.inl (by simp [EntryLivenessKind, EntryReportKind]), hp, by decide, by decide⟩
  have take_el1 (rec : Model.ExceptionRecord) (ht : rec.exceptype = .Exception_FPTrappedException)
      (hp : rec.pavalid = false) : CA0 (Impl.Forms.ScalarFP.take Model.EL1 rec) :=
    call (fun _ => ⟨fun _ => Or.inl ⟨Or.inl rfl, rec_ok rec ht hp⟩, trivial⟩) (fun _ => done)
  have take_el2 {G : Model.Regs → Prop} (h2 : ∀ r, G r → Std.SimdAccess.el2At r = true)
      (rec : Model.ExceptionRecord) (ht : rec.exceptype = .Exception_FPTrappedException)
      (hp : rec.pavalid = false) : CA G (Impl.Forms.ScalarFP.take Model.EL2 rec) := by
    unfold Impl.Forms.ScalarFP.take
    exact call_guard
      (fun s hs => ⟨fun _ => Or.inl ⟨Or.inr ⟨rfl, h2 s.regs hs⟩, rec_ok rec ht hp⟩, trivial⟩)
      (fun _ => done)
  have enterR (rec : Model.ExceptionRecord) (ht : rec.exceptype = .Exception_FPTrappedException)
      (hp : rec.pavalid = false) : CA0 (Impl.Forms.ScalarFP.enter rec) := by
    unfold Impl.Forms.ScalarFP.enter
    refine askEL2_guard0 ?_ (take_el1 rec ht hp)
    simp only [↓reduceIte]
    exact testRegs_guard (take_el2 (fun _ hr => hr.1.2) rec ht hp) (ca_of_ca0 (take_el1 rec ht hp))
  have trap (acc : BitVec 8) : CA0 (Impl.Forms.ScalarFP.trapProgram acc) := by
    unfold Impl.Forms.ScalarFP.trapProgram
    refine choose fun _ => choose fun _ => choose fun _ => choose fun _ =>
      enterR _ rfl rfl
  have signal : CA0 (Impl.Forms.ScalarFP.takeFP except) := by
    unfold Impl.Forms.ScalarFP.takeFP
    exact choose fun _ => bump (trap _)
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
