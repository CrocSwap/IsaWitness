/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPCompare
public import IsaWitness.Std.Forms.ScalarFP.PrecisionForm
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPCompare
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPArithmetic
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPOccurrence
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPNaNControl
import all IsaWitness.Std.Forms.ScalarFP.PrecisionForm
import all IsaWitness.Std.Forms.ScalarFP.PrecisionValue
import all IsaWitness.Std.Forms.ScalarFP.UnpackBounds
import all IsaWitness.Std.Forms.ScalarFP.Exception
import all IsaWitness.Std.Forms.ScalarFP.Effects

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.ScalarFP
set_option autoImplicit false

private theorem precision_source_format (x : Fcvt.Fields) {input output : Format}
    (selected : Fcvt.formats x = some (input, output)) :
    Format.select x.ftype = some input := by
  unfold Fcvt.formats at selected
  split at selected
  · cases selected
  · cases src : Format.select x.ftype with
    | none => simp [src] at selected
    | some source =>
      cases dst : Format.select x.opc with
      | none => simp [src, dst] at selected
      | some destination =>
        rw [src, dst] at selected
        change some (source, destination) = some (input, output) at selected
        cases selected
        rfl

private theorem precision_body_pair (real : Type) [SailReal real] (bti : Bool) (x : Fcvt.Fields)
    (s1 s2 t1 t2 : State)
    (inputs : ScalarCalculationInputs x.ftype (fun fmt => SimdReg.readV (Fcvt.src x) fmt.bits) s1 s2)
    (regs : UserContentRegsEq s1.regs s2.regs)
    (rest : {s1 with regs := s2.regs, mem := s2.mem, events := s2.events} = s2)
    (left : (Fcvt.body real bti x).run s1 = .ok () t1)
    (right : (Fcvt.body real bti x).run s2 = .ok () t2) :
    UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := by
  classical
  by_cases laws : SailReal.Laws real
  · letI := laws
    rw [Fcvt.body, Case.ofLawful_prog] at left right
    cases selected : Fcvt.formats x with
    | none =>
      have bad := run_eodTail bti (.raise (fun _ => .Error_Undefined ())) s1 t1
        (by simpa only [Fcvt.tail, selected, Fcvt.invalid] using left)
      rw [Prog.run_raise] at bad
      cases bad
    | some formats =>
      rcases formats with ⟨input, output⟩
      have getInput := precision_source_format x selected
      exact calculation_publicPair output (Fcvt.dst x) (Fcvt.dst x) (SimdReg.readV (Fcvt.src x) input.bits)
        (Precision.convert (real := real) input output) s1 s2 t1 t2
        (inputs.2 input getInput) inputs.1 regs rest
        (run_eodTail bti _ _ _ (by simpa only [Fcvt.tail, selected, Fcvt.valid, Precision.program] using left))
        (run_eodTail bti _ _ _ (by simpa only [Fcvt.tail, selected, Fcvt.valid, Precision.program] using right))
  · simp only [Fcvt.body, Case.ofLawful, dite_eq_right laws, Prog.run_done] at left right
    cases left
    cases right
    exact ⟨regs, rest⟩

theorem fcvt_formStepSoundOn :
    FormStepSoundOn (classifyForm Fcvt.witness) Fcvt.witness
      (fun x => ScalarCalculationInputs x.ftype (fun fmt => SimdReg.readV (Fcvt.src x) fmt.bits)) := by
  refine pureRealEod_formStepSoundOn Fcvt.witness Fcvt.body rfl (Or.inr rfl) _ ?_ precision_body_pair
  intro x s1 s2 inputs
  exact scalarCalcInput_prefix x.ftype (fun fmt => SimdReg.readV (Fcvt.src x) fmt.bits)
    Fcvt.form.seeIndex [] (fun _ _ => rfl) inputs

theorem fcvt_operandsDependOnUser (s : State) :
    let x : Fcvt.Fields := ⟨⟨0, 1, 0, 1⟩, by unfold Fcvt.reservedFree; decide +kernel⟩
    ∃ left right, UserContentRegsEq left.regs right.regs ∧ PublicFPControl left right ∧
      ¬ ScalarCalculationInputs x.ftype (fun fmt => SimdReg.readV (Fcvt.src x) fmt.bits) left right := by
  dsimp only
  let left := nanSourceState s 0x7fc00000
  let right := nanSourceState s 0x7f800001
  refine ⟨left, right, nanSources_public s _ _, PublicFPControl.intro rfl, ?_⟩
  intro inputs
  have same := (inputs.2 .single rfl).eq
  change SimdReg.readV 0 32 left.regs = SimdReg.readV 0 32 right.regs at same
  rw [nanSource_read, nanSource_read] at same
  exact (by decide : (0x7fc00000#32) ≠ 0x7f800001#32) same

theorem checkedNaN {real : Type} [SailReal real] [SailReal.Laws real] (signaling : Bool) :
    checkedOperand ((if signaling then FPType.FPType_SNaN else FPType.FPType_QNaN), (0 : real)) := by
  cases signaling <;> exact finiteOther (by simp [finiteType])

/-- Binary32 to binary64 conversion processes both NaNs and advances the
invalid-operation occurrence only for the signaling input at FPCR zero. -/
theorem fcvt_nan_changesOccurrence {real : Type} [SailReal real] [SailReal.Laws real] (s : State) :
    ∃ left right,
      ((Precision.afterUnpack .single .double 0x7fc00000#32 0#64 .fpcr
        ⟨(.FPType_QNaN, 0#1, (0 : real)), checkedNaN false⟩).lower (fun _ => .done)).run s =
          .ok () left ∧
      ((Precision.afterUnpack .single .double 0x7f800001#32 0#64 .fpcr
        ⟨(.FPType_SNaN, 0#1, (0 : real)), checkedNaN true⟩).lower (fun _ => .done)).run s =
          .ok () right ∧
      right.choiceOcc.getD 890 0 = left.choiceOcc.getD 890 0 + 1 := by
  let reached := bumpState 964 (bumpState 963 s)
  let out := {bumpState 890 reached with regs := setCumulative .FPExc_InvalidOp reached.regs}
  refine ⟨reached, out, ?_, ?_, signalingNaN_changes_occurrence reached⟩
  · rfl
  · simp (config := {decide := true}) only [Precision.afterUnpack, Precision.altHalf,
      Precision.nan, Precision.convertNaN, Effects.signal, Bind.bind, Effects.bind,
      Effects.lower, Pure.pure, ↓reduceIte, ↓reduceDIte, processException,
      exceptionGate, setFlag, Prog.run_bump, Prog.run_setRegs, Prog.run_done]
    rfl

end IsaWitness.Std.Leak
end
