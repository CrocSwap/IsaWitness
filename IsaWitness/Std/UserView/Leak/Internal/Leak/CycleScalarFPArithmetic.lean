/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPControl
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleFormPremises
public import IsaWitness.Std.Forms.ScalarFP.LawfulStep
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleFormPremises
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPOccurrence
import all IsaWitness.Std.Kit.RealBtiStep
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.FormClass
import all IsaWitness.Std.Forms.ScalarFP.LawfulStep
import all IsaWitness.Std.Forms.ScalarFP.Control

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.Forms.ScalarFP
set_option autoImplicit false

/-- Required inputs for a scalar calculation in the decoded format. -/
def ScalarCalculationInputs {α : Format → Type} (ftype : BitVec 2)
    (read : (fmt : Format) → Regs → α fmt) (left right : State) : Prop :=
  PublicFPControl left right ∧
    ∀ fmt, Format.select ftype = some fmt → PublicFPOperands (read fmt) left right

private theorem scalarCalcInput_prefix {α : Format → Type} (ftype : BitVec 2)
    (read : (fmt : Format) → Regs → α fmt) (see : Int) (sites : List Nat)
    (keeps : ∀ fmt r, read fmt (Register.SEE.set see r) = read fmt r)
    {s1 s2 : State} (inputs : ScalarCalculationInputs ftype read s1 s2) :
    ScalarCalculationInputs ftype read
      (BtiStep.bumpsState sites {s1 with regs := Register.SEE.set see s1.regs})
      (BtiStep.bumpsState sites {s2 with regs := Register.SEE.set see s2.regs}) := by
  refine ⟨PublicFPControl.intro ?_, ?_⟩
  · simp only [BtiStep.bumpsState_regs]
    exact inputs.1
  · intro fmt selected
    apply PublicFPOperands.intro
    simp only [BtiStep.bumpsState_regs, keeps]
    exact (inputs.2 fmt selected).eq

theorem formatCalculation_publicPair {α : Format → Type} (ftype : BitVec 2) (d m : Fin 32)
    (read : (fmt : Format) → Regs → α fmt)
    (arith : (fmt : Format) → α fmt → BitVec 64 → Effects (BitVec fmt.bits))
    (s1 s2 t1 t2 : State) (inputs : ScalarCalculationInputs ftype read s1 s2)
    (regs : UserContentRegsEq s1.regs s2.regs)
    (rest : {s1 with regs := s2.regs, mem := s2.mem, events := s2.events} = s2)
    (left : (formatProgram ftype
      (fun fmt => calculation fmt d m (read fmt) (arith fmt))).run s1 = .ok () t1)
    (right : (formatProgram ftype
      (fun fmt => calculation fmt d m (read fmt) (arith fmt))).run s2 = .ok () t2) :
    UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := by
  have paired (fmt : Format) (selected : Format.select ftype = some fmt) :=
    calculation_publicPair fmt d m (read fmt) (arith fmt) s1 s2 t1 t2
      (inputs.2 fmt selected) inputs.1 regs rest
  cases selected : Format.select ftype with
  | none =>
    simp only [formatProgram, selected, Prog.run_raise] at left
    cases left
  | some fmt =>
    cases fmt with
    | single =>
      exact paired .single selected
        (by simpa only [formatProgram, selected] using left)
        (by simpa only [formatProgram, selected] using right)
    | double =>
      exact paired .double selected
        (by simpa only [formatProgram, selected] using left)
        (by simpa only [formatProgram, selected] using right)
    | half =>
      have feature := publicFeature .FEAT_FP16 regs
      cases fp16 : featureAt s1.regs .FEAT_FP16
      · simp only [formatProgram, selected, SimdAccess.testRegs, Prog.run_test, fp16,
          Bool.false_eq_true, ↓reduceIte, Prog.run_raise] at left
        cases left
      · have fp16' := feature.symm.trans fp16
        exact paired .half selected
          (by simpa only [formatProgram, selected, SimdAccess.testRegs, Prog.run_test, fp16, ↓reduceIte] using left)
          (by simpa only [formatProgram, selected, SimdAccess.testRegs, Prog.run_test, fp16', ↓reduceIte] using right)

private theorem bti_pureTail_of_success (p : Prog) (s t : State)
    (h : (Prog.test btiFault
      (.call (fun s => .exc (.branchTargetException (pcBits s))) (fun _ => p)) p).run s = .ok () t) :
    p.run s = .ok () t := by
  cases fault : btiFault s
  · simpa only [Prog.run_test, fault, Bool.false_eq_true, ↓reduceIte] using h
  · simp only [Prog.run_test, fault, ↓reduceIte, Prog.run_call] at h
    cases result : (Call.exc (.branchTargetException (pcBits s))).run s with
    | error e failed => rw [result] at h; cases h
    | ok a u =>
      have guard : isEntryGuardCall (Call.exc (.branchTargetException (pcBits s))).kind = true := by
        change isEntryGuardCall .branchTargetException = true
        rfl
      exact False.elim (entryGuardCall_noOk _ guard s a u result)

private theorem bumpsState_rest_eq (sites : List Nat) (left right : State)
      (h : {left with regs := right.regs, mem := right.mem, events := right.events} = right) :
      { (BtiStep.bumpsState sites left) with
        regs := (BtiStep.bumpsState sites right).regs
        mem := (BtiStep.bumpsState sites right).mem
        events := (BtiStep.bumpsState sites right).events } =
        BtiStep.bumpsState sites right := by
  induction sites generalizing left right with
  | nil => exact h
  | cons site sites ih =>
    apply ih (bumpState site left) (bumpState site right)
    cases left; cases right; cases h; rfl

theorem pureLawfulCalculation_formStepSoundOn {form : Form} (W : FormWitness form)
    {α : W.spec.Fields → Format → Type}
    (exec : LawfulStep.LawfulExecSpec W.spec.Fields) (sites : List Nat)
    (hcases : W.spec.cases = RealBtiStep.cases exec.total form.seeIndex sites)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly)
    (ftype : W.spec.Fields → BitVec 2)
    (read : (x : W.spec.Fields) → (fmt : Format) → Regs → α x fmt)
    (keeps : ∀ x fmt r, read x fmt (Register.SEE.set form.seeIndex r) = read x fmt r)
    (body : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : W.spec.Fields)
      (s1 s2 t1 t2 : State),
        ScalarCalculationInputs (ftype x) (read x) s1 s2 →
        UserContentRegsEq s1.regs s2.regs →
        {s1 with regs := s2.regs, mem := s2.mem, events := s2.events} = s2 →
        (exec.prog real x).run s1 = .ok () t1 →
        (exec.prog real x).run s2 = .ok () t2 →
        UserContentRegsEq t1.regs t2.regs ∧
          {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2) :
    FormStepSoundOn (classifyForm W) W (fun x => ScalarCalculationInputs (ftype x) (read x)) := by
  refine ⟨rfl, ?_⟩
  intro c hc real _ x D s1 s2 t1 t2 safe1 safe2 inputs low run1 run2 _ _ _ _
  obtain ⟨_, events, _, mem⟩ :=
    pureOrEntryGuard_cycleLeak_and_mem W hpure c hc real x D s1 s2 t1 t2 safe1 safe2 low run1 run2
  rw [hcases] at hc
  let r1 := Register.SEE.set form.seeIndex s1.regs
  let r2 := Register.SEE.set form.seeIndex s2.regs
  let a1 := {s1 with regs := r1}
  let a2 := {s2 with regs := r2}
  let u1 := BtiStep.bumpsState sites a1
  let u2 := BtiStep.bumpsState sites a2
  have related : UserContentRegsEq u1.regs u2.regs := by
    change UserContentRegsEq (BtiStep.bumpsState sites a1).regs (BtiStep.bumpsState sites a2).regs
    rw [BtiStep.bumpsState_regs, BtiStep.bumpsState_regs]
    exact userContentRegsEq_SEE_set form.seeIndex low.regs
  have initialRest : {a1 with regs := a2.regs, mem := a2.mem, events := a2.events} = a2 := by
    have old := low.rest
    cases s1; cases s2; cases old; rfl
  have inputs' := scalarCalcInput_prefix (ftype x) (read x) form.seeIndex sites (keeps x) inputs
  have pairRun (left : (exec.total.prog real x).run u1 = .ok () t1)
      (right : (exec.total.prog real x).run u2 = .ok () t2) :
      UserContentRegsEq t1.regs t2.regs ∧
        {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := by
    classical
    by_cases law : SailReal.Laws real
    · letI := law
      rw [exec.total_prog] at left right
      exact body real x u1 u2 t1 t2 inputs' related (bumpsState_rest_eq sites a1 a2 initialRest) left right
    · simp only [LawfulStep.LawfulExecSpec.total, Case.ofLawful, dite_eq_right law,
        Prog.run_done] at left right
      have end1 : u1 = t1 := congrArg resultState left
      have end2 : u2 = t2 := congrArg resultState right
      rw [← end1, ← end2]
      exact ⟨related, bumpsState_rest_eq sites a1 a2 initialRest⟩
  have paired : UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact pairRun
        (by simpa only [RealBtiStep.caseOff, RealBtiStep.ExecSpec.forCarrier, BtiStep.caseOff, BtiStep.decodePrefix,
          Prog.run_setRegs, BtiStep.run_bumps] using run1)
        (by simpa only [RealBtiStep.caseOff, RealBtiStep.ExecSpec.forCarrier, BtiStep.caseOff, BtiStep.decodePrefix,
          Prog.run_setRegs, BtiStep.run_bumps] using run2)
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [RealBtiStep.caseOn, RealBtiStep.ExecSpec.forCarrier, BtiStep.caseOn, BtiStep.decodePrefix,
        Prog.run_setRegs, BtiStep.run_bumps] at run1 run2
      exact pairRun (bti_pureTail_of_success _ u1 _ run1) (bti_pureTail_of_success _ u2 _ run2)
    cases hc
  exact ⟨events, ⟨paired.1, mem, paired.2⟩⟩

end IsaWitness.Std.Leak
end
