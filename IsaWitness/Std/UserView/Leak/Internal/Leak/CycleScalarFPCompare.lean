/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPArithmetic
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBranchInputs
public import IsaWitness.Std.Forms.ScalarFP.CompareForms
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePure
import all IsaWitness.Std.UserView.Leak.Internal.Leak
import all IsaWitness.Std.Forms.Conditional.Common
import all IsaWitness.Std.Forms.ScalarFP.CompareValue
import all IsaWitness.Std.Forms.ScalarFP.SignValue
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleFormPremises
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPArithmetic
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPOccurrence
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPNaNControl
import all IsaWitness.Std.Forms.ScalarFP.Special
import all IsaWitness.Std.Forms.ScalarFP.Effects
import all IsaWitness.Std.Forms.ScalarFP.Exception
import all IsaWitness.Std.Model.BtiStep

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.ScalarFP
set_option autoImplicit false

private theorem sampleRegisters_public {r1 r2 : Regs} (related : UserContentRegsEq r1 r2) :
    Register.SPESampleEvents.get r1 = Register.SPESampleEvents.get r2 ∧
    Register.SPESampleSubclass.get r1 = Register.SPESampleSubclass.get r2 := by
  have events := congrArg Register.SPESampleEvents.get related.symm
  have subclass := congrArg Register.SPESampleSubclass.get related.symm
  constructor
  · simpa [userContentOf, Register.SPESampleEvents, Register.TPIDR_EL0, Register.TPIDR2_EL0,
      Register.SPSR_EL1, Register.SPSR_EL2, Regs.ref_BitVec_64, RegMap.set] using events
  · simpa [userContentOf, Register.SPESampleSubclass, Regs.ref_BitVec_8] using subclass

private theorem paired_sampleRegisters (taken : Bool) {r1 r2 : Regs}
    (related : UserContentRegsEq r1 r2) :
    UserContentRegsEq (Forms.Conditional.recordSample taken r1)
      (Forms.Conditional.recordSample taken r2) := by
  obtain ⟨events, subclass⟩ := sampleRegisters_public related
  unfold Forms.Conditional.recordSample
  rw [events, subclass]
  let put := Register.SPESampleOpType.set .OpType_Other ∘ Register.SPESampleClass.set 0#2 ∘
    Register.SPESampleSubclass.set (Forms.Conditional.subclassBits (Register.SPESampleSubclass.get r2)) ∘
    Register.SPESampleEvents.set (Forms.Conditional.eventBits taken (Register.SPESampleEvents.get r2))
  change UserContentRegsEq (put r1) (put r2)
  unfold UserContentRegsEq at related ⊢
  refine (congrArg put related).trans ?_
  unfold userContentOf
  simp only [put, Function.comp_apply, Register.SPESampleOpType, Register.SPESampleClass,
    Register.SPESampleSubclass, Register.SPESampleEvents, Register.TPIDR_EL0, Register.TPIDR2_EL0,
    Register.SPSR_EL1, Register.SPSR_EL2, Regs.ref_BitVec_2, Regs.ref_BitVec_8, Regs.ref_BitVec_64]
  congr 1
  funext k
  by_cases hit : k = .SPESampleEvents <;> simp [RegMap.set, hit]

private theorem pair_sample (taken : Bool) :
    PureProgramPair (Forms.Conditional.sampleProg taken) (Forms.Conditional.sampleProg taken) := by
  unfold Forms.Conditional.sampleProg
  apply PureProgramPair.test
  · intro s1 s2 h
    change s1.regs.bank_Bool .SPESampleInFlight = s2.regs.bank_Bool .SPESampleInFlight
    rw [userContentRegsEq_bank_Bool h]
  · intro s1 s2 t1 t2 regs rest h1 h2
    simp only [Prog.run_setRegs, Prog.run_done] at h1 h2
    cases h1; cases h2
    exact ⟨paired_sampleRegisters taken regs, by cases s1; cases s2; cases rest; rfl⟩
  · exact PureProgramPair.done


private theorem pair_finish (sample : Option Bool) (flags : BitVec 4) :
    PureProgramPair (Compare.finish sample flags) (Compare.finish sample flags) := by
  unfold Compare.finish
  apply PureProgramPair.setRegs
  · intro l mem
    rcases List.mem_singleton.mp mem with rfl
    exact isUserContentFootprintLoc_nzcv
  · cases sample
    · exact PureProgramPair.done
    · exact pair_sample _

def compareZeroOperand : Compare.Selection → Bool
  | .uncond zero => zero
  | .cond .. => false

def compareOperands (kind : Compare.Selection) (fmt : Format) (n m : Fin 32) (r : Regs) :
    BitVec fmt.bits × BitVec fmt.bits :=
  (SimdReg.readV n fmt.bits r, Compare.operand fmt m (compareZeroOperand kind) r)

/-- Only conditional FP compares read a condition-code operand. -/
def compareDecision : Compare.Selection → Regs → Bool
  | .uncond _, _ => true
  | .cond cond _, r => Forms.Conditional.holds cond r.PSTATE

/-- A scalar compare uses the selected-width operands, FPCR, and any
decoded condition decision. -/
def ScalarCompareInputs (kind : Compare.Selection) (ftype : BitVec 2) (n m : Fin 32)
    (left right : State) : Prop :=
  ScalarCalculationInputs ftype (fun fmt => compareOperands kind fmt n m) left right ∧
    PublicBranchInputs (compareDecision kind) left right

private noncomputable def fixedFPCompare (real : Type) [SailReal real] (kind : Compare.Selection)
    (fmt : Format) (args : BitVec fmt.bits × BitVec fmt.bits) (fpcr : BitVec 64)
    (signal : Bool) (decision : Bool) : Prog :=
  let compare := Compare.value (real := real) fmt args.1 args.2 signal fpcr
  match kind with
  | .uncond _ => compare.lower (Compare.finish none)
  | .cond _ flags => .bump 669 <|
    if decision then compare.lower (Compare.finish (some true)) else Compare.finish (some false) flags

private theorem compare_readback (real : Type) [SailReal real] (kind : Compare.Selection)
    (fmt : Format) (n m : Fin 32) (signal : Bool) (s : State) :
    (Compare.program (real := real) kind fmt n m signal).run s =
      (SimdAccess.checkFpen (fixedFPCompare real kind fmt
        (compareOperands kind fmt n m s.regs) (fpcrAt s.regs) signal
        (compareDecision kind s.regs))).run s := by
  unfold Compare.program
  apply checkFpen_congr_at
  intro t regs
  cases kind with
  | uncond compareZero =>
    simp only [Compare.calculate, fixedFPCompare, compareOperands, compareZeroOperand,
      Prog.run_peek, regs]
  | cond condition flags =>
    have advanced : (bumpState 669 t).regs = s.regs := regs
    cases decision : Forms.Conditional.holds condition s.regs.PSTATE <;>
      simp only [Compare.calculate, Prog.run_bump, Prog.run_test, Prog.run_peek, fixedFPCompare,
        compareOperands, compareZeroOperand, compareDecision, advanced, decision,
        Bool.false_eq_true, ↓reduceIte]

private theorem fixedFPCompare_pair (real : Type) [SailReal real] (kind : Compare.Selection)
    (fmt : Format) (args : BitVec fmt.bits × BitVec fmt.bits) (fpcr : BitVec 64)
    (signal : Bool) (decision : Bool) :
    PureProgramPair (fixedFPCompare real kind fmt args fpcr signal decision)
      (fixedFPCompare real kind fmt args fpcr signal decision) := by
  cases kind with
  | uncond compareZero =>
    exact Effects.lower_publicPair _ (pair_finish none)
  | cond condition flags =>
    apply PureProgramPair.bump
    cases decision
    · exact pair_finish (some false) flags
    · exact Effects.lower_publicPair _ (pair_finish (some true))

private theorem compareProgram_pair (real : Type) [SailReal real] (kind : Compare.Selection)
    (fmt : Format) (n m : Fin 32) (signal : Bool) (s1 s2 t1 t2 : State)
    (fpcr : PublicFPControl s1 s2)
    (operands : PublicFPOperands (compareOperands kind fmt n m) s1 s2)
    (decision : PublicBranchInputs (compareDecision kind) s1 s2)
    (regs : UserContentRegsEq s1.regs s2.regs)
    (rest : {s1 with regs := s2.regs, mem := s2.mem, events := s2.events} = s2)
    (left : (Compare.program (real := real) kind fmt n m signal).run s1 = .ok () t1)
    (right : (Compare.program (real := real) kind fmt n m signal).run s2 = .ok () t2) :
    UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := by
  rw [compare_readback] at left right
  rw [← operands.eq, ← fpcr.fpcrAt_eq, ← decision.eq] at right
  exact (PureProgramPair.checkFpen (fixedFPCompare_pair real kind fmt _ _ _ _)).paired
    s1 s2 t1 t2 regs rest left right

noncomputable def selectedEod (ftype : BitVec 2) (bti : Bool) (body : Format → Prog) : Prog :=
  let invalid := EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))
  match Format.select ftype with
  | none => invalid
  | some .half => SimdAccess.testRegs (fun r => featureAt r .FEAT_FP16)
      (body .half) invalid
  | some .single => body .single
  | some .double => body .double

private theorem run_eodTail (bti : Bool) (p : Prog) (s t : State)
    (h : (EodCases.eodW bti p).run s = .ok () t) : p.run s = .ok () t := by
  cases bti
  · exact h
  · exact bti_pureTail_of_success p s t h


private theorem selectedEod_publicPair (ftype : BitVec 2) (bti : Bool) (body : Format → Prog)
    (s1 s2 t1 t2 : State) (regs : UserContentRegsEq s1.regs s2.regs)
    (runPair : ∀ fmt, Format.select ftype = some fmt →
      (body fmt).run s1 = .ok () t1 → (body fmt).run s2 = .ok () t2 →
      UserContentRegsEq t1.regs t2.regs ∧
        {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2)
    (left : (selectedEod ftype bti body).run s1 = .ok () t1)
    (right : (selectedEod ftype bti body).run s2 = .ok () t2) :
    UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := by
  cases selected : Format.select ftype with
  | none =>
    have bad := run_eodTail bti (.raise (fun _ => .Error_Undefined ())) s1 t1
      (by simpa only [selectedEod, selected] using left)
    rw [Prog.run_raise] at bad
    cases bad
  | some fmt =>
    cases fmt with
    | single =>
      exact runPair .single selected
        (by simpa only [selectedEod, selected] using left)
        (by simpa only [selectedEod, selected] using right)
    | double =>
      exact runPair .double selected
        (by simpa only [selectedEod, selected] using left)
        (by simpa only [selectedEod, selected] using right)
    | half =>
      cases fp16 : featureAt s1.regs .FEAT_FP16
      · have bad := run_eodTail bti (.raise (fun _ => .Error_Undefined ())) s1 t1
          (by simpa only [selectedEod, selected, SimdAccess.testRegs, Prog.run_test, fp16,
            Bool.false_eq_true, ↓reduceIte] using left)
        rw [Prog.run_raise] at bad
        cases bad
      · have fp16' := (publicFeature .FEAT_FP16 regs).symm.trans fp16
        exact runPair .half selected
          (by simpa only [selectedEod, selected, SimdAccess.testRegs, Prog.run_test, fp16, ↓reduceIte] using left)
          (by simpa only [selectedEod, selected, SimdAccess.testRegs, Prog.run_test, fp16', ↓reduceIte] using right)

theorem compareBody_publicPair (real : Type) [SailReal real] (kind : Compare.Selection)
    (ftype : BitVec 2) (n m : Fin 32) (signal bti : Bool) (s1 s2 t1 t2 : State)
    (inputs : ScalarCompareInputs kind ftype n m s1 s2)
    (regs : UserContentRegsEq s1.regs s2.regs)
    (rest : {s1 with regs := s2.regs, mem := s2.mem, events := s2.events} = s2)
    (left : (selectedEod ftype bti (fun fmt => EodCases.eodW bti (Compare.program (real := real) kind fmt n m signal))).run s1 =
      .ok () t1)
    (right : (selectedEod ftype bti (fun fmt => EodCases.eodW bti (Compare.program (real := real) kind fmt n m signal))).run s2 =
      .ok () t2) :
    UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := by
  exact selectedEod_publicPair ftype bti _ s1 s2 t1 t2 regs
    (fun fmt selected l r => compareProgram_pair real kind fmt n m signal s1 s2 t1 t2
      inputs.1.1 (inputs.1.2 fmt selected) inputs.2 regs rest
      (run_eodTail bti _ _ _ l) (run_eodTail bti _ _ _ r)) left right

private theorem pureRealEod_formStepSoundOn {form : Form} (W : FormWitness form)
    (program : Sign.RealEndOfDecode.Program W.spec.Fields)
    (casesEq : W.spec.cases = Sign.RealEndOfDecode.cases program form.seeIndex)
    (shape : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly)
    (entry : W.spec.Fields → State → State → Prop)
    (keeps : ∀ x s1 s2, entry x s1 s2 →
      entry x {s1 with regs := Register.SEE.set form.seeIndex s1.regs}
        {s2 with regs := Register.SEE.set form.seeIndex s2.regs})
    (body : ∀ (real : Type) [SailReal real] (bti : Bool) (x : W.spec.Fields)
      (s1 s2 t1 t2 : State), entry x s1 s2 → UserContentRegsEq s1.regs s2.regs →
        {s1 with regs := s2.regs, mem := s2.mem, events := s2.events} = s2 →
        (program real bti x).run s1 = .ok () t1 →
        (program real bti x).run s2 = .ok () t2 →
        UserContentRegsEq t1.regs t2.regs ∧
          {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2) :
    FormStepSoundOn (classifyForm W) W entry := by
  refine ⟨rfl, ?_⟩
  intro c hc real _ x D s1 s2 t1 t2 safe1 safe2 inputs low left right _ _ _ _
  obtain ⟨_, events, _, mem⟩ :=
    pureOrEntryGuard_cycleLeak_and_mem W shape c hc real x D s1 s2 t1 t2 safe1 safe2 low left right
  rw [casesEq] at hc
  let u1 := {s1 with regs := Register.SEE.set form.seeIndex s1.regs}
  let u2 := {s2 with regs := Register.SEE.set form.seeIndex s2.regs}
  have regs : UserContentRegsEq u1.regs u2.regs :=
    userContentRegsEq_SEE_set form.seeIndex low.regs
  have rest : {u1 with regs := u2.regs, mem := u2.mem, events := u2.events} = u2 := by
    have old := low.rest
    cases s1; cases s2; cases old; rfl
  have pair (bti : Bool) (l : ((Sign.RealEndOfDecode.caseB program form.seeIndex bti).prog real x).run s1 = .ok () t1)
      (r : ((Sign.RealEndOfDecode.caseB program form.seeIndex bti).prog real x).run s2 = .ok () t2) :=
    body real bti x u1 u2 t1 t2 (keeps x s1 s2 inputs) regs rest
      (by simpa only [Sign.RealEndOfDecode.caseB, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, BtiStep.bumpsState, List.foldl_nil, u1, u2] using l)
      (by simpa only [Sign.RealEndOfDecode.caseB, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, BtiStep.bumpsState, List.foldl_nil, u1, u2] using r)
  have paired : UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact pair false left right
    rcases List.mem_cons.mp hc with rfl | hc
    · exact pair true left right
    cases hc
  exact ⟨events, ⟨paired.1, mem, paired.2⟩⟩

private theorem compareInputs_SEE (kind : Compare.Selection) (ftype : BitVec 2)
    (n m : Fin 32) (see : Int) (s1 s2 : State)
    (inputs : ScalarCompareInputs kind ftype n m s1 s2) :
    ScalarCompareInputs kind ftype n m {s1 with regs := Register.SEE.set see s1.regs}
      {s2 with regs := Register.SEE.set see s2.regs} := by
  refine ⟨?_, PublicBranchInputs.intro ?_⟩
  · exact scalarCalcInput_prefix ftype (fun fmt => compareOperands kind fmt n m) see []
      (by intro fmt r; cases kind <;> rfl) inputs.1
  · cases kind
    · rfl
    · exact inputs.2.eq


theorem fcmp_formStepSoundOn :
    FormStepSoundOn (classifyForm Fcmp.witness) Fcmp.witness
      (fun x => ScalarCompareInputs (Fcmp.selection x) x.ftype (Fcmp.srcN x) (Fcmp.srcM x)) := by
  refine pureRealEod_formStepSoundOn Fcmp.witness Fcmp.body rfl (Or.inr rfl) _
    (fun x => compareInputs_SEE (Fcmp.selection x) x.ftype (Fcmp.srcN x) (Fcmp.srcM x) Fcmp.form.seeIndex) ?_
  intro real _ bti x s1 s2 t1 t2 inputs regs rest left right
  exact compareBody_publicPair real (Fcmp.selection x) x.ftype (Fcmp.srcN x) (Fcmp.srcM x)
    false bti s1 s2 t1 t2 inputs regs rest left right

theorem fcmpe_formStepSoundOn :
    FormStepSoundOn (classifyForm Fcmpe.witness) Fcmpe.witness
      (fun x => ScalarCompareInputs (Fcmpe.selection x) x.ftype (Fcmpe.srcN x) (Fcmpe.srcM x)) := by
  refine pureRealEod_formStepSoundOn Fcmpe.witness Fcmpe.body rfl (Or.inr rfl) _
    (fun x => compareInputs_SEE (Fcmpe.selection x) x.ftype (Fcmpe.srcN x) (Fcmpe.srcM x) Fcmpe.form.seeIndex) ?_
  intro real _ bti x s1 s2 t1 t2 inputs regs rest left right
  exact compareBody_publicPair real (Fcmpe.selection x) x.ftype (Fcmpe.srcN x) (Fcmpe.srcM x)
    true bti s1 s2 t1 t2 inputs regs rest left right

theorem fccmp_formStepSoundOn :
    FormStepSoundOn (classifyForm Fccmp.witness) Fccmp.witness
      (fun x => ScalarCompareInputs (Fccmp.selection x) x.ftype (Fccmp.srcN x) (Fccmp.srcM x)) := by
  refine pureRealEod_formStepSoundOn Fccmp.witness Fccmp.body rfl (Or.inr rfl) _
    (fun x => compareInputs_SEE (Fccmp.selection x) x.ftype (Fccmp.srcN x) (Fccmp.srcM x) Fccmp.form.seeIndex) ?_
  intro real _ bti x s1 s2 t1 t2 inputs regs rest left right
  exact compareBody_publicPair real (Fccmp.selection x) x.ftype (Fccmp.srcN x) (Fccmp.srcM x)
    false bti s1 s2 t1 t2 inputs regs rest left right

private theorem compareOperandCounterexample (s : State) (kind : Compare.Selection)
    (a b : BitVec 32) (different : a ≠ b) :
    ∃ left right, UserContentRegsEq left.regs right.regs ∧ PublicFPControl left right ∧
      PublicBranchInputs (compareDecision kind) left right ∧
      ¬ ScalarCalculationInputs 0#2 (fun fmt => compareOperands kind fmt 0 1) left right := by
  let left := nanSourceState s a
  let right := nanSourceState s b
  refine ⟨left, right, nanSources_public s a b, PublicFPControl.intro rfl, ?_, ?_⟩
  · cases kind <;> exact PublicBranchInputs.intro rfl
  · intro inputs
    have same := congrArg Prod.fst ((inputs.2 .single rfl).eq)
    change SimdReg.readV 0 32 left.regs = SimdReg.readV 0 32 right.regs at same
    rw [nanSource_read, nanSource_read] at same
    exact different same

theorem fcmp_operandsDependOnUser (s : State) :
    let x : Fcmp.Fields := ⟨0, 1, 0, 1⟩
    ∃ left right, UserContentRegsEq left.regs right.regs ∧ PublicFPControl left right ∧
      ¬ ScalarCompareInputs (Fcmp.selection x) x.ftype (Fcmp.srcN x) (Fcmp.srcM x) left right := by
  dsimp only
  obtain ⟨left, right, regs, fpcr, _, operands⟩ :=
    compareOperandCounterexample s (.uncond true) 0x7fc00000 0x7f800001 (by decide)
  exact ⟨left, right, regs, fpcr, fun same => operands same.1⟩

theorem fcmpe_operandsDependOnUser (s : State) :
    let x : Fcmpe.Fields := ⟨0, 1, 0, 1⟩
    ∃ left right, UserContentRegsEq left.regs right.regs ∧ PublicFPControl left right ∧
      ¬ ScalarCompareInputs (Fcmpe.selection x) x.ftype (Fcmpe.srcN x) (Fcmpe.srcM x) left right := by
  dsimp only
  obtain ⟨left, right, regs, fpcr, _, operands⟩ :=
    compareOperandCounterexample s (.uncond true) 0 0x7fc00000 (by decide)
  exact ⟨left, right, regs, fpcr, fun same => operands same.1⟩

theorem fccmp_operandsDependOnUser (s : State) :
    let x : Fccmp.Fields := ⟨0, 1, 0, 0, 0⟩
    ∃ left right, UserContentRegsEq left.regs right.regs ∧ PublicFPControl left right ∧
      PublicBranchInputs (compareDecision (Fccmp.selection x)) left right ∧
      ¬ ScalarCompareInputs (Fccmp.selection x) x.ftype (Fccmp.srcN x) (Fccmp.srcM x) left right := by
  dsimp only
  let taken := {s with regs := {s.regs with PSTATE := {s.regs.PSTATE with Z := 1#1}}}
  obtain ⟨left, right, regs, fpcr, branch, operands⟩ :=
    compareOperandCounterexample taken (.cond 0 0) 0x7fc00000 0x7f800001 (by decide)
  exact ⟨left, right, regs, fpcr, branch, fun same => operands same.1⟩

theorem fccmp_conditionDependsOnUser (s : State) :
    let x : Fccmp.Fields := ⟨0, 1, 0, 0, 0⟩
    ∃ left right, UserContentRegsEq left.regs right.regs ∧
      ScalarCalculationInputs x.ftype
        (fun fmt => compareOperands (Fccmp.selection x) fmt (Fccmp.srcN x) (Fccmp.srcM x)) left right ∧
      ¬ PublicBranchInputs (compareDecision (Fccmp.selection x)) left right := by
  dsimp only
  let yes := {s with regs := {s.regs with PSTATE := {s.regs.PSTATE with Z := 1#1}}}
  let no := {s with regs := {s.regs with PSTATE := {s.regs.PSTATE with Z := 0#1}}}
  refine ⟨yes, no, userContentRegsEq_of_key (d := s.regs) rfl,
    ⟨PublicFPControl.intro rfl, fun _ _ => PublicFPOperands.intro rfl⟩, ?_⟩
  intro inputs
  have decision := inputs.eq
  change true = false at decision
  cases decision

private theorem compareResult_quietNoSignal {real : Type} [SailReal real] (s : State) :
    ((Compare.result .single (.FPType_QNaN, 0#1, (0 : real)) (.FPType_Zero, 0#1, (0 : real))
      false 0#64).lower (fun _ => .done)).run s = .ok () s := by
  rfl

private theorem compareResult_zerosNoSignal {real : Type} [SailReal real] (s : State) :
    ((Compare.result .single (.FPType_Zero, 0#1, (0 : real)) (.FPType_Zero, 0#1, (0 : real))
      true 0#64).lower (fun _ => .done)).run s = .ok () s := by
  have noAH : (_get_FPCRType_AH 0#64 == 1#1) = false := by decide +kernel
  simp (config := {decide := true}) only [Compare.result, Compare.nan, Compare.signaling,
    Bind.bind, Effects.bind, Pure.pure, Effects.lower, processDenorms, Effects.alternateFP,
    Prog.run_peek, Prog.run_done, noAH, Bool.and_false, ↓reduceIte]

private theorem compareResult_invalidOp {real : Type} [SailReal real]
    (kind : FPType) (signal : Bool) (s : State)
    (nan : Compare.nan kind = true) (settings : (Compare.signaling kind || signal) = true) :
    ((Compare.result .single (kind, 0#1, (0 : real)) (.FPType_Zero, 0#1, (0 : real))
      signal 0#64).lower (fun _ => .done)).run s =
        .ok () {bumpState 890 s with regs := setCumulative .FPExc_InvalidOp s.regs} := by
  have zeroNaN : Compare.nan .FPType_Zero = false := rfl
  have zeroSignaling : Compare.signaling .FPType_Zero = false := rfl
  simp (config := {decide := true}) only [Compare.result, nan, zeroNaN, zeroSignaling,
    Bool.or_false, settings, ↓reduceIte, Bind.bind, Effects.bind, Pure.pure, Effects.signal, Effects.lower,
    processException, exceptionGate, setFlag,
    Prog.run_bump, Prog.run_setRegs, Prog.run_done]
  rfl

/-- FCMP and taken FCCMP signal for a signaling NaN. FCMPE also signals
for a quiet NaN. The example has no enabled FP trap in any of the cases. -/
theorem compareResult_changesOccurrence {real : Type} [SailReal real] (s : State) (signal : Bool) :
    let a := if signal then FPType.FPType_Zero else FPType.FPType_QNaN
    let b := if signal then FPType.FPType_QNaN else FPType.FPType_SNaN
    ∃ left right,
      ((Compare.result .single (a, 0#1, (0 : real)) (.FPType_Zero, 0#1, (0 : real))
        signal 0#64).lower (fun _ => .done)).run s = .ok () left ∧
      ((Compare.result .single (b, 0#1, (0 : real)) (.FPType_Zero, 0#1, (0 : real))
        signal 0#64).lower (fun _ => .done)).run s = .ok () right ∧
      right.choiceOcc.getD 890 0 = left.choiceOcc.getD 890 0 + 1 := by
  refine ⟨s, {bumpState 890 s with regs := setCumulative .FPExc_InvalidOp s.regs}, ?_, ?_,
    signalingNaN_changes_occurrence s⟩
  · cases signal
    · exact compareResult_quietNoSignal s
    · exact compareResult_zerosNoSignal s
  · cases signal
    · exact compareResult_invalidOp .FPType_SNaN false s rfl rfl
    · exact compareResult_invalidOp .FPType_QNaN true s rfl rfl


end IsaWitness.Std.Leak
end
