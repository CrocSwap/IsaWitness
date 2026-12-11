/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleFormPremises
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleFormPremises
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.FormClass
public import IsaWitness.Std.Forms.Conditional.Core

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

private theorem conditional_footprint (op : Forms.Conditional.Operation) (x : Forms.Conditional.Operands) :
    ∀ l ∈ Forms.Conditional.footprint op x, isUserContentFootprintLoc l = true := by
  cases op
  · exact gprResult_footprint_userContent x.Rd
  all_goals
    intro l hl
    simp only [Forms.Conditional.footprint, List.mem_singleton] at hl
    subst l
    exact isUserContentFootprintLoc_nzcv

private theorem replaceRegs_rest (s1 s2 : State) (r1 r2 : Regs)
    (h : { s1 with regs := s2.regs, mem := s2.mem, events := s2.events } = s2) :
    { { s1 with regs := r1 } with regs := r2, mem := s2.mem, events := s2.events } =
      { s2 with regs := r2 } := by
  cases s1; cases s2; cases h; rfl

private theorem bumpsState_rest (ks : List Nat) (s1 s2 : State)
    (h : { s1 with regs := s2.regs, mem := s2.mem, events := s2.events } = s2) :
    { (BtiStep.bumpsState ks s1) with
      regs := (BtiStep.bumpsState ks s2).regs
      mem := (BtiStep.bumpsState ks s2).mem
      events := (BtiStep.bumpsState ks s2).events } =
      BtiStep.bumpsState ks s2 := by
  induction ks generalizing s1 s2 with
  | nil => exact h
  | cons site sites ih =>
    apply ih (bumpState site s1) (bumpState site s2)
    cases s1; cases s2; cases h; rfl

private theorem samplingIdle_of_public {r1 r2 : Regs} (h : UserContentRegsEq r1 r2)
    (idle : Register.SPESampleInFlight.get r1 = false) :
    Register.SPESampleInFlight.get r2 = false := by
  change r1.bank_Bool .SPESampleInFlight = false at idle
  change r2.bank_Bool .SPESampleInFlight = false
  rw [← userContentRegsEq_bank_Bool h, idle]

private theorem conditionalBranch_run_idle
    (op : Forms.Conditional.Operation) (taken : Bool) (x : Forms.Conditional.Operands)
    (s : State) (idle : Register.SPESampleInFlight.get s.regs = false) :
    (Forms.Conditional.branchProg op taken x).run s =
      .ok () { s with regs := Forms.Conditional.update op taken x s.regs } := by
  have same := frames_userContent_step (Forms.Conditional.update_frames op taken x)
    (conditional_footprint op x) s.regs
  have quiet : Register.SPESampleInFlight.get (Forms.Conditional.update op taken x s.regs) = false :=
    samplingIdle_of_public same idle
  simp only [Forms.Conditional.branchProg, Prog.run_setRegs, Forms.Conditional.sampleProg,
    Prog.run_test, quiet, Bool.false_eq_true, ↓reduceIte, Prog.run_done]

theorem conditional_exec_publicState_idle (op : Forms.Conditional.Operation)
    (x : Forms.Conditional.Operands) (s1 s2 t1 t2 : State)
    (idle : Register.SPESampleInFlight.get s1.regs = false)
    (hregs : UserContentRegsEq s1.regs s2.regs)
    (hrest : { s1 with regs := s2.regs, mem := s2.mem, events := s2.events } = s2)
    (h1 : (Forms.Conditional.execProg op x).run s1 = .ok () t1)
    (h2 : (Forms.Conditional.execProg op x).run s2 = .ok () t2) :
    UserContentRegsEq t1.regs t2.regs ∧
      { t1 with regs := t2.regs, mem := t2.mem, events := t2.events } = t2 := by
  let sites := Forms.Conditional.drawSites op
  let u1 := BtiStep.bumpsState sites s1
  let u2 := BtiStep.bumpsState sites s2
  have regs1 : u1.regs = s1.regs := BtiStep.bumpsState_regs sites s1
  have regs2 : u2.regs = s2.regs := BtiStep.bumpsState_regs sites s2
  have paired : UserContentRegsEq u1.regs u2.regs := by rw [regs1, regs2]; exact hregs
  have rest := bumpsState_rest sites s1 s2 hrest
  have idle1 : Register.SPESampleInFlight.get u1.regs = false := by rw [regs1]; exact idle
  have idle2 := samplingIdle_of_public paired idle1
  let decision (s : State) := Forms.Conditional.holds x.condition s.regs.PSTATE
  have branch (s : State) (quiet : Register.SPESampleInFlight.get s.regs = false) :
      (Prog.test decision (Forms.Conditional.branchProg op true x)
        (Forms.Conditional.branchProg op false x)).run s =
        .ok () { s with regs := Forms.Conditional.update op (decision s) x s.regs } := by
    cases hd : decision s
    · simpa only [Prog.run_test, hd, Bool.false_eq_true, ↓reduceIte] using
        conditionalBranch_run_idle op false x s quiet
    · simpa only [Prog.run_test, hd, ↓reduceIte] using
        conditionalBranch_run_idle op true x s quiet
  change (BtiStep.bumps sites (Prog.test decision _ _)).run s1 = _ at h1
  change (BtiStep.bumps sites (Prog.test decision _ _)).run s2 = _ at h2
  rw [BtiStep.run_bumps, branch u1 idle1] at h1
  rw [BtiStep.run_bumps, branch u2 idle2] at h2
  cases h1; cases h2
  exact ⟨frames_userContent_preserves
      (Forms.Conditional.update_frames op (decision u1) x)
      (Forms.Conditional.update_frames op (decision u2) x)
      (conditional_footprint op x) paired,
    replaceRegs_rest u1 u2 _ _ rest⟩

/-- The two BTI decode cases reach the conditional body on successful runs. -/
theorem conditional_cases_publicState_idle {F : Type} (op : Forms.Conditional.Operation)
    (operands : F → Forms.Conditional.Operands) (see : Int) (ks : List Nat) :
    ∀ c ∈ BtiStep.cases (Forms.Conditional.execSpec op operands) see ks,
      ∀ (real : Type) [SailReal real] (x : F) (s1 s2 t1 t2 : State),
        Register.SPESampleInFlight.get s1.regs = false →
        UserContentRegsEq s1.regs s2.regs →
        { s1 with regs := s2.regs, mem := s2.mem, events := s2.events } = s2 →
        (c.prog real x).run s1 = .ok () t1 →
        (c.prog real x).run s2 = .ok () t2 →
        UserContentRegsEq t1.regs t2.regs ∧
          { t1 with regs := t2.regs, mem := t2.mem, events := t2.events } = t2 := by
  intro c hc real _ x s1 s2 t1 t2 idle eq rest run1 run2
  let r1 := Register.SEE.set see s1.regs
  let r2 := Register.SEE.set see s2.regs
  let a1 := { s1 with regs := r1 }
  let a2 := { s2 with regs := r2 }
  let u1 := BtiStep.bumpsState ks a1
  let u2 := BtiStep.bumpsState ks a2
  have regs1 : u1.regs = r1 := BtiStep.bumpsState_regs ks a1
  have regs2 : u2.regs = r2 := BtiStep.bumpsState_regs ks a2
  have related : UserContentRegsEq u1.regs u2.regs := by
    rw [regs1, regs2]
    exact userContentRegsEq_SEE_set see eq
  have quiet : Register.SPESampleInFlight.get u1.regs = false := by
    rw [regs1]
    exact idle
  have rest' := bumpsState_rest ks a1 a2 (replaceRegs_rest s1 s2 r1 r2 rest)
  have combine := conditional_exec_publicState_idle op (operands x) u1 u2 t1 t2
    quiet related rest'
  rcases List.mem_cons.mp hc with rfl | hc
  · exact combine
      (by simpa only [BtiStep.caseOff, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, Forms.Conditional.execSpec] using run1)
      (by simpa only [BtiStep.caseOff, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, Forms.Conditional.execSpec] using run2)
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [BtiStep.caseOn, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, Forms.Conditional.execSpec] at run1 run2
    change (Prog.test btiFault _ _).run u1 = _ at run1
    change (Prog.test btiFault _ _).run u2 = _ at run2
    have eqFault := btiFault_eq_of_userContentRegsEq u1 u2 related
    cases hf : btiFault u1
    · have hf' : btiFault u2 = false := eqFault.symm.trans hf
      exact combine
        (by simpa only [Prog.run_test, hf, Bool.false_eq_true, ↓reduceIte] using run1)
        (by simpa only [Prog.run_test, hf', Bool.false_eq_true, ↓reduceIte] using run2)
    · simp only [Prog.run_test, hf, ↓reduceIte, Prog.run_call] at run1
      cases hcall : (Call.exc (.branchTargetException (pcBits u1))).run u1 with
      | error err stopped =>
        rw [hcall] at run1
        cases run1
      | ok answer stopped =>
        have entry : isEntryGuardCall (Call.exc (.branchTargetException (pcBits u1))).kind = true := by
          change isEntryGuardCall .branchTargetException = true
          rfl
        exact False.elim (entryGuardCall_noOk _ entry u1 answer stopped hcall)
  cases hc

/-- Pure release actions preserve the existing observations when instruction fetch supplies
idle SPE sampling at decode entry. User flags may differ across the two runs. -/
theorem pureFormStepSoundOn_idle {form : Form} (W : FormWitness form)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly)
    (hpub : ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] (x : W.spec.Fields)
      (s1 s2 t1 t2 : State),
      Register.SPESampleInFlight.get s1.regs = false →
      UserContentRegsEq s1.regs s2.regs →
      { s1 with regs := s2.regs, mem := s2.mem, events := s2.events } = s2 →
      (c.prog real x).run s1 = .ok () t1 →
      (c.prog real x).run s2 = .ok () t2 →
      UserContentRegsEq t1.regs t2.regs ∧
        { t1 with regs := t2.regs, mem := t2.mem, events := t2.events } = t2) :
    FormStepSoundOn (classifyForm W) W
      (fun _ s1 _ => Register.SPESampleInFlight.get s1.regs = false) := by
  refine ⟨rfl, ?_⟩
  intro c hc real _ x D s1 s2 t1 t2 hsafe1 hsafe2 idle low run1 run2 _ _ _ _
  obtain ⟨_, events, _, mem⟩ :=
    pureOrEntryGuard_cycleLeak_and_mem W hpure c hc real x D s1 s2 t1 t2 hsafe1 hsafe2 low run1 run2
  obtain ⟨regs, rest⟩ := hpub c hc real x s1 s2 t1 t2 idle low.regs low.rest run1 run2
  exact ⟨events, ⟨regs, mem, rest⟩⟩

end IsaWitness.Std.Leak
end
