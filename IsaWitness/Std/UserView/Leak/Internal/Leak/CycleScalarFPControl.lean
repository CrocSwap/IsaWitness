/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPOccurrence
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureVectorControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureVectorControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
import all IsaWitness.Std.UserView.Leak.Internal.Leak.FormClass
import all IsaWitness.Std.Base.Schema
import all IsaWitness.Std.Base.Inventory
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Kit.SimdVectorStore
import all IsaWitness.Std.Kit.VectorEnableModel
import all IsaWitness.Std.Forms.ScalarFP.Effects
import all IsaWitness.Std.Forms.ScalarFP.Execution
import all IsaWitness.Std.Forms.ScalarFP.Exception

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.Forms.ScalarFP
open IsaWitness.Std.VectorEnable IsaWitness.Std.SimdLength
set_option autoImplicit false

/-- The actual decoded operands supplied to an FP effect program agree. -/
def PublicFPOperands {α : Type} (read : Regs → α) (left right : State) : Prop :=
  read left.regs = read right.regs

theorem PublicFPOperands.intro {α : Type} {read : Regs → α} {left right : State}
    (same : read left.regs = read right.regs) : PublicFPOperands read left right := same

theorem PublicFPOperands.eq {α : Type} {read : Regs → α} {left right : State}
    (same : PublicFPOperands read left right) : read left.regs = read right.regs := same

/-- The pure-case public-state guarantee between two continuations. Their
user-content writes can carry different values. -/
def PureProgramPair (left right : Prog) : Prop :=
  ∀ (s1 s2 t1 t2 : State),
    UserContentRegsEq s1.regs s2.regs →
    {s1 with regs := s2.regs, mem := s2.mem, events := s2.events} = s2 →
    left.run s1 = .ok () t1 →
    right.run s2 = .ok () t2 →
    UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2

theorem PureProgramPair.paired {left right : Prog} (pair : PureProgramPair left right) :
  ∀ (s1 s2 t1 t2 : State),
    UserContentRegsEq s1.regs s2.regs →
    {s1 with regs := s2.regs, mem := s2.mem, events := s2.events} = s2 →
    left.run s1 = .ok () t1 →
    right.run s2 = .ok () t2 →
    UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := pair

theorem PureProgramPair.setRegs {fp : Footprint} {f1 f2 : State → Regs → Regs}
    {frames1 : ∀ s, fp.Frames (f1 s)} {frames2 : ∀ s, fp.Frames (f2 s)}
    {left right : Prog} (user : ∀ l ∈ fp, isUserContentFootprintLoc l = true)
    (tail : PureProgramPair left right) :
    PureProgramPair (.setRegs f1 fp frames1 left) (.setRegs f2 fp frames2 right) := by
  intro s1 s2 t1 t2 eq rest h1 h2
  let u1 := {s1 with regs := f1 s1 s1.regs}
  let u2 := {s2 with regs := f2 s2 s2.regs}
  have rest' : {u1 with regs := u2.regs, mem := u2.mem, events := u2.events} = u2 := by
    cases s1; cases s2; cases rest; rfl
  simp only [Prog.run_setRegs] at h1 h2
  exact tail.paired u1 u2 t1 t2 (frames_userContent_preserves (frames1 s1) (frames2 s2) user eq)
    rest' h1 h2

theorem PureProgramPair.test {predicate : State → Bool} {lTrue lFalse rTrue rFalse : Prog}
    (publicTest : ∀ s1 s2, UserContentRegsEq s1.regs s2.regs → predicate s1 = predicate s2)
    (yes : PureProgramPair lTrue rTrue) (no : PureProgramPair lFalse rFalse) :
    PureProgramPair (.test predicate lTrue lFalse) (.test predicate rTrue rFalse) := by
  intro s1 s2 t1 t2 regs rest h1 h2
  simp only [Prog.run_test] at h1 h2
  rw [← publicTest s1 s2 regs] at h2
  cases branch : predicate s1
  · simp only [branch, Bool.false_eq_true, ↓reduceIte] at h1 h2
    exact no.paired s1 s2 t1 t2 regs rest h1 h2
  · simp only [branch, ↓reduceIte] at h1 h2
    exact yes.paired s1 s2 t1 t2 regs rest h1 h2

theorem PureProgramPair.bump {site : Nat} {left right : Prog} (tail : PureProgramPair left right) :
    PureProgramPair (.bump site left) (.bump site right) := by
  intro s1 s2 t1 t2 regs rest h1 h2
  obtain ⟨label, u1, u2, draw1, draw2, hregs, hrest⟩ :=
    occLabel_preserves_public site s1 s2 regs rest
  simp only [Prog.run, bind, EStateM.bind, draw1] at h1
  simp only [Prog.run, bind, EStateM.bind, draw2] at h2
  exact tail.paired u1 u2 t1 t2 hregs hrest h1 h2

theorem PureProgramPair.bumps (sites : List Nat) {left right : Prog} (tail : PureProgramPair left right) :
    PureProgramPair (BtiStep.bumps sites left) (BtiStep.bumps sites right) := by
  induction sites with
  | nil => exact tail
  | cons site sites ih => exact PureProgramPair.bump ih

private def undefResult {α : Type} (result : EStateM.Result (Sail.Error exception) State α) : Option α :=
  match result with
  | .ok value _ => some value
  | .error _ _ => none

set_option maxHeartbeats 2500000 in
private theorem undefResult_sameChoice {α : Type} (u : Undef α) (l : ChoiceLabel)
    (s1 s2 : State) (same : s1.choiceState = s2.choiceState) :
    undefResult (u.run l s1) = undefResult (u.run l s2) := by
  cases s1; cases s2; cases same
  cases u with
  | range lo hi =>
    by_cases h : lo ≤ hi <;>
      simp only [Undef.run, undefined_range_at, PreSail.undefined_range_at, h, ↓reduceIte] <;> rfl
  | model g => cases g <;> rfl
  | bits | bool | int | nat | real => rfl

theorem PureProgramPair.choose {α : Type} {site : Nat} {u : Undef α} (pure : u.Pure)
    {left right : α → Prog} (tail : ∀ a, PureProgramPair (left a) (right a)) :
    PureProgramPair (.choose site u left) (.choose site u right) := by
  intro s1 s2 t1 t2 regs rest h1 h2
  obtain ⟨label, u1, u2, draw1, draw2, hregs, hrest⟩ :=
    occLabel_preserves_public site s1 s2 regs rest
  have hcs : u1.choiceState = u2.choiceState := by
    cases u1; cases u2; cases hrest; rfl
  obtain ⟨v1, hv1⟩ := pure label u1
  obtain ⟨v2, hv2⟩ := pure label u2
  have same := undefResult_sameChoice u label u1 u2 hcs
  rw [hv1, hv2] at same
  have equal : v1 = v2 := Option.some.inj same
  subst v2
  simp only [Prog.run, bind, EStateM.bind, draw1, hv1] at h1
  simp only [Prog.run, bind, EStateM.bind, draw2, hv2] at h2
  exact (tail v1).paired u1 u2 t1 t2 hregs hrest h1 h2

private theorem public_of_accessRead {α : Type} {f : Regs → α} (reads : ReadsRegs accessReads f)
    {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) : f r1 = f r2 :=
  reads r1 r2 (accessRegs_agree h)

private theorem sameFullA64Plan {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    fullA64Plan r1 = fullA64Plan r2 := by
  have feature (f : Feature) := public_of_accessRead (f := fun r => featureAt r f)
    (by simd_reads fun _ a => a) h
  have host := public_of_accessRead (f := hostAt) (by simd_reads fun _ a => a) h
  have second := public_of_accessRead (f := el2At) (by simd_reads fun _ a => a) h
  have third := public_of_accessRead (f := hasEL3) (by simd_reads fun _ a => a) h
  have el1 := public_of_accessRead (f := fullA64El1) (by simd_reads fun _ a => a) h
  have el2 := public_of_accessRead (f := fullA64El2) (by simd_reads fun _ a => a) h
  have el3 := public_of_accessRead (f := fullA64El3) (by simd_reads fun _ a => a) h
  have h2 := public_of_accessRead (f := hasEL2) (by simd_reads fun _ a => a) h
  have ns := public_of_accessRead (f := nonSecure) (by simd_reads fun _ a => a) h
  have secure := public_of_accessRead (f := secureEL2) (by simd_reads fun _ a => a) h
  unfold fullA64Plan hostSites el2Sites
  rw [feature .FEAT_SME_FA64, feature .FEAT_VHE, host, second, third, el1, el2, el3, h2, ns, secure]

theorem PureProgramPair.askFullA64 {left right : Bool → Prog}
    (tail : ∀ selected, PureProgramPair (left selected) (right selected)) :
    PureProgramPair (SimdAccess.askFullA64 left) (SimdAccess.askFullA64 right) := by
  intro s1 s2 t1 t2 eq rest h1 h2
  have plan := sameFullA64Plan eq
  rw [askFullA64_run] at h1 h2
  rw [← plan] at h2
  exact (PureProgramPair.bumps _ (tail _)).paired s1 s2 t1 t2 eq rest
    (by rwa [BtiStep.run_bumps]) (by rwa [BtiStep.run_bumps])


private theorem publicStreaming {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    streaming r1 = streaming r2 :=
  public_of_accessRead (by simd_reads fun _ a => a) h

private theorem publicFeature (f : Feature) {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    featureAt r1 f = featureAt r2 f :=
  featureAt_congr (agree_features (accessRegs_agree h) (by decide)) _

private theorem publicEl2Sites {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    el2Sites r1 = el2Sites r2 := by
  have h2 := public_of_accessRead (f := hasEL2) (by simd_reads fun _ a => a) h
  have h3 := public_of_accessRead (f := hasEL3) (by simd_reads fun _ a => a) h
  have ns := public_of_accessRead (f := nonSecure) (by simd_reads fun _ a => a) h
  have secure := public_of_accessRead (f := secureEL2) (by simd_reads fun _ a => a) h
  unfold el2Sites
  rw [h2, h3, ns, secure]

private theorem publicHostSites {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    hostSites r1 = hostSites r2 := by
  have h3 := public_of_accessRead (f := hasEL3) (by simd_reads fun _ a => a) h
  unfold hostSites
  rw [publicFeature .FEAT_VHE h, h3, publicEl2Sites h]

private theorem publicLengthSites (stream : Bool) {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    lengthSites stream r1 = lengthSites stream r2 := by
  have host := public_of_accessRead (f := hostAt) (by simd_reads fun _ a => a) h
  unfold lengthSites
  rw [host, publicHostSites h, publicEl2Sites h]

private theorem publicEnabledPlan (stream : Bool) {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    enabledPlan stream r1 = enabledPlan stream r2 := by
  have el0Mode := VectorEnable.el0A32_reads (ls := accessReads ++ stateReads)
    (fun _ a => List.mem_append_left _ a) (fun _ a => List.mem_append_right _ a)
    _ _ (vectorModeAgree h)
  have h3 := public_of_accessRead (f := hasEL3) (by simd_reads fun _ a => a) h
  have host := public_of_accessRead (f := hostAt) (by simd_reads fun _ a => a) h
  have el2 := public_of_accessRead (f := el2At) (by simd_reads fun _ a => a) h
  have uses := public_of_accessRead (f := el2TrapUsesFpen) (by simd_reads fun _ a => a) h
  have agreement := accessRegs_agree h
  have blocked1 : el1Blocked stream r1 = el1Blocked stream r2 := by
    unfold el1Blocked
    rw [show Register.CPACR_EL1.get r1 = Register.CPACR_EL1.get r2 from
      agree_b64 agreement .CPACR_EL1 (by decide)]
  have blocked2 : el2Blocked stream r1 = el2Blocked stream r2 := by
    unfold el2Blocked
    rw [uses,
      show Register.CPTR_EL2.get r1 = Register.CPTR_EL2.get r2 from agree_b64 agreement .CPTR_EL2 (by decide),
      show Register.HCR_EL2.get r1 = Register.HCR_EL2.get r2 from agree_b64 agreement .HCR_EL2 (by decide)]
  have blocked3 : el3Blocked stream r1 = el3Blocked stream r2 := by
    unfold el3Blocked
    rw [show Register.CPTR_EL3.get r1 = Register.CPTR_EL3.get r2 from
      agree_b64 agreement .CPTR_EL3 (by decide)]
  unfold enabledPlan el0Sites
  rw [el0Mode, h3, host, el2, blocked1, blocked2, blocked3, publicFeature .FEAT_AA32EL0 h,
    publicHostSites h, publicEl2Sites h]

private theorem publicActivePlan {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    activePlan r1 = activePlan r2 := by
  unfold activePlan
  rw [publicStreaming h, publicFeature .FEAT_SVE h,
    publicEnabledPlan false h, publicEnabledPlan true h]

theorem PureProgramPair.done : PureProgramPair .done .done := by
  intro s1 s2 t1 t2 regs rest h1 h2
  rw [Prog.run_done] at h1 h2
  cases h1; cases h2
  exact ⟨regs, rest⟩

private theorem storeWith_runPair {width : Nat} (dst : Fin 32)
    (v1 v2 : Regs → BitVec width) (vlen : Regs → Int) :
    PureProgramPair (SimdReg.storeWith dst (fun s => v1 s.regs) vlen)
      (SimdReg.storeWith dst (fun s => v2 s.regs) vlen) := by
  unfold SimdReg.storeWith
  refine PureProgramPair.choose (undef_pure .bool True.intro) fun _ =>
    PureProgramPair.setRegs ?_ PureProgramPair.done
  intro l found
  rcases List.mem_singleton.mp found with rfl
  exact isUserContentFootprintLoc_z dst

private theorem writeV_plan_run {width : Nat} (dst : Fin 32) (value : Regs → BitVec width)
    (s : State) :
    (SimdReg.writeV dst value).run s =
      (SimdReg.storeWith dst (fun t => value t.regs)
        (fun r => if (activePlan s.regs).1 then lengthAt r else 128)).run
      (BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs ++ (activePlan s.regs).2) s) := by
  cases streamed : streaming s.regs <;>
    simp only [SimdReg.writeV, SimdAccess.testRegs, Prog.run_test, streamed, Bool.false_eq_true,
      ↓reduceIte, lengthSetup_run, askEnabled_run, BtiStep.bumpsState_regs]
  all_goals simp only [BtiStep.bumpsState, List.foldl_append]

theorem writeV_publicPair {width : Nat} (dst : Fin 32) (left right : Regs → BitVec width) :
    PureProgramPair (SimdReg.writeV dst left) (SimdReg.writeV dst right) := by
  intro s1 s2 t1 t2 regs rest h1 h2
  rw [writeV_plan_run] at h1 h2
  rw [← publicStreaming regs, ← publicLengthSites (streaming s1.regs) regs,
    ← publicActivePlan regs] at h2
  let sites := lengthSites (streaming s1.regs) s1.regs ++ (activePlan s1.regs).2
  let len : Regs → Int := fun r => if (activePlan s1.regs).1 then lengthAt r else 128
  exact (PureProgramPair.bumps sites (storeWith_runPair dst left right len)).paired
    s1 s2 t1 t2 regs rest (by rwa [BtiStep.run_bumps]) (by rwa [BtiStep.run_bumps])

private def NoSuccess (p : Prog) : Prop := ∀ s t : State, p.run s ≠ .ok () t

private theorem noSuccess_choose {α : Type} {site : Nat} {u : Undef α} {tail : α → Prog}
    (h : ∀ a, NoSuccess (tail a)) : NoSuccess (.choose site u tail) := by
  intro s t success
  rw [Prog.run_choose] at success
  cases draw : u.run (nextLabel site s) (bumpState site s) with
  | error err failed => rw [draw] at success; cases success
  | ok value next => rw [draw] at success; exact h value next t success

private theorem noSuccess_controls : SimdControlFacts.ControlClosed NoSuccess := {
  test := by
    intro test yes no hyes hno s t h
    rw [Prog.run_test] at h
    split at h
    · exact hyes s t h
    · exact hno s t h
  bump := fun tail s t h => tail (bumpState _ s) t h }

private theorem takeFP_noSuccess (except : FPExc) : NoSuccess (takeFP except) := by
  have take_noSuccess (el : BitVec 2) (record : ExceptionRecord) : NoSuccess (IsaWitness.Std.Forms.ScalarFP.take el record) := by
    intro s t success
    simp only [IsaWitness.Std.Forms.ScalarFP.take, Prog.run_call] at success
    cases result : (Call.exc (.takeException el record s.regs._PC 0)).run s with
    | error e failed => rw [result] at success; cases success
    | ok a u =>
      have guard : isEntryGuardCall (Call.exc (.takeException el record s.regs._PC 0)).kind = true := by
        change isEntryGuardCall .takeException = true
        rfl
      exact entryGuardCall_noOk _ guard s a u result
  have enter_noSuccess (record : ExceptionRecord) : NoSuccess (enter record) := by
    unfold enter
    apply SimdControlFacts.askEL2 noSuccess_controls
    intro enabled
    cases enabled
    · exact take_noSuccess _ _
    · exact noSuccess_controls.test (take_noSuccess _ _) (take_noSuccess _ _)
  unfold takeFP trapProgram
  exact noSuccess_choose (fun _ => noSuccess_controls.bump <|
    noSuccess_choose (fun _ => noSuccess_choose (fun _ => noSuccess_choose (fun _ =>
      noSuccess_choose (fun _ => enter_noSuccess _)))))

private theorem pairFPException (except : FPExc) (fpcr : BitVec 64) {left right : Prog}
    (tail : PureProgramPair left right) :
    PureProgramPair (processException except fpcr left) (processException except fpcr right) := by
  have flag : PureProgramPair (setFlag except left) (setFlag except right) :=
    PureProgramPair.setRegs
      (by intro l mem; rcases List.mem_singleton.mp mem with rfl; exact isUserContentFootprintLoc_fpsr) tail
  have trap : PureProgramPair (takeFP except) (takeFP except) :=
    fun s1 _ t1 _ _ _ success _ => False.elim (takeFP_noSuccess except s1 t1 success)
  unfold processException exceptionGate
  apply PureProgramPair.bump
  split
  · exact PureProgramPair.test (fun _ _ h => public_of_accessRead
      (f := streaming) (by simd_reads fun _ a => a) h)
      (PureProgramPair.askFullA64 (by intro full; cases full; exact flag; exact trap)) trap
  · exact flag

set_option maxHeartbeats 800000 in
/-- Fix the effect computation and pair its continuations for each returned
payload. Each pair follows the actual occurrence labels and FP exception gate. -/
theorem Effects.lower_publicPair {α : Type} (effect : Effects α) {left right : α → Prog}
    (tail : ∀ value, PureProgramPair (left value) (right value)) :
    PureProgramPair (effect.lower left) (effect.lower right) := by
  induction effect with
  | pure a => exact tail a
  | alternate k ih =>
    intro s1 s2 t1 t2 eq rest h1 h2
    simp only [Effects.lower, Prog.run_peek] at h1 h2
    have feature : featureAt s1.regs .FEAT_AFP = featureAt s2.regs .FEAT_AFP :=
      featureAt_congr (agree_features (accessRegs_agree eq) (by decide)) _
    rw [← feature] at h2
    exact (ih _).paired s1 s2 t1 t2 eq rest h1 h2
  | query control k ih =>
    cases control with
    | aarch32 => exact ih false
    | streaming =>
      intro s1 s2 t1 t2 eq rest h1 h2
      simp only [Effects.lower, ControlQuery.lower, Prog.run_peek] at h1 h2
      have stream := public_of_accessRead (f := streaming) (by simd_reads fun _ a => a) eq
      rw [← stream] at h2
      exact (ih _).paired s1 s2 t1 t2 eq rest h1 h2
    | fullA64 =>
      exact @PureProgramPair.askFullA64 (fun b => (k b).lower left) (fun b => (k b).lower right) ih
  | ufc k ih =>
    exact PureProgramPair.setRegs
      (by intro l mem; rcases List.mem_singleton.mp mem with rfl; exact isUserContentFootprintLoc_fpsr) ih
  | tinyRound fpexc k ih =>
    cases fpexc
    · exact ih
    · exact PureProgramPair.setRegs
        (by intro l mem; rcases List.mem_singleton.mp mem with rfl; exact isUserContentFootprintLoc_fpsr) ih
  | bump site k ih => exact PureProgramPair.bump ih
  | choose site generator pure recorded k ih => exact PureProgramPair.choose pure ih
  | fpException except fpcr k ih => exact pairFPException except fpcr ih
  | raise err =>
    intro s1 s2 t1 t2 _ _ h1 _
    change (Prog.raise (fun _ => err)).run s1 = .ok () t1 at h1
    rw [Prog.run_raise] at h1
    cases h1


private theorem pairAskHost {left right : Bool → Prog}
    (tail : ∀ host, PureProgramPair (left host) (right host)) :
    PureProgramPair (askHost left) (askHost right) := by
  intro s1 s2 t1 t2 regs rest h1 h2
  have host := public_of_accessRead (f := hostAt) (by simd_reads fun _ a => a) regs
  rw [askHost_run] at h1 h2
  rw [← host, ← publicHostSites regs] at h2
  exact (PureProgramPair.bumps _ (tail _)).paired s1 s2 t1 t2 regs rest
    (by rwa [BtiStep.run_bumps]) (by rwa [BtiStep.run_bumps])

private theorem pairAskEL2 {left right : Bool → Prog}
    (tail : ∀ el2, PureProgramPair (left el2) (right el2)) :
    PureProgramPair (askEL2 left) (askEL2 right) := by
  intro s1 s2 t1 t2 regs rest h1 h2
  have el2 := public_of_accessRead (f := el2At) (by simd_reads fun _ a => a) regs
  rw [askEL2_run] at h1 h2
  rw [← el2, ← publicEl2Sites regs] at h2
  exact (PureProgramPair.bumps _ (tail _)).paired s1 s2 t1 t2 regs rest
    (by rwa [BtiStep.run_bumps]) (by rwa [BtiStep.run_bumps])

private theorem pairNoSuccess {left right : Prog} (no : NoSuccess left) :
    PureProgramPair left right :=
  fun s1 _ t1 _ _ _ h _ => False.elim (no s1 t1 h)

private theorem fpTrap_noSuccess (el : BitVec 2) : NoSuccess (fpTrap el) := by
  intro s t h
  obtain ⟨err, last, failed⟩ := (ae_fpTrap el).err s
  rw [fpTrap_result, failed] at h
  cases h

theorem PureProgramPair.checkFpen {left right : Prog} (tail : PureProgramPair left right) :
    PureProgramPair (SimdAccess.checkFpen left) (SimdAccess.checkFpen right) := by
  let trap (el : BitVec 2) := pairNoSuccess (right := fpTrap el) (fpTrap_noSuccess el)
  have undef : PureProgramPair (.raise (fun _ => .Error_Undefined ()))
      (.raise (fun _ => .Error_Undefined ())) := by
    apply pairNoSuccess
    intro s t h
    rw [Prog.run_raise] at h
    cases h
  have third : PureProgramPair (checkEL3 left) (checkEL3 right) :=
    PureProgramPair.test
      (fun _ _ h => public_of_accessRead (f := fun r => hasEL3 r && el3TrapEnabled r)
        (by simd_reads fun _ a => a) h)
      (PureProgramPair.test (fun _ _ h => public_of_accessRead (f := el3TrapUndefined)
        (by simd_reads fun _ a => a) h) undef (trap EL3)) tail
  have second : PureProgramPair (checkCptr left) (checkCptr right) := by
    unfold checkCptr
    apply pairAskEL2
    intro enabled
    cases enabled
    · exact third
    · exact PureProgramPair.test (fun _ _ h => public_of_accessRead (f := el2TrapUsesFpen)
          (by simd_reads fun _ a => a) h)
        (PureProgramPair.bump (PureProgramPair.test
          (fun _ _ h => public_of_accessRead (f := el2TrapFpenDisabled) (by simd_reads fun _ a => a) h)
          (trap EL2) third))
        (PureProgramPair.test (fun _ _ h => public_of_accessRead (f := el2TrapTfp)
          (by simd_reads fun _ a => a) h) (trap EL2) third)
  unfold SimdAccess.checkFpen
  apply pairAskHost
  intro host
  cases host
  · exact PureProgramPair.bump (PureProgramPair.test
      (fun _ _ h => public_of_accessRead (f := el1FpenDisabled) (by simd_reads fun _ a => a) h)
      (trap EL1) second)
  · exact second

private theorem checkFpen_congr_at {left right : Prog} (s : State)
    (same : ∀ t, t.regs = s.regs → left.run t = right.run t) :
    (checkFpen left).run s = (checkFpen right).run s := by
  have third (t : State) (regs : t.regs = s.regs) :
      (checkEL3 left).run t = (checkEL3 right).run t := by
    simp only [checkEL3, SimdAccess.testRegs, Prog.run_test, same t regs]
  have second (t : State) (regs : t.regs = s.regs) :
      (checkCptr left).run t = (checkCptr right).run t := by
    let u := BtiStep.bumpsState (el2Sites t.regs) t
    have uRegs : u.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans regs
    have bumpedRegs : (bumpState 2416 u).regs = s.regs := uRegs
    simp only [checkCptr, askEL2_run, afterEL2Query]
    change (afterEL2Query left (el2At t.regs)).run u =
      (afterEL2Query right (el2At t.regs)).run u
    cases el2At t.regs <;>
      simp only [afterEL2Query, Bool.false_eq_true, ↓reduceIte, SimdAccess.testRegs, Prog.run_test,
        Prog.run_bump, third u uRegs, third (bumpState 2416 u) bumpedRegs]
  let u := BtiStep.bumpsState (hostSites s.regs) s
  have uRegs : u.regs = s.regs := BtiStep.bumpsState_regs _ _
  have bumpedRegs : (bumpState 2417 u).regs = s.regs := uRegs
  simp only [checkFpen, askHost_run]
  change (if hostAt s.regs then checkCptr left else
      .bump 2417 (testRegs el1FpenDisabled (fpTrap EL1) (checkCptr left))).run u =
    (if hostAt s.regs then checkCptr right else
      .bump 2417 (testRegs el1FpenDisabled (fpTrap EL1) (checkCptr right))).run u
  cases hostAt s.regs <;>
    simp only [Bool.false_eq_true, ↓reduceIte, SimdAccess.testRegs, Prog.run_test, Prog.run_bump,
      second u uRegs, second (bumpState 2417 u) bumpedRegs]

private noncomputable def fixedFPWrite (fmt : Format) (dst mergeSource : Fin 32)
    (fpcr : BitVec 64) (effect : Effects (BitVec fmt.bits)) : Prog :=
  askMerging (fun _ => fpcr) fun merge =>
    if merge then .peek (SimdReg.readV mergeSource 128) fun seed =>
      effect.lower (finish fmt dst seed)
    else effect.lower (finish fmt dst 0)

private theorem fixedFPWrite_runPair (fmt : Format) (d m : Fin 32) (fpcr : BitVec 64)
    (op : Effects (BitVec fmt.bits)) :
    PureProgramPair (fixedFPWrite fmt d m fpcr op) (fixedFPWrite fmt d m fpcr op) := by
  intro s1 s2 t1 t2 regs rest h1 h2
  have same : mergePlan fpcr s1.regs = mergePlan fpcr s2.regs := by
    have ctrl (full : Bool) : mergeIfFull fpcr full s1.regs = mergeIfFull fpcr full s2.regs := by
      unfold mergeIfFull
      rw [publicFeature .FEAT_AFP regs]
    unfold mergePlan
    rw [publicStreaming regs, sameFullA64Plan regs, ctrl true, ctrl (fullA64Plan s2.regs).1]
  let plan := mergePlan fpcr s1.regs
  let u1 := BtiStep.bumpsState plan.2 s1
  let u2 := BtiStep.bumpsState plan.2 s2
  simp only [fixedFPWrite, askMerging_run] at h1 h2
  rw [← same] at h2
  change (if plan.1 then .peek (SimdReg.readV m 128) (fun seed => op.lower (finish fmt d seed))
    else op.lower (finish fmt d 0)).run u1 = _ at h1
  change (if plan.1 then .peek (SimdReg.readV m 128) (fun seed => op.lower (finish fmt d seed))
    else op.lower (finish fmt d 0)).run u2 = _ at h2
  have finishPair (seed1 seed2 : BitVec 128) (value : BitVec fmt.bits) :
      PureProgramPair (finish fmt d seed1 value) (finish fmt d seed2 value) :=
    writeV_publicPair d _ _
  cases merged : plan.1
  · simp only [merged, Bool.false_eq_true, ↓reduceIte] at h1 h2
    have controls := Effects.lower_publicPair op (left := finish fmt d 0)
      (right := finish fmt d 0) (finishPair 0 0)
    exact (PureProgramPair.bumps plan.2 controls).paired s1 s2 t1 t2 regs rest
      (by rw [BtiStep.run_bumps]; exact h1) (by rw [BtiStep.run_bumps]; exact h2)
  · simp only [merged, ↓reduceIte, Prog.run_peek] at h1 h2
    let seed1 := SimdReg.readV m 128 u1.regs
    let seed2 := SimdReg.readV m 128 u2.regs
    have controls := Effects.lower_publicPair op (left := finish fmt d seed1)
      (right := finish fmt d seed2) (finishPair seed1 seed2)
    exact (PureProgramPair.bumps plan.2 controls).paired s1 s2 t1 t2 regs rest
      (by rw [BtiStep.run_bumps]; exact h1) (by rw [BtiStep.run_bumps]; exact h2)

private theorem calculation_readback {α : Type} (fmt : Format) (d m : Fin 32)
    (read : Regs → α) (arithmetic : α → BitVec 64 → Effects (BitVec fmt.bits)) (s : State) :
    (calculation fmt d m read arithmetic).run s =
      (checkFpen (fixedFPWrite fmt d m (fpcrAt s.regs)
        (arithmetic (read s.regs) (fpcrAt s.regs)))).run s := by
  unfold calculation
  apply checkFpen_congr_at
  intro t same
  simp only [Prog.run_peek, same, accumulate, fixedFPWrite, askMerging_run]
  split <;> simp only [Prog.run_peek, BtiStep.bumpsState_regs, same, Zeros] <;> rfl

/-- A scalar calculation with equal decoded inputs executes the same effect
program. Vector merge seeds and other user-content state may still differ. -/
theorem calculation_publicPair {α : Type} (fmt : Format) (d m : Fin 32)
    (read : Regs → α) (arithmetic : α → BitVec 64 → Effects (BitVec fmt.bits))
    (s1 s2 t1 t2 : State)
    (operands : PublicFPOperands read s1 s2) (fpcr : PublicFPControl s1 s2)
    (regs : UserContentRegsEq s1.regs s2.regs)
    (rest : {s1 with regs := s2.regs, mem := s2.mem, events := s2.events} = s2)
    (left : (calculation fmt d m read arithmetic).run s1 = .ok () t1)
    (right : (calculation fmt d m read arithmetic).run s2 = .ok () t2) :
    UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := by
  rw [calculation_readback] at left right
  rw [← operands.eq, ← fpcr.fpcrAt_eq] at right
  exact (PureProgramPair.checkFpen (fixedFPWrite_runPair fmt d m _ _)).paired
    s1 s2 t1 t2 regs rest left right

end IsaWitness.Std.Leak
end
