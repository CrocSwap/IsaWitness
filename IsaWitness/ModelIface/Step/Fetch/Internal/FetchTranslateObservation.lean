/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.FetchGranuleFrame
public import IsaWitness.ModelIface.Step.Fetch.Internal.FetchDebugQueries
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkStartInfo
import IsaWitness.ModelIface.Step.Fetch.Internal.FetchReadGuards
import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkQueries
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

open IsaWitness.Std.UserView.Decode IsaWitness.Std.Translate.Proof

def FetchSteady {α : Type} (s : State) (action : SailM α) (ok : α → Prop) : Prop :=
  fetchGuards (stateOf (action s)) = fetchGuards s ∧
    match action s with
    | .ok v _ => ok v
    | .error (.User _) _ => False
    | .error _ _ => True

private theorem fetchSteadyBind {α β : Type} {s : State} {action : SailM α}
    {tail : α → SailM β} {p : α → Prop} {q : β → Prop}
    (before : FetchSteady s action p)
    (later : ∀ v cut, fetchGuards cut = fetchGuards s → p v → FetchSteady cut (tail v) q) :
    FetchSteady s (EStateM.bind action tail) q := by
  obtain ⟨frame, result⟩ := before
  cases actual : action s with
  | ok v cut =>
    simp only [actual, stateOf] at frame result
    obtain ⟨tailFrame, tailResult⟩ := later v cut frame result
    simpa only [FetchSteady, EStateM.bind,
                actual] using And.intro (tailFrame.trans frame) tailResult
  | error e stopped =>
    cases e <;> simpa only [FetchSteady, EStateM.bind, actual, stateOf] using And.intro frame result

theorem fetchSteadyRun {α : Type} {s t : State} {a : SailM α} {p : α → Prop}
    {value : α} (actual : a s = .ok value t) (same : fetchGuards t = fetchGuards s)
    (post : p value) : FetchSteady s a p := by
  simpa only [FetchSteady, actual, stateOf] using And.intro same post

theorem fetchSteadyPure {α : Type} (s : State) (value : α) :
    FetchSteady s (pure value : SailM α) (fun _ => True) :=
  fetchSteadyRun rfl rfl trivial

private theorem fetchSteadyOfReads {α : Type} {s : State} {action : SailM α} {p : α → Prop}
    (reads : CacheQuery.Reads s p action) : FetchSteady s action p := by
  obtain ⟨regs, result⟩ := reads s rfl
  exact ⟨congrArg (fun r => fetchGuards {s with regs := r}) regs, result⟩

theorem fetchSteadyNoUser {α : Type} (s : State) (a : SailM α)
    (frame : Preserves fetchGuards a) (noUser : NoUser a) :
    FetchSteady s a (fun _ => True) := by
  refine ⟨frame s, ?_⟩
  cases h : a s with
  | ok => trivial
  | error e t => cases e <;> first | trivial | exact noUser s _ t h

private theorem fullTranslate_fetchSteady (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (s : State) :
    FetchSteady s (AArch64_FullTranslate va acc aligned) (fun _ => True) :=
  fetchSteadyNoUser s _
    (fun before => fetchGuards_of_walkSnapshot (fullTranslate_snapshot va acc aligned before))
    (fullTranslate_noUser va acc aligned)

/-- A real instruction address translation preserves the guards needed at
the subsequent read or fault. This observation includes raw model errors. -/
private theorem instructionTranslateSteady (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (s : State) (isFetch : acc.acctype = .AccessType_IFETCH)
    (hde : _get_EDSCR_Type_HDE (edscrB s.regs) = 0#1)
    (mde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1) :
    FetchSteady s (AArch64_TranslateAddress va acc aligned size) (fun _ => True) := by
  unfold AArch64_TranslateAddress
  have fetchEq : BEq.beq acc.acctype AccessType.AccessType_IFETCH = true := by rw [isFetch]; rfl
  have notOther : bne acc.acctype AccessType.AccessType_IFETCH = false := by rw [isFetch]; rfl
  have notDC : bne acc.acctype AccessType.AccessType_DC = true := by rw [isFetch]; rfl
  simp only [fetchEq, notOther, notDC, Bool.true_or, Bool.not_true, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, ite_false, ite_true, pure_bind]
  have profilingOff (state : State) :
      (do let _ ← readReg Register.SPESampleInFlight; pure false : SailM Bool) state =
        .ok false state := rfl
  refine fetchSteadyBind (fetchSteadyRun (p := fun b => b = false) (profilingOff s) rfl rfl)
    fun profile next hs exactProfile => ?_
  subst profile
  simp only [Bool.false_eq_true, ite_false]
  refine fetchSteadyBind
    (fetchSteadyOfReads (CacheQuery.fromFrame (regime_regs acc.el) (regime_clean acc.el)))
    fun regime r hr _ => ?_
  refine fetchSteadyBind
    (fetchSteadyOfReads (CacheQuery.fromFrame (startInfo_regs regime acc.ss acc va size)
      (startInfo_clean regime acc.ss acc va size))) fun info atInfo hi _ => ?_
  have logged : FetchSteady atInfo (start_translation info) (fun _ => True) := ⟨rfl, trivial⟩
  refine fetchSteadyBind logged fun _ walk hw _ => ?_
  refine fetchSteadyBind (fullTranslate_fetchSteady va acc aligned walk) fun desc translated ht _ =>
      ?_
  have same := ht.trans (hw.trans (hi.trans (hr.trans hs)))
  refine fetchSteadyBind (p := fun _ => True) ?_ fun doGranule planned hg _ => ?_
  · have rmeRead : HaveRME () translated = .ok (featureAt translated.regs .FEAT_RME) translated :=
      feature_run _ translated
    simp only [rmeRead, bind, EStateM.bind, pure, FetchSteady]
    split <;> exact ⟨rfl, trivial⟩
  · refine fetchSteadyBind (p := fun _ => True) ?_ fun translatedAddr checked hc _ => ?_
    · cases doGranule
      · exact fetchSteadyPure planned desc
      · refine fetchSteadyBind
          (fetchSteadyNoUser planned _ (granuleCheck_snapshot desc acc)
           (granuleCheck_noUser desc acc))
          fun _ cut _ _ => fetchSteadyPure cut _
    · have current := hc.trans (hg.trans same)
      have hdeChecked : _get_EDSCR_Type_HDE (edscrB checked.regs) = 0#1 :=
        (congrArg (fun v => v.2.1) current).trans hde
      have mdeChecked : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get checked.regs) = 0#1 :=
        (congrArg (fun v => v.2.2.1) current).trans mde
      refine fetchSteadyBind (p := fun _ => True) ?_ fun addressed done _ _ => ?_
      · split
        · refine fetchSteadyBind
            (fetchSteadyOfReads (CacheQuery.checkDebug_of_clearHDE_MDE checked hdeChecked mdeChecked va acc size
              (by rw [isFetch]; decide))) fun _ cut _ _ => fetchSteadyPure cut _
        · exact fetchSteadyPure checked translatedAddr
      · refine fetchSteadyBind (fetchSteadyRun (p := fun b => b = false) (profilingOff done) rfl
                                rfl)
          fun profile afterProfile _ exactProfile => ?_
        subst profile
        simp only [Bool.false_eq_true, ite_false]
        let addr := {addressed with vaddress := Sail.BitVec.zeroExtend va 64}
        have event : FetchSteady afterProfile (end_translation addr) (fun _ => True) :=
          ⟨rfl, trivial⟩
        exact fetchSteadyBind event fun _ cut _ _ => fetchSteadyPure cut addr



end IsaWitness.Std.Exception
end
