/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.ProfileOffDefs
public import IsaWitness.ModelIface.Step.Agreement.Internal.SpeQueryAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.CycleReads
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProfilingRead
public import IsaWitness.ModelIface.Step.TwoRun.CycleChoice
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.SpeBranch
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Brbe
public import IsaWitness.ModelIface.Arch.Debug.Internal.Config

/-!
# `ModelIface.Step.TwoRun.ProfileOff`: the branch profiling calls under `ProfOffR` (lane M3)

Single-run facts for the two-run pairing of `SPEBranch` and `BRBEBranch` (the only profiling
calls of the branch programs):
* `speOffR_of_answers` (so `Debug.Off s → SpeOffR s.regs`), `profOffR_of_off`;
* `profOffR_agree`: `ProfOffR` depends only on `speReads` (disjoint from `CycleAmbient`);
* `speBranch_quietR`, `brbeBranch_quietR`: both calls are `Debug.Quiet` under `ProfOffR`;
* `speBranch_occ`: two runs of `SPEBranch` from states agreeing on `speReads` and
  `PMSIDR_EL1` with the same draw state end with the same draw state (the two possible calls of
  `StatisticalProfilingEnabled` are paired by its reads-frame,
  `SpeQuery.statisticalProfilingQuery`);
* `brbeBranch_run`: `BRBEBranch` ends at `brbeState s` with `__last_branch_valid` cleared.
-/

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.SpeQuery
open IsaWitness.Std.Exception.Drive (Same Keeps)
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Regime
namespace IsaWitness.ModelIface.Step.TwoRun.ProfileOff
set_option autoImplicit false

variable [IsaWitness.ModelIface.Step.StepFacts]
set_option linter.unusedSectionVars false

theorem speOffR_of_answers {s0 : State}
    (h : Debug.Answers (StatisticalProfilingEnabled ()) s0 false) : SpeOffR s0.regs := by
  intro s hag u same
  let u0 : State := { u with regs := s0.regs }
  have h0 : Debug.Answers (StatisticalProfilingEnabled ()) u0 false :=
    CycleReads.answers_same_regs (s := s0) (t := u0)
      (CycleReads.QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled ())
      (CycleReads.sp_keep ()) rfl h
  obtain ⟨w0, e0, -, -, -, -⟩ := h0 u0 ⟨rfl, rfl, rfl, rfl⟩
  have hreg : Agree speReads u0.regs u.regs := by
    show Agree speReads s0.regs u.regs
    rw [same.1]; exact hag
  have hrel := actionRequires_run (statisticalProfilingQuery ()) (fun _ h => h) u0 u hreg rfl
  rw [e0] at hrel
  cases e : StatisticalProfilingEnabled () u with
  | error err w => rw [e] at hrel; exact absurd hrel (by simp [ResRel])
  | ok v w =>
    rw [e] at hrel
    obtain ⟨hv, -, -⟩ := hrel
    have hk := success_projection IsaWitness.Std.Exception.rmte _ (CycleReads.sp_keep ()) u w v e
    simp only [IsaWitness.Std.Exception.rmte, Prod.mk.injEq] at hk
    exact ⟨w, hv ▸ e, by simp_all⟩


theorem agreeL_refl (ls : List Loc) (r : Regs) : Agree ls r r :=
  fun l _ => IsaWitness.Std.UserView.LocAlg.copy_self l r

theorem agreeL_trans {ls : List Loc} {a b c : Regs} (h1 : Agree ls a b) (h2 : Agree ls b c) :
    Agree ls a c := by
  intro m hm
  have e2 := h2 m hm
  rw [← h1 m hm, IsaWitness.Std.UserView.LocAlg.copy_src] at e2
  exact e2

theorem spe_pair {X X' : State} (h : SpeOffR X.regs) (h' : SpeOffR X'.regs)
    (hag : Agree speReads X.regs X'.regs) (hcs : X.choiceState = X'.choiceState)
    (hocc : X.choiceOcc = X'.choiceOcc) :
    ∃ u u', StatisticalProfilingEnabled () X = .ok false u ∧
      StatisticalProfilingEnabled () X' = .ok false u' ∧ Same X u ∧ Same X' u' ∧
      u.choiceState = u'.choiceState ∧ u.choiceOcc = u'.choiceOcc := by
  obtain ⟨u, e, r1, m1, t1, v1⟩ := h X (agreeL_refl _ _) X ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u', e', r2, m2, t2, v2⟩ := h' X' (agreeL_refl _ _) X' ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨-, -, hc, ho⟩ := ModelIface.Step.TwoRun.choiceAgree_of_query_requires
    (CycleReads.QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled ())
    (statisticalProfilingQuery ()) hag hcs hocc e e'
  exact ⟨u, u', e, e', ⟨r1, m1, t1, v1⟩, ⟨r2, m2, t2, v2⟩, hc, ho⟩

theorem spe_rs {X X' : State} (h : SpeOffR X.regs) (h' : SpeOffR X'.regs)
    (hag : Agree speReads X.regs X'.regs) (hcs : X.choiceState = X'.choiceState)
    (hocc : X.choiceOcc = X'.choiceOcc) :
    (Kit.Pilot.Contract.resultState (StatisticalProfilingEnabled () X)).choiceState =
        (Kit.Pilot.Contract.resultState (StatisticalProfilingEnabled () X')).choiceState ∧
      (Kit.Pilot.Contract.resultState (StatisticalProfilingEnabled () X)).choiceOcc =
        (Kit.Pilot.Contract.resultState (StatisticalProfilingEnabled () X')).choiceOcc := by
  obtain ⟨u, u', e, e', -, -, hc, ho⟩ := spe_pair h h' hag hcs hocc
  rw [e, e']
  exact ⟨hc, ho⟩

set_option maxHeartbeats 2000000 in
theorem speBranch_occ {s s' t t' : State} (h : SpeOffR s.regs) (h' : SpeOffR s'.regs)
    (hag : Agree speReads s.regs s'.regs)
    (hpm : Register.PMSIDR_EL1.get s.regs = Register.PMSIDR_EL1.get s'.regs)
    (hcs : s.choiceState = s'.choiceState) (hocc : s.choiceOcc = s'.choiceOcc)
    (tg : BitVec 64) (bt : BranchType) (c tk : Bool)
    (e : SPEBranch tg bt c tk s = .ok () t) (e' : SPEBranch tg bt c tk s' = .ok () t') :
    t.choiceState = t'.choiceState ∧ t.choiceOcc = t'.choiceOcc := by
  rw [IsaWitness.Std.Debug.Off.speBranch_spec s (h s (agreeL_refl _ _))] at e
  rw [IsaWitness.Std.Debug.Off.speBranch_spec s' (h' s' (agreeL_refl _ _))] at e'
  injection e with _ e
  injection e' with _ e'
  subst e e'
  cases tk
  · simp only [Bool.false_eq_true, ↓reduceDIte]
    exact spe_rs h h' hag hcs (by rw [hocc])
  · have hpm' : s.regs.bank_BitVec_64 .PMSIDR_EL1 = s'.regs.bank_BitVec_64 .PMSIDR_EL1 := hpm
    simp only [↓reduceDIte, ← hpm']
    split
    · obtain ⟨hc1, ho1⟩ := spe_rs (X := bumpState 594 (bumpState 593 s))
        (X' := bumpState 594 (bumpState 593 s')) h h' hag hcs (by simp only [bumpState, hocc])
      exact spe_rs h h' hag (by dsimp only; exact hc1) (by dsimp only; exact ho1)
    · exact spe_rs h h' hag hcs (by rw [hocc])


open IsaWitness.Std.Kit.Closure.CS in
set_option maxHeartbeats 2000000 in
theorem speBranch_quietR [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (s : State)
    (h : SpeOffR s.regs) (tg : BitVec 64) (bt : BranchType) (c tk : Bool) :
    Debug.Quiet (SPEBranch tg bt c tk) s () := by
  have hr := IsaWitness.Std.Debug.Off.speBranch_spec s (h s (agreeL_refl _ _)) tg bt c tk
  off_quiet hr keep CsAuto.ArmFull.Functions.SPEBranch tg bt c tk

private theorem elUsing_noAA32_run' [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    (s : State) (el : BitVec 2) (h32 : haveAArch32EL s.regs el = false) :
    ELUsingAArch32 el s =
      .ok false (bumpState 488 (bumpState 487 (isSecureBelowEL3 s).2)) := by
  have hr := isSecureBelowEL3_regs s
  unfold ELUsingAArch32 ELStateUsingAArch32
  simp [bind, EStateM.bind, isSecureBelowEL3_run, occLabel_run, PreSail.undefined_bool_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    elK_run, elK, bump_regs, hr, h32, ArmFull.assert, PreSail.assert]

theorem branchRecordAllowed_run [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (s : State)
    (h : BrbeOffR s.regs) :
    BranchRecordAllowed s.regs.PSTATE.EL s = .ok false (brbeState s) := by
  obtain ⟨h0, h32, h3, hoff⟩ := h
  rw [h0]
  have hrun := elUsing_noAA32_run' s EL0 (by simpa [haveAArch32EL] using h32)
  have hb : (isSecureBelowEL3 s).2 = bumpState 490 s := by simp [isSecureBelowEL3, h3]
  rw [hb] at hrun
  have hne : (EL0 == EL3) = false := by decide
  have hDisable : _get_MDCR_EL3_Type_SBRBE (s.regs.bank_BitVec_64 .MDCR_EL3) = 0#2 := hoff
  unfold BranchRecordAllowed
  simp [bind, EStateM.bind, hrun, PreSail.readReg_apply, haveEL_run, bump_regs, hne,
    h3, hDisable, pure, EStateM.pure, IsaWitness.Std.sail_ite_apply, brbeState]


theorem brbeBranch_run [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (s : State)
    (h : BrbeOffR s.regs) (bt : BranchType) (c : Bool) (tg : BitVec 64) :
    BRBEBranch bt c tg s =
      .ok () { brbeState s with regs := Register.__last_branch_valid.set false s.regs } := by
  have hrun := branchRecordAllowed_run s h
  obtain ⟨h0, h32, h3, hoff⟩ := h
  obtain ⟨u, e, hu, -, -, -, hb⟩ := IsaWitness.Std.Debug.Off.brbe_spec s
    (IsaWitness.Std.Debug.branchRecordAllowed_el0 s h0 h32 h3 hoff) bt c tg
  rw [hrun] at hb
  cases hb
  exact e

theorem brbeBranch_quietR [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (s : State)
    (h : BrbeOffR s.regs) (bt : BranchType) (c : Bool) (tg : BitVec 64) :
    Debug.Quiet (BRBEBranch bt c tg) s () := by
  refine ⟨_, brbeBranch_run s h bt c tg, rfl, rfl, rfl, rfl, ?_⟩
  footprint_frame


theorem speOffR_agree {r r' : Regs} (h : SpeOffR r) (hag : Agree speReads r r') : SpeOffR r' :=
  fun s hs => h s (agreeL_trans hag hs)

theorem brbeOffR_agree {r r' : Regs} (h : BrbeOffR r) (hag : Agree speReads r r') :
    BrbeOffR r' := by
  obtain ⟨h0, h32, h3, hoff⟩ := h
  have hfi : r.FeatureImpl = r'.FeatureImpl := by
    have e := congrArg (fun q : Regs => q.FeatureImpl) (hag (Loc.field .FeatureImpl) (by decide))
    simpa [Loc.copy] using e
  have hf : ∀ f, featureAt r f = featureAt r' f := featureAt_congr hfi
  have hel : r.PSTATE.EL = r'.PSTATE.EL :=
    IsaWitness.Std.SimdAccess.agree_pstateField hag .EL (by decide)
  have hm : r.bank_BitVec_64 .MDCR_EL3 = r'.bank_BitVec_64 .MDCR_EL3 :=
    IsaWitness.Std.agree_b64 hag .MDCR_EL3 (by decide)
  refine ⟨hel ▸ h0, hf _ ▸ h32, ?_, ?_⟩
  · simpa only [haveEL, hf] using h3
  · show _get_MDCR_EL3_Type_SBRBE (r'.bank_BitVec_64 .MDCR_EL3) = 0#2
    rw [← hm]; exact hoff

theorem profOffR_agree {r r' : Regs} (h : ProfOffR r) (hag : Agree speReads r r') :
    ProfOffR r' :=
  ⟨speOffR_agree h.1 hag, brbeOffR_agree h.2 hag⟩

/-- `Debug.Off` and `UserCtx` plus the BRBE register facts give `ProfOffR`. -/
theorem profOffR_of_off {s : State} (hoff : Debug.Off s) (hb : BrbeOffR s.regs) :
    ProfOffR s.regs :=
  ⟨speOffR_of_answers hoff.speOff, hb⟩

end IsaWitness.ModelIface.Step.TwoRun.ProfileOff
