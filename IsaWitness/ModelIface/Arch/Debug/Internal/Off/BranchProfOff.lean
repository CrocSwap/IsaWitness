/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.BranchProfOff
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.SpeBranch
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Brbe
public import IsaWitness.ModelIface.Arch.Debug.Internal.Config

/-! # `Arch.Debug.Internal.Off.BranchProfOff`: proofs of `ModelIface.Arch.BranchProfOff.Facts`
(lane M3). `SPEBranch` from `speBranch_spec`; `BRBEBranch` from `brbe_spec` and the exact run of
`BranchRecordAllowed EL0` (the argument of `Debug.branchRecordAllowed_el0`). -/

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime
open IsaWitness.Std.Exception.Drive (Same)
open IsaWitness.ModelIface.Arch.BranchProfOff
namespace IsaWitness.Std.Debug.Off.BranchProfOff
set_option autoImplicit false
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]

open IsaWitness.Std.Kit.Closure.CS in
set_option maxHeartbeats 2000000 in
theorem speBranch_quietA (s : State) (h : Debug.Answers (StatisticalProfilingEnabled ()) s false)
    (tg : BitVec 64) (bt : BranchType) (c tk : Bool) :
    Debug.Quiet (SPEBranch tg bt c tk) s () := by
  have hr := IsaWitness.Std.Debug.Off.speBranch_spec s h tg bt c tk
  off_quiet hr keep CsAuto.ArmFull.Functions.SPEBranch tg bt c tk

private theorem spe_rs {s s' X X' : State}
    (hspe : ∀ X X' : State, X.regs = s.regs → X'.regs = s'.regs →
      X.choiceState = X'.choiceState → X.choiceOcc = X'.choiceOcc →
      ∃ u u', StatisticalProfilingEnabled () X = .ok false u ∧
        StatisticalProfilingEnabled () X' = .ok false u' ∧ Same X u ∧ Same X' u' ∧
        u.choiceState = u'.choiceState ∧ u.choiceOcc = u'.choiceOcc)
    (hr : X.regs = s.regs) (hr' : X'.regs = s'.regs) (hcs : X.choiceState = X'.choiceState)
    (hocc : X.choiceOcc = X'.choiceOcc) :
    (Kit.Pilot.Contract.resultState (StatisticalProfilingEnabled () X)).choiceState =
        (Kit.Pilot.Contract.resultState (StatisticalProfilingEnabled () X')).choiceState ∧
      (Kit.Pilot.Contract.resultState (StatisticalProfilingEnabled () X)).choiceOcc =
        (Kit.Pilot.Contract.resultState (StatisticalProfilingEnabled () X')).choiceOcc := by
  obtain ⟨u, u', e, e', -, -, hc, ho⟩ := hspe X X' hr hr' hcs hocc
  rw [e, e']
  exact ⟨hc, ho⟩

set_option maxHeartbeats 2000000 in
theorem speBranch_occA (s s' t t' : State)
    (h : Debug.Answers (StatisticalProfilingEnabled ()) s false)
    (h' : Debug.Answers (StatisticalProfilingEnabled ()) s' false)
    (hpm : Register.PMSIDR_EL1.get s.regs = Register.PMSIDR_EL1.get s'.regs)
    (hspe : ∀ X X' : State, X.regs = s.regs → X'.regs = s'.regs →
      X.choiceState = X'.choiceState → X.choiceOcc = X'.choiceOcc →
      ∃ u u', StatisticalProfilingEnabled () X = .ok false u ∧
        StatisticalProfilingEnabled () X' = .ok false u' ∧ Same X u ∧ Same X' u' ∧
        u.choiceState = u'.choiceState ∧ u.choiceOcc = u'.choiceOcc)
    (hcs : s.choiceState = s'.choiceState) (hocc : s.choiceOcc = s'.choiceOcc)
    (tg : BitVec 64) (bt : BranchType) (c tk : Bool)
    (e : SPEBranch tg bt c tk s = .ok () t) (e' : SPEBranch tg bt c tk s' = .ok () t') :
    t.choiceState = t'.choiceState ∧ t.choiceOcc = t'.choiceOcc := by
  rw [IsaWitness.Std.Debug.Off.speBranch_spec s h] at e
  rw [IsaWitness.Std.Debug.Off.speBranch_spec s' h'] at e'
  injection e with _ e
  injection e' with _ e'
  subst e e'
  cases tk
  · simp only [Bool.false_eq_true, ↓reduceDIte]
    exact spe_rs (X := bumpState 594 (bumpState 593 s)) (X' := bumpState 594 (bumpState 593 s'))
      hspe rfl rfl hcs (by simp only [bumpState, hocc])
  · have hpm' : s.regs.bank_BitVec_64 .PMSIDR_EL1 = s'.regs.bank_BitVec_64 .PMSIDR_EL1 := hpm
    simp only [↓reduceDIte, ← hpm']
    split
    · obtain ⟨hc1, ho1⟩ := spe_rs (X := bumpState 594 (bumpState 593 s))
        (X' := bumpState 594 (bumpState 593 s')) hspe rfl rfl hcs
        (by simp only [bumpState, hocc])
      exact spe_rs hspe rfl rfl (by dsimp only; exact hc1) (by dsimp only; exact ho1)
    · exact spe_rs (X := bumpState 594 (bumpState 593 s)) (X' := bumpState 594 (bumpState 593 s'))
        hspe rfl rfl hcs (by simp only [bumpState, hocc])

private theorem elUsing_noAA32_run' (s : State) (el : BitVec 2)
    (h32 : haveAArch32EL s.regs el = false) :
    ELUsingAArch32 el s =
      .ok false (bumpState 488 (bumpState 487 (isSecureBelowEL3 s).2)) := by
  have hr := isSecureBelowEL3_regs s
  unfold ELUsingAArch32 ELStateUsingAArch32
  simp [bind, EStateM.bind, isSecureBelowEL3_run, occLabel_run, PreSail.undefined_bool_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    elK_run, elK, bump_regs, hr, h32, ArmFull.assert, PreSail.assert]

theorem branchRecordAllowed_run (s : State) (h : BrbeOffR s.regs) :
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

theorem brbeBranch_runA (s : State) (h : BrbeOffR s.regs) (bt : BranchType) (c : Bool)
    (tg : BitVec 64) :
    BRBEBranch bt c tg s =
      .ok () { brbeState s with regs := Register.__last_branch_valid.set false s.regs } := by
  have hrun := branchRecordAllowed_run s h
  obtain ⟨h0, h32, h3, hoff⟩ := h
  obtain ⟨u, e, hu, -, -, -, hb⟩ := IsaWitness.Std.Debug.Off.brbe_spec s
    (IsaWitness.Std.Debug.branchRecordAllowed_el0 s h0 h32 h3 hoff) bt c tg
  rw [hrun] at hb
  cases hb
  exact e

theorem brbeBranch_quietA (s : State) (h : BrbeOffR s.regs) (bt : BranchType) (c : Bool)
    (tg : BitVec 64) : Debug.Quiet (BRBEBranch bt c tg) s () := by
  refine ⟨_, brbeBranch_runA s h bt c tg, rfl, rfl, rfl, rfl, ?_⟩
  footprint_frame

end IsaWitness.Std.Debug.Off.BranchProfOff
