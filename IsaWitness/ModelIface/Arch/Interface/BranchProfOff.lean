/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import ArmFull
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run

/-!
# [F] `ModelIface.Arch.BranchProfOff`: the branch profiling calls with profiling off (lane M3)

Hand-written interface (as `ModelIface.Arch.S3ProfileOff`, D1026) for the two-run pairing of
`SPEBranch` and `BRBEBranch` in `ModelIface.Step.TwoRun.ProfileOff`.
* `BrbeOffR r`: EL0, no AArch32 EL0, EL3 implemented, `MDCR_EL3.SBRBE = 0` (the conditions of
  `Debug.branchRecordAllowed_el0`): `BranchRecordAllowed EL0` answers `false` after the fixed draws
  `brbeState`, whatever `BRBFCR_EL1.PAUSED` (a `CycleAmbient` register) holds.
* `Facts`: with SPE answering disabled, `SPEBranch` is quiet, and two runs of it end with equal
  draw states when the `StatisticalProfilingEnabled` runs inside pair (`speBranch_occ`, the
  pairing hypothesis `hspe` supplied by the caller's reads-frame); under `BrbeOffR`, `BRBEBranch`
  is `brbeState` with `__last_branch_valid` cleared, and is quiet.

Proved instance in `ModelIface.Arch.Export.BranchProfOff`; not a model assumption.
-/

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Arch.BranchProfOff
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime
open IsaWitness.Std.Exception.Drive (Same)
set_option autoImplicit false

/-- BRBE recording off at EL0, from register facts. -/
def BrbeOffR (r : Regs) : Prop :=
  r.PSTATE.EL = EL0 ∧ featureAt r .FEAT_AA32EL0 = false ∧ haveEL r EL3 = true ∧
    _get_MDCR_EL3_Type_SBRBE (Register.MDCR_EL3.get r) = 0#2

/-- The state after the draws `BranchRecordAllowed EL0` makes under `BrbeOffR`. -/
def brbeState (s : State) : State :=
  bumpState 488 (bumpState 487 (bumpState 490 s))

/-- The branch profiling calls with profiling off. -/
class Facts [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  speBranch_quiet : ∀ (s : State), Debug.Answers (StatisticalProfilingEnabled ()) s false →
    ∀ (tg : BitVec 64) (bt : BranchType) (c tk : Bool), Debug.Quiet (SPEBranch tg bt c tk) s ()
  speBranch_occ : ∀ (s s' t t' : State),
    Debug.Answers (StatisticalProfilingEnabled ()) s false →
    Debug.Answers (StatisticalProfilingEnabled ()) s' false →
    Register.PMSIDR_EL1.get s.regs = Register.PMSIDR_EL1.get s'.regs →
    (∀ X X' : State, X.regs = s.regs → X'.regs = s'.regs → X.choiceState = X'.choiceState →
      X.choiceOcc = X'.choiceOcc → ∃ u u', StatisticalProfilingEnabled () X = .ok false u ∧
        StatisticalProfilingEnabled () X' = .ok false u' ∧ Same X u ∧ Same X' u' ∧
        u.choiceState = u'.choiceState ∧ u.choiceOcc = u'.choiceOcc) →
    s.choiceState = s'.choiceState → s.choiceOcc = s'.choiceOcc →
    ∀ (tg : BitVec 64) (bt : BranchType) (c tk : Bool),
    SPEBranch tg bt c tk s = .ok () t → SPEBranch tg bt c tk s' = .ok () t' →
    t.choiceState = t'.choiceState ∧ t.choiceOcc = t'.choiceOcc
  brbeBranch_run : ∀ (s : State), BrbeOffR s.regs →
    ∀ (bt : BranchType) (c : Bool) (tg : BitVec 64), BRBEBranch bt c tg s =
      .ok () { brbeState s with regs := Register.__last_branch_valid.set false s.regs }
  brbeBranch_quiet : ∀ (s : State), BrbeOffR s.regs →
    ∀ (bt : BranchType) (c : Bool) (tg : BitVec 64), Debug.Quiet (BRBEBranch bt c tg) s ()

end IsaWitness.ModelIface.Arch.BranchProfOff
