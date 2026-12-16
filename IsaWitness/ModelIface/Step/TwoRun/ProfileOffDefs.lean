/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.SpeQueryAgreementDefs
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run

/-!
# `ModelIface.Step.TwoRun.ProfileOffDefs`: profiling off as a register predicate (lane M3, D1960)

`Debug.Off` is a state predicate; a two-run label invariant (`Lab.inv`) is a register predicate.
`ProfOffR` is the register form of "SPE and BRBE do not record at EL0", strong enough to run the
branch profiling calls (`SPEBranch`, `BRBEBranch`) in both runs with the same draws:
* `SpeOffR r`: every state agreeing with `r` on `speReads` answers
  `StatisticalProfilingEnabled () = false` (follows from `Debug.Off`, `speOffR_of_answers`).
* `BrbeOffR r`: EL0, no AArch32 EL0, EL3 implemented, `MDCR_EL3.SBRBE = 0`: the conditions of
  `Debug.branchRecordAllowed_el0`, under which `BranchRecordAllowed EL0` answers `false` after
  the fixed draws `brbeState`, whatever `BRBFCR_EL1.PAUSED` (a `CycleAmbient` register) holds.
-/

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.UserView.SpeQuery
set_option autoImplicit false

/-- SPE answers "disabled" at every state agreeing with `r` on `speReads`. -/
def SpeOffR (r : Regs) : Prop :=
  ∀ s : State, Agree speReads r s.regs → Debug.Answers (StatisticalProfilingEnabled ()) s false

/-- BRBE recording off at EL0 from register facts (`Debug.branchRecordAllowed_el0`). -/
def BrbeOffR (r : Regs) : Prop :=
  r.PSTATE.EL = EL0 ∧ featureAt r .FEAT_AA32EL0 = false ∧ haveEL r EL3 = true ∧
    _get_MDCR_EL3_Type_SBRBE (Register.MDCR_EL3.get r) = 0#2

/-- The state after the draws `BranchRecordAllowed EL0` makes under `BrbeOffR`. -/
def brbeState (s : State) : State :=
  bumpState 488 (bumpState 487 (bumpState 490 s))

/-- Profiling off at EL0, as a register predicate. -/
def ProfOffR (r : Regs) : Prop := SpeOffR r ∧ BrbeOffR r

end IsaWitness.ModelIface.Step.TwoRun.ProfileOff
