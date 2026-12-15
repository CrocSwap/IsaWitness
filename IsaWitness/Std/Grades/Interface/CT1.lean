/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Grades.Interface.CT0
public import IsaWitness.Std.Grades.Interface.Config

/-!
# CT1 Data-Independent Timing Interface (D1640, Approved Ladder + G5, [F])

Follows `security-grades-approved.md`:
- CT0Full + `cfg.dit = true` (FEAT_DIT);
- inside the DIT window (`inWindow k`): `PSTATE.DIT = 1` (`ditActive`) and
  instruction word is DIT-listed or public control (`ditOrPubCtrl`);
- on every step: no SVE/SME (`noSveSme`);
- outside the DIT window (`¬ inWindow k`, G5): no secret-dependent operand
  (`noSecretOperandOutside`);
- P3 (Arm's DIT timing contract) is a named `CLAIM_CONDITION` in the ledger,
  never a Lean hypothesis.
-/
@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Std.Grades
set_option autoImplicit false

/-- **CT1 (Data-Independent Timing, Approved Ladder + G5)**. -/
def CT1 (cfg : GradeConfig) (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv halted : State → Prop)
    (inWindow : Nat → Prop) (ditActive : State → Prop)
    (fetchedAt : State → BitVec 32 → Prop)
    (ditOrPubCtrl noSveSme : BitVec 32 → Prop)
    (noSecretOperandOutside : State → BitVec 32 → Prop) : Prop :=
  cfg.dit = true ∧
  CT0Full step pub pubMem inv halted ∧
  ∀ (n k : Nat) (s s_k t : State) (obs obs_k : TraceObs) (w : BitVec 32),
    inv s → RunToHalt step halted n s t obs →
    k < n → RunN step k s s_k obs_k →
    fetchedAt s_k w →
    noSveSme w ∧
    (inWindow k → ditActive s_k ∧ ditOrPubCtrl w) ∧
    (¬ inWindow k → noSecretOperandOutside s_k w)

end IsaWitness.Std.Grades
