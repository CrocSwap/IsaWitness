/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.SvcCycleLift
public import IsaWitness.Cycle.Proof.User.Syndrome.SeeProjectionCore

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `EntryCycle357S` — whole-cycle SVC + non-SVC entry join -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Join SVC and non-SVC entry branches into `EntryOffset s t ∧ EntryHostPC s t`
(`EntryCycle357S` / `OtherCycleRegs`). -/
theorem entryCycle357S_join {s t : State}
    (hSvc : Boundary.cycleSvcWord s ≠ none → EntryOffset s t ∧ EntryHostPC s t)
    (hOther : Boundary.cycleSvcWord s = none → projRegs t = projRegs s) :
    EntryOffset s t ∧ EntryHostPC s t := by
  by_cases hs : Boundary.cycleSvcWord s = none
  · exact ⟨entryOffset_of_exact (hOther hs), entryHostPC_of_no_svc hs⟩
  · exact hSvc hs

/-- Transitivity of projected-register preservation across `userEnd` (`EntryEndRegs`). -/
theorem entryEndRegs_trans {s u t : State}
    (h1 : projRegs u = projRegs s) (h2 : projRegs t = projRegs u) :
    projRegs t = projRegs s :=
  h2.trans h1

/-- Compose `SEE` update with a projection-preserving retry tail (`RetryTailProjection`). -/
theorem retryTail_projRegs {s t : State} {v : Int}
    (htail : projRegs t = projRegs { s with regs := Register.SEE.set v s.regs }) :
    projRegs t = projRegs s :=
  htail.trans (projRegs_set_see s v)

end IsaWitness.Cycle.Proof.User.Syndrome
