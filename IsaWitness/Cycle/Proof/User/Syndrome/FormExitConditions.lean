/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Proof.S3V2.EpilogueConditions
public import IsaWitness.Cycle.Interface.UserEntry

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model ArmFull
namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Exact form exit: untaken undefined/unpredictable raises and taken exceptions both preserve
`projRegs` identically (`ExactFormExit`). -/
def ExactFormExit (p : Prog) (x r : State) : Prop :=
  ∀ u, (∀ e, p.run r = .error (.User e) u →
      (IsUNDEFINED e || IsUNPREDICTABLE e) = true → ExecW x u → projRegs u = projRegs r) ∧
    (p.run r = .error (.User (.Error_ExceptionTaken ())) u →
      u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ projRegs u = projRegs r)

/-- FP-status-permitting form exit: only a taken FP exception may advance FPSR cumulative flags
(`FormExitFP`, v10 `EntryCycle387`). -/
def FormExitFP (p : Prog) (x r : State) : Prop :=
  ∀ u, (∀ e, p.run r = .error (.User e) u →
      (IsUNDEFINED e || IsUNPREDICTABLE e) = true → ExecW x u → projRegs u = projRegs r) ∧
    (p.run r = .error (.User (.Error_ExceptionTaken ())) u →
      u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ ProjEndFP r u)

end IsaWitness.Cycle.Proof.User.Syndrome
