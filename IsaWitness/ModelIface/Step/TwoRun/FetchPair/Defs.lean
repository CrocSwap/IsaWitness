/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Spec

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- Register update of `__FetchInstr` on normal return: sets `BTypeCompatible := false`,
`__InstructionStep := false`, and (when `leaf` is present) `InGuardedPage := gp`. -/
def fetchInstrRegs (r : Regs) (gp : Option Bool) : Regs :=
  let r1 := Register.__InstructionStep.set false (Register.BTypeCompatible.set false r)
  match gp with
  | none => r1
  | some b => Register.InGuardedPage.set b r1

/-- Guarded-page bit written to `InGuardedPage` by a leaf fetch translation. -/
def fetchInstrGp (R : Translate.Result) : Option Bool :=
  match R.leaf with
  | none => none
  | some (_, _, d, _) => some d[50]

end IsaWitness.ModelIface.Step.TwoRun
