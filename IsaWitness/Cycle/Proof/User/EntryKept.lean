/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User
set_option autoImplicit false

/-- User registers outside the banked PC/status and the separately framed low vector lanes. -/
def entryKept (r : Regs) :=
  (r.SP_EL0, r.gpr, r.FPCR, r.FPSR, r.bank_BitVec_64 .TPIDR_EL0, r.bank_BitVec_64 .TPIDRRO_EL0)

def entryInert : Loc → Bool
  | .gpr _ | .field .SP_EL0 | .field .FPCR | .field .FPSR => false
  | .bBitVec_64 k => decide (k ≠ .TPIDR_EL0 ∧ k ≠ .TPIDRRO_EL0)
  | _ => true

end IsaWitness.Cycle.Proof.User
