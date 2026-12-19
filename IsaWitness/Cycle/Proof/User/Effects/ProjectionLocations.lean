/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Effects
set_option autoImplicit false

/-- User-visible projection locations (matches `UserView.userLocs` in `Liftable.Defs`). -/
def errorOrderUserLocs : List Loc :=
  (List.finRange 31).map Loc.gpr ++ (List.finRange 32).map Loc.z ++
  [.nzcv, .field .SP_EL0, .field .«_PC», .pstate .EL, .field .FPCR, .field .FPSR,
   .bBitVec_64 .TPIDR_EL0, .bBitVec_64 .TPIDRRO_EL0,
   .bBitVec_64 .ELR_EL1, .bBitVec_64 .ELR_EL2, .bBitVec_64 .ELR_EL3,
   .bBitVec_64 .SPSR_EL1, .bBitVec_64 .SPSR_EL2, .bBitVec_64 .SPSR_EL3]

end IsaWitness.Cycle.Proof.User.Effects
