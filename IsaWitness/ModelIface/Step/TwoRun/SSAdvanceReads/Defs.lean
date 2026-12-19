/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.CensusDefs

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.UserView
set_option autoImplicit false

/-- The registers `SSAdvance` reads (no `NZCV`; of PSTATE only `EL`, `nRW`, `SS`). -/
def ssReads : List Loc :=
  regimeReads ++ [.pstate .SS, .bBitVec_64 .MDCR_EL2, .bBitVec_64 .MDSCR_EL1,
    .bBitVec_32 ._HDCR, .bBitVec_32 ._HCR]

end IsaWitness.ModelIface.Step.TwoRun
