/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
public import IsaWitness.Cycle.Interface.S3.CensusDefs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.UserView.ExceptionAbortRoutingAgreement

@[expose] public def reads : List Loc :=
  [.bBitVec_64 .SCTLR2_EL1, .bBitVec_64 .SCTLR2_EL2, .bBitVec_64 .HCRX_EL2,
   .bBitVec_64 .MDCR_EL2, .bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0] ++
  regimeReads ++ Mem.CallFootprintCore.allPStateLocs

end IsaWitness.Std.UserView.ExceptionAbortRoutingAgreement

namespace IsaWitness.Std.UserView.ExceptionAbortSyndromeAgreement

@[expose] public def reads : List Loc := .bBool .C40_IMPDEF_BOOL_0 :: ExceptionAbortRoutingAgreement.reads

end IsaWitness.Std.UserView.ExceptionAbortSyndromeAgreement
