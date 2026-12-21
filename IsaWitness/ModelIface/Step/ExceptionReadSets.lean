/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
public import IsaWitness.ModelIface.Step.VectorLengthAgreementDefs

namespace IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

@[expose] public def enableReads : List Loc :=
  regimeReads ++ Mem.CallFootprintCore.allPStateLocs ++
    [.bBitVec_64 .CPACR_EL1, .bBitVec_64 .CPTR_EL2, .bBitVec_64 .CPTR_EL3,
     .bBitVec_32 .NSACR, .bBitVec_32 ._CPACR, .bBitVec_32 ._HCPTR]

@[expose] public def branchReads : List Loc :=
  regimeReads ++ Mem.CallFootprintCore.allPStateLocs ++
    [.bBitVec_64 .BRBFCR_EL1, .bBitVec_64 .MDCR_EL3, .bBitVec_64 .BRBCR_EL1,
     .bBitVec_64 .BRBCR_EL2, .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR_EL3,
     .bBitVec_64 .MDCR_EL2, .bBitVec_64 .PMBLIMITR_EL1, .bBitVec_64 .PMBSR_EL1,
     .bBitVec_64 .PMSCR_EL1, .bBitVec_64 .PMSCR_EL2,
     .bBitVec_64 .SPESamplePreviousBranchAddress,
     .bBool .SPESamplePreviousBranchAddressValid,
     .bVector_BitVec_64_32 .SPESampleAddress,
     .bVector_Bool_32 .SPESampleAddressValid,
     .bBitVec_8 .SPESampleSubclass,
     .bBitVec_64 .SPESampleEvents,
     .bBitVec_64 .PMSIDR_EL1,
     .bBool .SPESampleInFlight]

/-- Raw PSTATE reads in the restore are covered by both query sets. -/
@[expose] public def checkpointReads : List Loc :=
  (lengthReads ++ enableReads) ++
    (([.field .TSTATE, .field .«_FFR»] ++ List.ofFn (n := 32) Loc.z) ++ List.ofFn (n := 16) Loc.p)

@[expose] public def failTransactionReads : List Loc := checkpointReads ++ branchReads

namespace ExceptionVectorAgreement

@[expose] public def vectorReads : List Loc :=
  ((((lengthReads ++ enableReads) ++ [.field .«_ZA», .field .«_FFR»]) ++
    List.ofFn (n := 32) Loc.z) ++ List.ofFn (n := 16) Loc.p) ++ List.ofFn (n := 31) Loc.gpr

end ExceptionVectorAgreement
end IsaWitness.Std.UserView
