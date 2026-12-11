module
public import IsaWitness.Std.Arch.Exception.Defs.SveRestore
public import IsaWitness.Std.Arch.Exception.Defs.Head5
import all IsaWitness.Std.Arch.Exception.Internal.Entry

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.EntryFps` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.EntryFps`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- `BRBEException` / `BranchTo`'s branch-record writes (with the cycle ambient). -/
def brbeFp : Footprint :=
  CycleAmbient ++ [.bVector_BitVec_64_64 .Records_INF,
   .bVector_BitVec_64_64 .Records_SRC, .bVector_BitVec_64_64 .Records_TGT, .bBitVec_32 .EDESR,
   .bInt .__last_cycle_count, .bInt .NUM_BREAKPOINTS, .bInt .NUM_WATCHPOINTS, .bInt .__num_ctx_breakpoints]

/-- `SPEBranch`'s writes not already in `brbeFp`, and `Hint_Branch`'s `Branchtypetaken`. -/
def speSub : Footprint :=
  [.bBitVec_64 .SPESamplePreviousBranchAddress, .field .SPESampleCounter, .field .SPERecordData,
   .field .Branchtypetaken]

def postFootprint : Footprint :=
  ([PField.SS, .ALLINT, .D, .A, .I, .F, .IL, .PAN, .UAO, .BTYPE, .SSBS, .TCO].map .pstate) ++
  [.field ._PC, .field .«__BranchTaken», .field .BTypeNext] ++ brbeFp ++ speSub

def reportFootprint (el : BitVec 2) : Footprint :=
  [.bBitVec_64 (esrOf el), .bBitVec_64 (farOf el), .bBitVec_64 .HPFAR_EL2, .bBitVec_64 .PFAR_EL1,
   .bBitVec_64 .PFAR_EL2, .bBitVec_64 .MFAR_EL3] ++ brbeFp

def saveFootprint (el : BitVec 2) : Footprint :=
  [.bBitVec_64 (elrOf el), .bBitVec_64 (spsrOf el), .pstate .EXLOCK, .pstate .EL, .pstate .nRW, .pstate .SP]

end IsaWitness.Std.Exception
