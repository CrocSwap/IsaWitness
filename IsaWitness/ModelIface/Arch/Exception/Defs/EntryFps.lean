module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Exception.EntryFps
public import IsaWitness.ModelIface.Arch.Exception.Defs.SveRestore
public import IsaWitness.ModelIface.Arch.Exception.Defs.Head5
import IsaWitness.ModelIface.Arch.Exception.Internal.Entry

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.EntryFps` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.EntryFps`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def postFootprint : Footprint :=
  ([PField.SS, .ALLINT, .D, .A, .I, .F, .IL, .PAN, .UAO, .BTYPE, .SSBS, .TCO].map .pstate) ++
  [.field ._PC, .field .«__BranchTaken», .field .BTypeNext] ++ brbeFp ++ speSub

def reportFootprint (el : BitVec 2) : Footprint :=
  [.bBitVec_64 (esrOf el), .bBitVec_64 (farOf el), .bBitVec_64 .HPFAR_EL2, .bBitVec_64 .PFAR_EL1,
   .bBitVec_64 .PFAR_EL2, .bBitVec_64 .MFAR_EL3] ++ brbeFp

def saveFootprint (el : BitVec 2) : Footprint :=
  [.bBitVec_64 (elrOf el), .bBitVec_64 (spsrOf el), .pstate .EXLOCK, .pstate .EL, .pstate .nRW,
      .pstate .SP]

end IsaWitness.Std.Exception
