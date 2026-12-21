/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
section
open signal
open option
open exception
open arm_acc_type
open __InstrEnc
open WFxType
open VFPNegMul
open VCGTtype
open VCGEType
open VBitOps
open VBitOp
open VARange
open Unpredictable
open TranslationStage
open TimeStamp
open TMFailure
open TLBIOp
open TLBIMemAttr
open TLBILevel
open TGx
open SystemHintOp
open Signal
open ShiftType
open Shareability
open SecurityState
open SVECmp
open SRType
open SMEExceptionType
open SDFType
open RestrictType
open Register
open Regime
open ReduceOp
open PrivilegeLevel
open PrefetchHint
open PSTATEField
open PGSe
open PASpace
open PARTIDspaceType
open OpType
open MoveWideOp
open MemType
open MemTagType
open MemOp
open MemAtomicOp
open MOPSStage
open MBReqTypes
open MBReqDomain
open LogicalOp
open InterruptID
open InstrSet
open ImmediateOp
open GPCF
open GCSInstruction
open Feature
open Fault
open FPUnaryOp
open FPType
open FPRounding
open FPMaxMinOp
open FPExc
open FPConvOp
open ExtendType
open ExceptionalOccurrenceTargetState
open Exception
open ErrorState
open DeviceType
open DescriptorType
open DSBAlias
open CrossTriggerIn
open CountOp
open Constraint
open CompareOp
open CacheType
open CachePASpace
open CacheOpScope
open CacheOp
open BranchType
open BarrierExt
open Barrier
open ArchVersion
open AccessType
open ATAccess


omit hMF in
def mzVL : SailM Int := do
  let w__13 ← (( do readReg PSTATE ) : SailM ProcState )
  let w__14 ← (( do (IsSVEEnabled w__13.EL) ) : SailM Bool )
  if (w__14 : Bool) then (CurrentVL_read ()) else (pure (128))

omit hMF in
def mzZloop (VL : Int) : SailM Unit := do
  let loop_n_lower : Nat := 0
  let loop_n_upper : Nat := 31
  (do
    let mut loop_vars := ()
    for n in [loop_n_lower:loop_n_upper:1]i do
      let () := loop_vars
      loop_vars ← do
        let w__16 ← (( do (ConstrainUnpredictableBool Unpredictable_SVEZEROUPPER) ) :
          SailM Bool )
        if (w__16 : Bool)
        then
          (do
            let w__17 ← (( do readReg _Z ) : SailM (Vector (BitVec 2048) 32) )
            let w__18 ← (( do readReg _Z ) : SailM (Vector (BitVec 2048) 32) )
            writeReg _Z (vectorUpdate w__17 (Sail.Int.toNatChecked (n))
              (Sail.BitVec.castWidth (m := 2048) (Sail.BitVec.zeroExtend
                (Sail.BitVec.extractLsb
                  (GetElem?.getElem! w__18 (Sail.Int.toNatChecked (n)))
                  (Sail.Int.toNatChecked ((VL -i 1))) 0) MAX_VL))))
        else (pure (()))
    (pure loop_vars))

end
end IsaWitness.Std.Exception
