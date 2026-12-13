/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Spsr
import IsaWitness.ModelIface.Arch.Exception.Defs.Spsr
public import IsaWitness.ModelIface.Arch.Exception.Internal.Seg

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The SPSR block of `takeTail` (seg3 up to the NV2 reclassification) as its own action. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000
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

theorem seg3_spsr (target_el : BitVec 2) (except : ExceptionRecord) (preferred_exception_return :
    BitVec 64) (vect_offset_in : Int) (sync_errors : Bool) (from_32 : Bool) (vect_offset : Int) :
    seg3 target_el except preferred_exception_return vect_offset_in sync_errors from_32 vect_offset
        =
      (spsrBlock target_el except >>= fun spsr => do
  let w__56 ← (( do
    (pure ((← do
          (pure ((← do
                (HaveNV2Ext ())) && ((BEq.beq except.exceptype Exception_NV2DataAbort) : Bool)))) &&
                    ((target_el == EL3) : Bool)))
    ) : SailM Bool )
  let except : ExceptionRecord :=
    if (w__56 : Bool)
    then { except with exceptype := Exception_DataAbort }
    else except
  (seg4 target_el except preferred_exception_return vect_offset_in sync_errors from_32 vect_offset
      spsr)) := by
  rw [seg3_unfold]; simp only [spsrBlock, bind_assoc, pure_bind]
end
end IsaWitness.Std.Exception
