module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Tail

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.Seg` (charter H6: definition-only module;
  the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.Seg`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000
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





noncomputable def seg6 (target_el : BitVec 2) (except : ExceptionRecord) (preferred_exception_return
    : BitVec 64) (vect_offset_in : Int) (sync_errors : Bool) (vect_offset : Int) : SailM Unit := do
  let branch_conditional : Bool := false
  let w__100 ← (( do (VBAR_read__1 ()) ) : SailM (BitVec 64) )
  (BranchTo ((Sail.BitVec.extractLsb w__100 63 11) +++ (integer_subrange vect_offset 10 0))
    BranchType_EXCEPTION branch_conditional)
  (CheckExceptionCatch true)
  if (sync_errors : Bool)
  then
    (do
      let _ : Unit := (SynchronizeErrors ())
      let iesb_req : Bool := true
      (TakeUnmaskedPhysicalSErrorInterrupts iesb_req))
  else (pure (()))
  (EndOfInstruction ())

end
end IsaWitness.Std.Exception
