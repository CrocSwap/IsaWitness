module
public import IsaWitness.Std.Arch.Exception.Internal.Seg5Eq
public import IsaWitness.Std.Arch.Exception.Defs.Vo
public import IsaWitness.Std.Arch.Exception.Defs.Spsr
public import IsaWitness.Std.Kit.Tools.NoUser

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.Seg4Split` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.Seg4Split`). -/

@[expose] public section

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

noncomputable def seg4pre (target_el : BitVec 2) (except : ExceptionRecord) (preferred_exception_return : BitVec 64) (vect_offset : Int) : SailM Unit := do
  if ((! ((BEq.beq except.exceptype Exception_IRQ) || (BEq.beq except.exceptype Exception_FIQ))) : Bool)
  then
    (do
      (AArch64_ReportException except target_el))
  else (pure (()))
  let w__57 ← (( do (HaveBRBExt ()) ) : SailM Bool )
  if (w__57 : Bool)
  then
    (do
      let w__58 ← (( do (VBAR_read target_el) ) : SailM (BitVec 64) )
      (BRBEException except preferred_exception_return
        ((Sail.BitVec.extractLsb w__58 63 11) +++ (integer_subrange vect_offset 10 0)) target_el
        except.trappedsyscallinst))
  else (pure (()))
  (pure (()))

end
end IsaWitness.Std.Exception
