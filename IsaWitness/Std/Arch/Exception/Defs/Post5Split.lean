module
public import IsaWitness.Std.Arch.Exception.Defs.RdFrames

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.Post5Split` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.Post5Split`). -/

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

/-- Literal suffix of `AArch64_TakeException`, from `SynchronizeContext` to `EndOfInstruction`. -/

noncomputable def post5r (target_el : BitVec 2) (except : ExceptionRecord) (preferred_exception_return : BitVec 64) (vect_offset_in : Int) (sync_errors : Bool) (from_32 : Bool) (vect_offset : Int) (spsr : BitVec 64) : SailM Unit := do
  let w__68 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__68 with SS := 0#1 }
  let w__71 ← nmiCond target_el
  if (w__71 : Bool)
  then
    (do
      let w__72 ← (( do readReg PSTATE ) : SailM ProcState )
      let w__73 ← (( do (SCTLR_read__1 ()) ) : SailM (BitVec 64) )
      writeReg PSTATE { w__72 with ALLINT := (Complement.complement
          (_get_SCTLRType_SPINTMASK w__73)) })
  else (pure (()))
  let w__74 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__74 with D := (Sail.BitVec.extractLsb 0b1111#4 3 3) }
  let w__75 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__75 with A := (Sail.BitVec.extractLsb 0b1111#4 2 2) }
  let w__76 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__76 with I := (Sail.BitVec.extractLsb 0b1111#4 1 1) }
  let w__77 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__77 with F := (Sail.BitVec.extractLsb 0b1111#4 0 0) }
  let w__78 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__78 with IL := 0#1 }
  if (from_32 : Bool)
  then
    (do
      let w__79 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__79 with IT := 0b00000000#8 }
      let w__80 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__80 with T := 0#1 })
  else (pure (()))
  let w__89 ← panCond
  if (w__89 : Bool)
  then
    (do
      let w__90 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__90 with PAN := 1#1 })
  else (pure (()))
  let w__91 ← (( do (HaveUAOExt ()) ) : SailM Bool )
  if (w__91 : Bool)
  then
    (do
      let w__92 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__92 with UAO := 0#1 })
  else (pure (()))
  let w__93 ← (( do (HaveBTIExt ()) ) : SailM Bool )
  if (w__93 : Bool)
  then
    (do
      let w__94 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__94 with BTYPE := 0b00#2 }
      writeReg BTypeNext 0b00#2)
  else (pure (()))
  let w__95 ← (( do (HaveSSBSExt ()) ) : SailM Bool )
  if (w__95 : Bool)
  then
    (do
      let w__96 ← (( do readReg PSTATE ) : SailM ProcState )
      let w__97 ← (( do (SCTLR_read__1 ()) ) : SailM (BitVec 64) )
      writeReg PSTATE { w__96 with SSBS := (_get_SCTLRType_DSSBS w__97) })
  else (pure (()))
  let w__98 ← (( do (HaveMTEExt ()) ) : SailM Bool )
  if (w__98 : Bool)
  then
    (do
      let w__99 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__99 with TCO := 1#1 })
  else (pure (()))
  let branch_conditional : Bool := false
  let w__100 ← (( do (VBAR_read__1 ()) ) : SailM (BitVec 64) )
  (BranchTo ((Sail.BitVec.extractLsb w__100 63 11) +++ (integer_subrange vect_offset 10 0))
    BranchType_EXCEPTION branch_conditional)

noncomputable def p5A : SailM Unit := do
  let w__68 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__68 with SS := 0#1 }

noncomputable def p5N (w__71 : Bool) : SailM Unit := do
  if (w__71 : Bool)
  then
    (do
      let w__72 ← (( do readReg PSTATE ) : SailM ProcState )
      let w__73 ← (( do (SCTLR_read__1 ()) ) : SailM (BitVec 64) )
      writeReg PSTATE { w__72 with ALLINT := (Complement.complement
          (_get_SCTLRType_SPINTMASK w__73)) })
  else (pure (()))

noncomputable def p5M (from_32 : Bool) : SailM Unit := do
  let w__74 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__74 with D := (Sail.BitVec.extractLsb 0b1111#4 3 3) }
  let w__75 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__75 with A := (Sail.BitVec.extractLsb 0b1111#4 2 2) }
  let w__76 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__76 with I := (Sail.BitVec.extractLsb 0b1111#4 1 1) }
  let w__77 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__77 with F := (Sail.BitVec.extractLsb 0b1111#4 0 0) }
  let w__78 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__78 with IL := 0#1 }
  if (from_32 : Bool)
  then
    (do
      let w__79 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__79 with IT := 0b00000000#8 }
      let w__80 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__80 with T := 0#1 })
  else (pure (()))

noncomputable def p5P (w__89 : Bool) : SailM Unit := do
  if (w__89 : Bool)
  then
    (do
      let w__90 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__90 with PAN := 1#1 })
  else (pure (()))

noncomputable def p5R (target_el : BitVec 2) (except : ExceptionRecord) (preferred_exception_return : BitVec 64) (vect_offset_in : Int) (sync_errors : Bool) (from_32 : Bool) (vect_offset : Int) (spsr : BitVec 64) : SailM Unit := do
  let w__91 ← (( do (HaveUAOExt ()) ) : SailM Bool )
  if (w__91 : Bool)
  then
    (do
      let w__92 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__92 with UAO := 0#1 })
  else (pure (()))
  let w__93 ← (( do (HaveBTIExt ()) ) : SailM Bool )
  if (w__93 : Bool)
  then
    (do
      let w__94 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__94 with BTYPE := 0b00#2 }
      writeReg BTypeNext 0b00#2)
  else (pure (()))
  let w__95 ← (( do (HaveSSBSExt ()) ) : SailM Bool )
  if (w__95 : Bool)
  then
    (do
      let w__96 ← (( do readReg PSTATE ) : SailM ProcState )
      let w__97 ← (( do (SCTLR_read__1 ()) ) : SailM (BitVec 64) )
      writeReg PSTATE { w__96 with SSBS := (_get_SCTLRType_DSSBS w__97) })
  else (pure (()))
  let w__98 ← (( do (HaveMTEExt ()) ) : SailM Bool )
  if (w__98 : Bool)
  then
    (do
      let w__99 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__99 with TCO := 1#1 })
  else (pure (()))
  let branch_conditional : Bool := false
  let w__100 ← (( do (VBAR_read__1 ()) ) : SailM (BitVec 64) )
  (BranchTo ((Sail.BitVec.extractLsb w__100 63 11) +++ (integer_subrange vect_offset 10 0))
    BranchType_EXCEPTION branch_conditional)

end

end IsaWitness.Std.Exception
