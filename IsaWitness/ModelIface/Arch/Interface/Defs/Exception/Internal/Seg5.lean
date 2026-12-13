/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Exception.Internal.Seg5` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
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
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedVariables false
/-- Literal suffix of `AArch64_TakeException`, from `SynchronizeContext` to `EndOfInstruction`. -/
noncomputable def head5 (target_el : BitVec 2) (except : ExceptionRecord)
    (preferred_exception_return : BitVec 64) (vect_offset_in : Int) (sync_errors : Bool) (from_32 :
    Bool) (vect_offset : Int) (spsr : BitVec 64) : SailM Unit := do
  let w__59 ← (( do (HaveGCS ()) ) : SailM Bool )
  if (w__59 : Bool)
  then
    (do
      let w__60 ← (( do readReg PSTATE ) : SailM ProcState )
      if ((w__60.EL == target_el) : Bool)
      then
        (do
          let w__61 ← (( do (GetCurrentEXLOCKEN ()) ) : SailM Bool )
          if (w__61 : Bool)
          then
            (do
              let w__62 ← (( do readReg PSTATE ) : SailM ProcState )
              writeReg PSTATE { w__62 with EXLOCK := 1#1 })
          else
            (do
              let w__63 ← (( do readReg PSTATE ) : SailM ProcState )
              writeReg PSTATE { w__63 with EXLOCK := 0#1 }))
      else
        (do
          let w__64 ← (( do readReg PSTATE ) : SailM ProcState )
          writeReg PSTATE { w__64 with EXLOCK := 0#1 }))
  else (pure (()))
  let w__65 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__65 with EL := target_el }
  let w__66 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__66 with nRW := 0#1 }
  let w__67 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__67 with SP := 1#1 }
  (SPSR_set (N := 64) spsr)
  (ELR_set__1 preferred_exception_return)

noncomputable def post5 (target_el : BitVec 2) (except : ExceptionRecord)
    (preferred_exception_return : BitVec 64) (vect_offset_in : Int) (sync_errors : Bool) (from_32 :
    Bool) (vect_offset : Int) (spsr : BitVec 64) : SailM Unit := do
  let w__68 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__68 with SS := 0#1 }
  let w__71 ← (( do
    if ((← do
         (HaveFeatNMI ())) : Bool)
    then
      (do
        let w__70 ← (( do (ELUsingAArch32 target_el) ) : SailM Bool )
        (pure (((! w__70) : Bool))))
    else (pure false) ) : SailM Bool )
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
  let w__89 ← (( do
    if ((← do
         if ((← do
              (HavePANExt ())) : Bool)
         then
           (do
             if ((← do
                  let w__82 ← (( do readReg PSTATE ) : SailM ProcState )
                  (pure (((w__82.EL == EL1) : Bool)))) : Bool)
             then (pure true)
             else
               (do
                 if ((← do
                      let w__83 ← (( do readReg PSTATE ) : SailM ProcState )
                      (pure (((w__83.EL == EL2) : Bool)))) : Bool)
                 then
                   (do
                     (ELIsInHost EL0))
                 else (pure false)))
         else (pure false)) : Bool)
    then
      (do
        let w__88 ← (( do (SCTLR_read__1 ()) ) : SailM (BitVec 64) )
        (pure ((((_get_SCTLRType_SPAN w__88) == 0#1) : Bool))))
    else (pure false) ) : SailM Bool )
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

end IsaWitness.Std.Exception
