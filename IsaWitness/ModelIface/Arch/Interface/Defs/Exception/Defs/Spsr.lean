/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Exception.Defs.Spsr` that ArchFacts
statements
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
/-- Literal suffix of `AArch64_TakeException`, from `SynchronizeContext` to `EndOfInstruction`. -/
noncomputable def spsrBlock (target_el : BitVec 2) (except : ExceptionRecord) : SailM (BitVec 64) :=
    do
  let spsr ← (( do (GetPSRFromPSTATE AArch64_NonDebugState 64) ) : SailM (BitVec 64) )
  let w__36 ← (( do
    if ((← do
         (pure ((← do
               let w__33 ← (( do readReg PSTATE ) : SailM ProcState )
               (pure (((w__33.EL == EL1) : Bool)))) && ((target_el == EL1) : Bool)))) : Bool)
    then
      (do
        (EL2Enabled ()))
    else (pure false) ) : SailM Bool )
  let spsr ← (( do
    if (w__36 : Bool)
    then
      (do
        let w__45 ← (( do
          if ((← do
               (HaveNV2Ext ())) : Bool)
          then
            (do
              if ((← do
                   let w__38 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                   let w__39 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                   let w__40 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                   (pure (((((_get_HCR_EL2_Type_NV w__38) +++ ((_get_HCR_EL2_Type_NV1 w__39) +++
                       (_get_HCR_EL2_Type_NV2
                             w__40))) == 0b100#3) : Bool)))) : Bool)
              then (pure true)
              else
                (do
                  let w__41 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                  let w__42 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                  let w__43 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                  (pure (((((_get_HCR_EL2_Type_NV w__41) +++ ((_get_HCR_EL2_Type_NV1 w__42) +++
                      (_get_HCR_EL2_Type_NV2
                            w__43))) == 0b111#3) : Bool)))))
          else (pure false) ) : SailM Bool )
        if (w__45 : Bool)
        then
          (let spsr : (BitVec 64) := (Sail.BitVec.updateSubrange spsr 3 2 0b10#2)
          (pure (spsr)))
        else
          (do
            let w__49 ← (( do
              if ((← do
                   (HaveNVExt ())) : Bool)
              then
                (do
                  let w__47 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                  let w__48 ← (( do readReg HCR_EL2 ) : SailM (BitVec 64) )
                  (pure (((((_get_HCR_EL2_Type_NV w__47) +++ (_get_HCR_EL2_Type_NV1 w__48)) ==
                      0b10#2) : Bool))))
              else (pure false) ) : SailM Bool )
            let spsr : (BitVec 64) :=
              if (w__49 : Bool)
              then (Sail.BitVec.updateSubrange spsr 3 2 0b10#2)
              else spsr
            (pure (spsr))))
    else (pure (spsr)) ) : SailM (BitVec 64) )
  let w__52 ← (( do
    if ((← do
         (HaveBTIExt ())) : Bool)
    then
      (do
        let w__51 ← (( do (UsingAArch32 ()) ) : SailM Bool )
        (pure (((! w__51) : Bool))))
    else (pure false) ) : SailM Bool )
  let spsr ← (( do
    if (w__52 : Bool)
    then
      (do
        let zero_btype ← (( do (undefined_bool_at (← occLabel 720) ()) ) : SailM Bool )
        let zero_btype ← (( do
          if (((BEq.beq except.exceptype Exception_SError) || ((BEq.beq except.exceptype
                   Exception_IRQ) || ((BEq.beq except.exceptype Exception_FIQ) || ((BEq.beq
                       except.exceptype Exception_SoftwareStep) || ((BEq.beq except.exceptype
                         Exception_PCAlignment) || ((BEq.beq except.exceptype
                           Exception_InstructionAbort) || ((BEq.beq except.exceptype
                             Exception_Breakpoint) || ((BEq.beq except.exceptype
                               Exception_VectorCatch) || ((BEq.beq except.exceptype
                                 Exception_SoftwareBreakpoint) || ((BEq.beq except.exceptype
                                   Exception_IllegalState) || (BEq.beq except.exceptype
                                   Exception_BranchTarget))))))))))) : Bool)
          then (pure (false))
          else
            (do
              (ConstrainUnpredictableBool Unpredictable_ZEROBTYPE)) ) : SailM Bool )
        let spsr : (BitVec 64) :=
          if (zero_btype : Bool)
          then (Sail.BitVec.updateSubrange spsr 11 10 0b00#2)
          else spsr
        (pure (spsr)))
    else (pure (spsr)) ) : SailM (BitVec 64) )
  (pure spsr)

end IsaWitness.Std.Exception
