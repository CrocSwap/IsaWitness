/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Seg
import IsaWitness.ModelIface.Arch.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Exception.Internal.Tail

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Literal suffixes of `takeTail`, each taking its live variables, and the definitional unfolding
of each segment
into its statements followed by the next segment. -/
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

theorem takeTail_unfold (target_el : BitVec 2) (except : ExceptionRecord)
    (preferred_exception_return : BitVec 64) (vect_offset_in : Int) (sync_errors : Bool)  :
    takeTail target_el except preferred_exception_return vect_offset_in sync_errors  = (do
  let _ : Unit := (SynchronizeContext ())
  let from_32 ← (( do (UsingAArch32 ()) ) : SailM Bool )
  if (from_32 : Bool)
  then
    (do
      (AArch64_MaybeZeroRegisterUppers ()))
  else (pure (()))
  let w__21 ← (( do
    if ((← if (from_32 : Bool)
         then
           (do
             (HaveSME ()))
         else (pure false)) : Bool)
    then
      (do
        let w__20 ← (( do readReg PSTATE ) : SailM ProcState )
        (pure (((w__20.SM == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__21 : Bool)
  then
    (do
      (ResetSVEState ()))
  else
    (do
      (MaybeZeroSVEUppers target_el))
  (seg2 target_el except preferred_exception_return vect_offset_in sync_errors from_32)) := rfl

theorem seg2_unfold (target_el : BitVec 2) (except : ExceptionRecord) (preferred_exception_return :
    BitVec 64) (vect_offset_in : Int) (sync_errors : Bool) (from_32 : Bool) :
    seg2 target_el except preferred_exception_return vect_offset_in sync_errors from_32 = (do
  let vect_offset : Int := vect_offset_in
  let w__22 ← (( do readReg PSTATE ) : SailM ProcState )
  let vect_offset ← (( do
    if (((BitVec.toNat target_el) >b (BitVec.toNat w__22.EL)) : Bool)
    then
      (do
        let lower_32 ← (( do (undefined_bool_at (← occLabel 719) ()) ) : SailM Bool )
        let lower_32 ← (( do
          if ((target_el == EL3) : Bool)
          then
            (do
              let w__23 ← (( do (EL2Enabled ()) ) : SailM Bool )
              if (w__23 : Bool)
              then
                (do
                  (ELUsingAArch32 EL2))
              else
                (do
                  (ELUsingAArch32 EL1)))
          else
            (do
              let w__29 ← (( do
                (pure ((← do
                      if ((← do
                           (IsInHost ())) : Bool)
                      then
                        (do
                          let w__27 ← (( do readReg PSTATE ) : SailM ProcState )
                          (pure (((w__27.EL == EL0) : Bool))))
                      else (pure false)) && ((target_el == EL2) : Bool))) ) : SailM Bool )
              if (w__29 : Bool)
              then
                (do
                  (ELUsingAArch32 EL0))
              else
                (do
                  (ELUsingAArch32 (BitVec.subInt target_el 1)))) ) : SailM Bool )
        let vect_offset : Int :=
          (vect_offset +i (if (lower_32 : Bool)
            then (BitVec.toNat 0x600#12)
            else (BitVec.toNat 0x400#12)))
        (pure (vect_offset)))
    else
      (do
        let w__32 ← (( do readReg PSTATE ) : SailM ProcState )
        let vect_offset : Int :=
          if ((w__32.SP == 1#1) : Bool)
          then (vect_offset +i (BitVec.toNat 0x200#12))
          else vect_offset
        (pure (vect_offset))) ) : SailM Int )
  let vect_offset : Int := vect_offset
  (seg3 target_el except preferred_exception_return vect_offset_in sync_errors from_32 vect_offset))
      := rfl

theorem seg3_unfold (target_el : BitVec 2) (except : ExceptionRecord) (preferred_exception_return :
    BitVec 64) (vect_offset_in : Int) (sync_errors : Bool) (from_32 : Bool) (vect_offset : Int) :
    seg3 target_el except preferred_exception_return vect_offset_in sync_errors from_32 vect_offset
        = (do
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
      spsr)) := rfl

theorem seg4_unfold (target_el : BitVec 2) (except : ExceptionRecord) (preferred_exception_return :
    BitVec 64) (vect_offset_in : Int) (sync_errors : Bool) (from_32 : Bool) (vect_offset : Int)
    (spsr : BitVec 64) :
    seg4 target_el except preferred_exception_return vect_offset_in sync_errors from_32 vect_offset
        spsr = (do
  if ((! ((BEq.beq except.exceptype Exception_IRQ) || (BEq.beq except.exceptype Exception_FIQ))) :
      Bool)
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
  (seg5 target_el except preferred_exception_return vect_offset_in sync_errors from_32 vect_offset
      spsr)) := rfl

theorem seg5_unfold (target_el : BitVec 2) (except : ExceptionRecord) (preferred_exception_return :
    BitVec 64) (vect_offset_in : Int) (sync_errors : Bool) (from_32 : Bool) (vect_offset : Int)
    (spsr : BitVec 64) :
    seg5 target_el except preferred_exception_return vect_offset_in sync_errors from_32 vect_offset
        spsr = (do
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
  (seg6 target_el except preferred_exception_return vect_offset_in sync_errors vect_offset)) := rfl

end
end IsaWitness.Std.Exception
