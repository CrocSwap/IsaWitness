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

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Exception.Defs.Vo` that ArchFacts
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
noncomputable def voBlock (target_el : BitVec 2) (vect_offset : Int) : SailM Int := do
  let w__22 ← (( do readReg PSTATE ) : SailM ProcState )
  (( do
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

end IsaWitness.Std.Exception
