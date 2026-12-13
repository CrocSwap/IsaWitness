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

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Exception.Defs.CatchSplit` that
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
set_option maxHeartbeats 400000
set_option linter.unusedVariables false
noncomputable def catchPre : SailM (SecurityState × Bool) := do
  let ctrl ← (( do (undefined_bitvector_at (← occLabel 701) 2) ) : SailM (BitVec 2) )
  let exception_exit ← (( do (undefined_bool_at (← occLabel 702) ()) ) : SailM Bool )
  let increment_name ← (( do (undefined_int_at (← occLabel 703) ()) ) : SailM Int )
  let w__0 ← (( do readReg PSTATE ) : SailM ProcState )
  let ss ← (( do (SecurityStateAtEL w__0.EL) ) : SailM SecurityState )
  let w__1 ← (( do (HaltingAllowed ()) ) : SailM Bool )
  (pure (ss, w__1))

noncomputable def catchRest (exception_entry : Bool) (ss : SecurityState) (w__1 : Bool) : SailM Unit
    := do
  let base : Int := 0
  let base : Int :=
    match ss with
    | .SS_Secure => 0
    | .SS_NonSecure => 4
    | .SS_Realm => 16
    | .SS_Root => 0
  let base : Int := base
  if (w__1 : Bool)
  then
    (do
      let halt ← (( do (undefined_bool_at (← occLabel 704) ()) ) : SailM Bool )
      let w__2 ← (( do (HaveExtendedECDebugEvents ()) ) : SailM Bool )
      let halt ← (( do
        if (w__2 : Bool)
        then
          (do
            let exception_exit : Bool := (! exception_entry)
            let increment_name : Int :=
              if ((BEq.beq ss SS_Realm) : Bool)
              then 4
              else 8
            let w__3 ← (( do (EDECCR_read ()) ) : SailM (BitVec 32) )
            let w__4 ← (( do readReg PSTATE ) : SailM ProcState )
            let w__5 ← (( do (EDECCR_read ()) ) : SailM (BitVec 32) )
            let w__6 ← (( do readReg PSTATE ) : SailM ProcState )
            let ctrl : (BitVec 2) :=
              ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w__3
                    (Sail.Int.toNatChecked ((((BitVec.toNat w__4.EL) +i base) +i
                        increment_name))))])) +++ (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                    w__5 (Sail.Int.toNatChecked (((BitVec.toNat w__6.EL) +i base))))])))
            let halt : Bool :=
              match ctrl with
              | 0b00 => false
              | 0b01 => true
              | 0b10 => (exception_exit == true)
              | _ => (exception_entry == true)
            (pure (halt)))
        else
          (do
            let w__7 ← (( do (EDECCR_read ()) ) : SailM (BitVec 32) )
            let w__8 ← (( do readReg PSTATE ) : SailM ProcState )
            let halt :=
              (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access w__7
                    (Sail.Int.toNatChecked (((BitVec.toNat w__8.EL) +i base))))])) == 1#1) : Bool)
            (pure (halt))) ) : SailM Bool )
      if (halt : Bool)
      then
        (do
          let w__10 ← (( do
            (pure ((← do
                  (Havev8p8Debug ())) && (exception_entry : Bool))) ) : SailM Bool )
          if (w__10 : Bool)
          then
            (do
              let w__11 ← (( do readReg EDESR ) : SailM (BitVec 32) )
              writeReg EDESR (Sail.BitVec.updateSubrange w__11 3 3 1#1))
          else
            (do
              (Halt DebugHalt_ExceptionCatch)))
      else (pure (())))
  else (pure (()))

end IsaWitness.Std.Exception
