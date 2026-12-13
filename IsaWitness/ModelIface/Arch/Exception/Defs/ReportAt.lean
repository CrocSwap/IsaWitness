module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Seg4Split

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.ReportAt` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.ReportAt`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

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

noncomputable def esrSetAt1 (v : BitVec 64) : SailM Unit := writeReg Register.ESR_EL1
    (Mk_ESR_EL1_Type v)
noncomputable def farSetAt1 (v : BitVec 64) : SailM Unit := writeReg Register.FAR_EL1 v

noncomputable def reportAt1 (except : ExceptionRecord) : SailM Unit := do
  let ec ← (( do (undefined_int_at (← occLabel 680) ()) ) : SailM Int )
  let il ← (( do (undefined_bitvector_at (← occLabel 681) 1) ) : SailM (BitVec 1) )
  let exceptype : Exception := except.exceptype
  let w__0 ← (( do (AArch64_ExceptionClass exceptype (1#2)) ) : SailM (Int × (BitVec 1)) )
  let (tup__0, tup__1) := (w__0 : (Int × (BitVec 1)))
  let ec : Int := tup__0
  let il : (BitVec 1) := tup__1
  let ec : Int := ec
  let iss : (BitVec 25) := except.syndrome
  let iss2 : (BitVec 24) := except.syndrome2
  let il : (BitVec 1) :=
    if ((((ec == (BitVec.toNat 0x24#8)) || ((ec == (BitVec.toNat 0x25#8)) : Bool)) &&
        ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
               iss 24)])) == 0#1)) : Bool)
    then 1#1
    else il
  let il := il
  (esrSetAt1
    (Mk_ESRType (((((Zeros (n := 8)) +++ iss2) +++ (integer_subrange ec 5 0)) +++ il) +++ iss)))
  if (((BEq.beq exceptype Exception_InstructionAbort) || ((BEq.beq exceptype Exception_PCAlignment)
      || ((BEq.beq
             exceptype Exception_DataAbort) || ((BEq.beq exceptype Exception_NV2DataAbort) ||
                 ((BEq.beq
                 exceptype Exception_NV2Watchpoint) || ((BEq.beq exceptype Exception_GPC) ||
                     (BEq.beq
                   exceptype Exception_Watchpoint))))))) : Bool)
  then
    (do
      (farSetAt1 except.vaddress))
  else
    (do
      let w__1 ← (( do (__UNKNOWN_bits 64) ) : SailM (BitVec 64) )
      (farSetAt1 w__1))
  if (except.ipavalid : Bool)
  then
    (do
      let w__2 ← (( do readReg HPFAR_EL2 ) : SailM (BitVec 64) )
      writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange w__2 47 4
        (Sail.BitVec.extractLsb except.ipaddress 55 12))
      let w__5 ← (( do
        if ((← do
             (IsSecureEL2Enabled ())) : Bool)
        then
          (do
            let w__4 ← (( do (CurrentSecurityState ()) ) : SailM SecurityState )
            (pure (((BEq.beq w__4 SS_Secure) : Bool))))
        else (pure false) ) : SailM Bool )
      if (w__5 : Bool)
      then
        (do
          let w__6 ← (( do readReg HPFAR_EL2 ) : SailM (BitVec 64) )
          writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange w__6 63 63 except.NS))
      else
        (do
          let w__7 ← (( do readReg HPFAR_EL2 ) : SailM (BitVec 64) )
          writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange w__7 63 63 0#1)))
  else
    (do
      if (((1#2) == EL2) : Bool)
      then
        (do
          let w__8 ← (( do readReg HPFAR_EL2 ) : SailM (BitVec 64) )
          let w__9 ← (( do (__UNKNOWN_bits 44) ) : SailM (BitVec 44) )
          writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange w__8 47 4 w__9))
      else (pure (())))
  if (except.pavalid : Bool)
  then
    (do
      let faultaddr : (BitVec 64) := (Sail.BitVec.zeroExtend except.paddress.address 64)
      let w__10 ← (( do (HaveRME ()) ) : SailM Bool )
      let faultaddr : (BitVec 64) :=
        if (w__10 : Bool)
        then
          (let faultaddr : (BitVec 64) :=
            match except.paddress.paspace with
            | .PAS_Secure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b00#2)
            | .PAS_NonSecure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b10#2)
            | .PAS_Root => (Sail.BitVec.updateSubrange faultaddr 63 62 0b01#2)
            | .PAS_Realm => (Sail.BitVec.updateSubrange faultaddr 63 62 0b11#2)
          if ((BEq.beq exceptype Exception_GPC) : Bool)
          then (Sail.BitVec.updateSubrange faultaddr 11 0 (Zeros (n := 12)))
          else faultaddr)
        else
          (BitVec.update faultaddr 63
            (Bit
              (if ((BEq.beq except.paddress.paspace PAS_NonSecure) : Bool)
              then 1#1
              else 0#1)))
      (PFAR_set (1#2) faultaddr))
  else
    (do
      let w__14 ← (( do
        if ((← do
             (HavePFAR ())) : Bool)
        then (pure true)
        else
          (do
            (pure ((← do
                  (HaveRME ())) && (((1#2) == EL3) : Bool)))) ) : SailM Bool )
      if (w__14 : Bool)
      then
        (do
          let w__15 ← (( do (__UNKNOWN_bits 64) ) : SailM (BitVec 64) )
          (PFAR_set (1#2) w__15))
      else (pure (())))

noncomputable def esrSetAt2 (v : BitVec 64) : SailM Unit := writeReg Register.ESR_EL2
    (Mk_ESR_EL2_Type v)
noncomputable def farSetAt2 (v : BitVec 64) : SailM Unit := writeReg Register.FAR_EL2 v

noncomputable def reportAt2 (except : ExceptionRecord) : SailM Unit := do
  let ec ← (( do (undefined_int_at (← occLabel 680) ()) ) : SailM Int )
  let il ← (( do (undefined_bitvector_at (← occLabel 681) 1) ) : SailM (BitVec 1) )
  let exceptype : Exception := except.exceptype
  let w__0 ← (( do (AArch64_ExceptionClass exceptype (2#2)) ) : SailM (Int × (BitVec 1)) )
  let (tup__0, tup__1) := (w__0 : (Int × (BitVec 1)))
  let ec : Int := tup__0
  let il : (BitVec 1) := tup__1
  let ec : Int := ec
  let iss : (BitVec 25) := except.syndrome
  let iss2 : (BitVec 24) := except.syndrome2
  let il : (BitVec 1) :=
    if ((((ec == (BitVec.toNat 0x24#8)) || ((ec == (BitVec.toNat 0x25#8)) : Bool)) &&
        ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
               iss 24)])) == 0#1)) : Bool)
    then 1#1
    else il
  let il := il
  (esrSetAt2
    (Mk_ESRType (((((Zeros (n := 8)) +++ iss2) +++ (integer_subrange ec 5 0)) +++ il) +++ iss)))
  if (((BEq.beq exceptype Exception_InstructionAbort) || ((BEq.beq exceptype Exception_PCAlignment)
      || ((BEq.beq
             exceptype Exception_DataAbort) || ((BEq.beq exceptype Exception_NV2DataAbort) ||
                 ((BEq.beq
                 exceptype Exception_NV2Watchpoint) || ((BEq.beq exceptype Exception_GPC) ||
                     (BEq.beq
                   exceptype Exception_Watchpoint))))))) : Bool)
  then
    (do
      (farSetAt2 except.vaddress))
  else
    (do
      let w__1 ← (( do (__UNKNOWN_bits 64) ) : SailM (BitVec 64) )
      (farSetAt2 w__1))
  if (except.ipavalid : Bool)
  then
    (do
      let w__2 ← (( do readReg HPFAR_EL2 ) : SailM (BitVec 64) )
      writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange w__2 47 4
        (Sail.BitVec.extractLsb except.ipaddress 55 12))
      let w__5 ← (( do
        if ((← do
             (IsSecureEL2Enabled ())) : Bool)
        then
          (do
            let w__4 ← (( do (CurrentSecurityState ()) ) : SailM SecurityState )
            (pure (((BEq.beq w__4 SS_Secure) : Bool))))
        else (pure false) ) : SailM Bool )
      if (w__5 : Bool)
      then
        (do
          let w__6 ← (( do readReg HPFAR_EL2 ) : SailM (BitVec 64) )
          writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange w__6 63 63 except.NS))
      else
        (do
          let w__7 ← (( do readReg HPFAR_EL2 ) : SailM (BitVec 64) )
          writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange w__7 63 63 0#1)))
  else
    (do
      if (((2#2) == EL2) : Bool)
      then
        (do
          let w__8 ← (( do readReg HPFAR_EL2 ) : SailM (BitVec 64) )
          let w__9 ← (( do (__UNKNOWN_bits 44) ) : SailM (BitVec 44) )
          writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange w__8 47 4 w__9))
      else (pure (())))
  if (except.pavalid : Bool)
  then
    (do
      let faultaddr : (BitVec 64) := (Sail.BitVec.zeroExtend except.paddress.address 64)
      let w__10 ← (( do (HaveRME ()) ) : SailM Bool )
      let faultaddr : (BitVec 64) :=
        if (w__10 : Bool)
        then
          (let faultaddr : (BitVec 64) :=
            match except.paddress.paspace with
            | .PAS_Secure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b00#2)
            | .PAS_NonSecure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b10#2)
            | .PAS_Root => (Sail.BitVec.updateSubrange faultaddr 63 62 0b01#2)
            | .PAS_Realm => (Sail.BitVec.updateSubrange faultaddr 63 62 0b11#2)
          if ((BEq.beq exceptype Exception_GPC) : Bool)
          then (Sail.BitVec.updateSubrange faultaddr 11 0 (Zeros (n := 12)))
          else faultaddr)
        else
          (BitVec.update faultaddr 63
            (Bit
              (if ((BEq.beq except.paddress.paspace PAS_NonSecure) : Bool)
              then 1#1
              else 0#1)))
      (PFAR_set (2#2) faultaddr))
  else
    (do
      let w__14 ← (( do
        if ((← do
             (HavePFAR ())) : Bool)
        then (pure true)
        else
          (do
            (pure ((← do
                  (HaveRME ())) && (((2#2) == EL3) : Bool)))) ) : SailM Bool )
      if (w__14 : Bool)
      then
        (do
          let w__15 ← (( do (__UNKNOWN_bits 64) ) : SailM (BitVec 64) )
          (PFAR_set (2#2) w__15))
      else (pure (())))

noncomputable def esrSetAt3 (v : BitVec 64) : SailM Unit := writeReg Register.ESR_EL3
    (Mk_ESR_EL3_Type v)
noncomputable def farSetAt3 (v : BitVec 64) : SailM Unit := writeReg Register.FAR_EL3 v

noncomputable def reportAt3 (except : ExceptionRecord) : SailM Unit := do
  let ec ← (( do (undefined_int_at (← occLabel 680) ()) ) : SailM Int )
  let il ← (( do (undefined_bitvector_at (← occLabel 681) 1) ) : SailM (BitVec 1) )
  let exceptype : Exception := except.exceptype
  let w__0 ← (( do (AArch64_ExceptionClass exceptype (3#2)) ) : SailM (Int × (BitVec 1)) )
  let (tup__0, tup__1) := (w__0 : (Int × (BitVec 1)))
  let ec : Int := tup__0
  let il : (BitVec 1) := tup__1
  let ec : Int := ec
  let iss : (BitVec 25) := except.syndrome
  let iss2 : (BitVec 24) := except.syndrome2
  let il : (BitVec 1) :=
    if ((((ec == (BitVec.toNat 0x24#8)) || ((ec == (BitVec.toNat 0x25#8)) : Bool)) &&
        ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
               iss 24)])) == 0#1)) : Bool)
    then 1#1
    else il
  let il := il
  (esrSetAt3
    (Mk_ESRType (((((Zeros (n := 8)) +++ iss2) +++ (integer_subrange ec 5 0)) +++ il) +++ iss)))
  if (((BEq.beq exceptype Exception_InstructionAbort) || ((BEq.beq exceptype Exception_PCAlignment)
      || ((BEq.beq
             exceptype Exception_DataAbort) || ((BEq.beq exceptype Exception_NV2DataAbort) ||
                 ((BEq.beq
                 exceptype Exception_NV2Watchpoint) || ((BEq.beq exceptype Exception_GPC) ||
                     (BEq.beq
                   exceptype Exception_Watchpoint))))))) : Bool)
  then
    (do
      (farSetAt3 except.vaddress))
  else
    (do
      let w__1 ← (( do (__UNKNOWN_bits 64) ) : SailM (BitVec 64) )
      (farSetAt3 w__1))
  if (except.ipavalid : Bool)
  then
    (do
      let w__2 ← (( do readReg HPFAR_EL2 ) : SailM (BitVec 64) )
      writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange w__2 47 4
        (Sail.BitVec.extractLsb except.ipaddress 55 12))
      let w__5 ← (( do
        if ((← do
             (IsSecureEL2Enabled ())) : Bool)
        then
          (do
            let w__4 ← (( do (CurrentSecurityState ()) ) : SailM SecurityState )
            (pure (((BEq.beq w__4 SS_Secure) : Bool))))
        else (pure false) ) : SailM Bool )
      if (w__5 : Bool)
      then
        (do
          let w__6 ← (( do readReg HPFAR_EL2 ) : SailM (BitVec 64) )
          writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange w__6 63 63 except.NS))
      else
        (do
          let w__7 ← (( do readReg HPFAR_EL2 ) : SailM (BitVec 64) )
          writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange w__7 63 63 0#1)))
  else
    (do
      if (((3#2) == EL2) : Bool)
      then
        (do
          let w__8 ← (( do readReg HPFAR_EL2 ) : SailM (BitVec 64) )
          let w__9 ← (( do (__UNKNOWN_bits 44) ) : SailM (BitVec 44) )
          writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange w__8 47 4 w__9))
      else (pure (())))
  if (except.pavalid : Bool)
  then
    (do
      let faultaddr : (BitVec 64) := (Sail.BitVec.zeroExtend except.paddress.address 64)
      let w__10 ← (( do (HaveRME ()) ) : SailM Bool )
      let faultaddr : (BitVec 64) :=
        if (w__10 : Bool)
        then
          (let faultaddr : (BitVec 64) :=
            match except.paddress.paspace with
            | .PAS_Secure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b00#2)
            | .PAS_NonSecure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b10#2)
            | .PAS_Root => (Sail.BitVec.updateSubrange faultaddr 63 62 0b01#2)
            | .PAS_Realm => (Sail.BitVec.updateSubrange faultaddr 63 62 0b11#2)
          if ((BEq.beq exceptype Exception_GPC) : Bool)
          then (Sail.BitVec.updateSubrange faultaddr 11 0 (Zeros (n := 12)))
          else faultaddr)
        else
          (BitVec.update faultaddr 63
            (Bit
              (if ((BEq.beq except.paddress.paspace PAS_NonSecure) : Bool)
              then 1#1
              else 0#1)))
      (PFAR_set (3#2) faultaddr))
  else
    (do
      let w__14 ← (( do
        if ((← do
             (HavePFAR ())) : Bool)
        then (pure true)
        else
          (do
            (pure ((← do
                  (HaveRME ())) && (((3#2) == EL3) : Bool)))) ) : SailM Bool )
      if (w__14 : Bool)
      then
        (do
          let w__15 ← (( do (__UNKNOWN_bits 64) ) : SailM (BitVec 64) )
          (PFAR_set (3#2) w__15))
      else (pure (())))

noncomputable def seg4At1 (except : ExceptionRecord) (preferred_exception_return : BitVec 64)
    (vect_offset : Int) :
    SailM Unit := do
  if ((! ((BEq.beq except.exceptype Exception_IRQ) || (BEq.beq except.exceptype Exception_FIQ))) :
      Bool)
  then
    (do
      (reportAt1 except))
  else (pure (()))
  let w__57 ← (( do (HaveBRBExt ()) ) : SailM Bool )
  if (w__57 : Bool)
  then
    (do
      let w__58 ← (( do (VBAR_read (1#2)) ) : SailM (BitVec 64) )
      (BRBEException except preferred_exception_return
        ((Sail.BitVec.extractLsb w__58 63 11) +++ (integer_subrange vect_offset 10 0)) (1#2)
        except.trappedsyscallinst))
  else (pure (()))
  (pure (()))

noncomputable def seg4At2 (except : ExceptionRecord) (preferred_exception_return : BitVec 64)
    (vect_offset : Int) :
    SailM Unit := do
  if ((! ((BEq.beq except.exceptype Exception_IRQ) || (BEq.beq except.exceptype Exception_FIQ))) :
      Bool)
  then
    (do
      (reportAt2 except))
  else (pure (()))
  let w__57 ← (( do (HaveBRBExt ()) ) : SailM Bool )
  if (w__57 : Bool)
  then
    (do
      let w__58 ← (( do (VBAR_read (2#2)) ) : SailM (BitVec 64) )
      (BRBEException except preferred_exception_return
        ((Sail.BitVec.extractLsb w__58 63 11) +++ (integer_subrange vect_offset 10 0)) (2#2)
        except.trappedsyscallinst))
  else (pure (()))
  (pure (()))

noncomputable def seg4At3 (except : ExceptionRecord) (preferred_exception_return : BitVec 64)
    (vect_offset : Int) :
    SailM Unit := do
  if ((! ((BEq.beq except.exceptype Exception_IRQ) || (BEq.beq except.exceptype Exception_FIQ))) :
      Bool)
  then
    (do
      (reportAt3 except))
  else (pure (()))
  let w__57 ← (( do (HaveBRBExt ()) ) : SailM Bool )
  if (w__57 : Bool)
  then
    (do
      let w__58 ← (( do (VBAR_read (3#2)) ) : SailM (BitVec 64) )
      (BRBEException except preferred_exception_return
        ((Sail.BitVec.extractLsb w__58 63 11) +++ (integer_subrange vect_offset 10 0)) (3#2)
        except.trappedsyscallinst))
  else (pure (()))
  (pure (()))

end
end IsaWitness.Std.Exception
