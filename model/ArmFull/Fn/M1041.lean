module public import Sail
public import ArmFull.Defs
public import ArmFull.SpecializationV1
public import ArmFull.AbstractReal
public import ArmFull.ArmExtrasFork
public import ArmFull.Fn.M0147
public import ArmFull.Fn.M0201
public import ArmFull.Fn.M0603
public import ArmFull.Fn.M0939
public import ArmFull.Fn.M0940 set_option backward.proofsInPublic true @[expose] public section

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
open Sail.ConcurrencyInterfaceV1

namespace ArmFull

variable {real : Type} [Sail.SailReal real]

open ConcurrencyInterfaceV1

namespace Functions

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

noncomputable def decode_UMLSLL_ZA_ZZV_4x1 (sz : (BitVec 1)) (Zm : (BitVec 4)) (Rv : (BitVec 2)) (Zn : (BitVec 5)) (U : (BitVec 1)) (S : (BitVec 1)) (o1 : (BitVec 1)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let w__2 ← (( do
        if (((sz == 1#1) : Bool) : Bool)
        then
          (do
            let w__1 ← (( do (HaveSMEI16I64 ()) ) : SailM Bool )
            (pure (((! w__1) : Bool))))
        else (pure false) ) : SailM Bool )
      if (w__2 : Bool)
      then
        (do
          (__ArmCertEndOfDecode ())
          sailThrow ((Error_Undefined ())))
      else
        (do
          let esize : Int := (Int.shiftl 32 (BitVec.toNat sz))
          let v : Int := (BitVec.toNat (0b010#3 +++ Rv))
          let n : Int := (BitVec.toNat Zn)
          let m : Int := (BitVec.toNat (0#1 +++ Zm))
          let offset : Int := (BitVec.toNat (o1 +++ 0b00#2))
          let nreg : Nat := 4
          match VL with
          | 128 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_UMLSLL_ZA_ZZV_4x1 128 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | 256 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_UMLSLL_ZA_ZZV_4x1 256 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | 512 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_UMLSLL_ZA_ZZV_4x1 512 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | 1024 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_UMLSLL_ZA_ZZV_4x1 1024 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | 2048 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_UMLSLL_ZA_ZZV_4x1 2048 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | _ => (pure (()))))


noncomputable def decode_SMLALL_ZA_ZZV_4x1 (sz : (BitVec 1)) (Zm : (BitVec 4)) (Rv : (BitVec 2)) (Zn : (BitVec 5)) (U : (BitVec 1)) (S : (BitVec 1)) (o1 : (BitVec 1)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let w__2 ← (( do
        if (((sz == 1#1) : Bool) : Bool)
        then
          (do
            let w__1 ← (( do (HaveSMEI16I64 ()) ) : SailM Bool )
            (pure (((! w__1) : Bool))))
        else (pure false) ) : SailM Bool )
      if (w__2 : Bool)
      then
        (do
          (__ArmCertEndOfDecode ())
          sailThrow ((Error_Undefined ())))
      else
        (do
          let esize : Int := (Int.shiftl 32 (BitVec.toNat sz))
          let v : Int := (BitVec.toNat (0b010#3 +++ Rv))
          let n : Int := (BitVec.toNat Zn)
          let m : Int := (BitVec.toNat (0#1 +++ Zm))
          let offset : Int := (BitVec.toNat (o1 +++ 0b00#2))
          let nreg : Nat := 4
          match VL with
          | 128 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_SMLALL_ZA_ZZV_4x1 128 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | 256 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_SMLALL_ZA_ZZV_4x1 256 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | 512 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_SMLALL_ZA_ZZV_4x1 512 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | 1024 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_SMLALL_ZA_ZZV_4x1 1024 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | 2048 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_SMLALL_ZA_ZZV_4x1 2048 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | _ => (pure (()))))


noncomputable def decode_SMLSLL_ZA_ZZV_4x1 (sz : (BitVec 1)) (Zm : (BitVec 4)) (Rv : (BitVec 2)) (Zn : (BitVec 5)) (U : (BitVec 1)) (S : (BitVec 1)) (o1 : (BitVec 1)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let w__2 ← (( do
        if (((sz == 1#1) : Bool) : Bool)
        then
          (do
            let w__1 ← (( do (HaveSMEI16I64 ()) ) : SailM Bool )
            (pure (((! w__1) : Bool))))
        else (pure false) ) : SailM Bool )
      if (w__2 : Bool)
      then
        (do
          (__ArmCertEndOfDecode ())
          sailThrow ((Error_Undefined ())))
      else
        (do
          let esize : Int := (Int.shiftl 32 (BitVec.toNat sz))
          let v : Int := (BitVec.toNat (0b010#3 +++ Rv))
          let n : Int := (BitVec.toNat Zn)
          let m : Int := (BitVec.toNat (0#1 +++ Zm))
          let offset : Int := (BitVec.toNat (o1 +++ 0b00#2))
          let nreg : Nat := 4
          match VL with
          | 128 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_SMLSLL_ZA_ZZV_4x1 128 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | 256 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_SMLSLL_ZA_ZZV_4x1 256 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | 512 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_SMLSLL_ZA_ZZV_4x1 512 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | 1024 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_SMLSLL_ZA_ZZV_4x1 1024 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | 2048 =>
            (do
              (__ArmCertEndOfDecode ())
              (execute_SMLSLL_ZA_ZZV_4x1 2048 (Sail.Int.toNatChecked (esize))
                (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
                (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
          | _ => (pure (()))))


noncomputable def decode_USMLALL_ZA_ZZV_S4x1 (sz : (BitVec 1)) (Zm : (BitVec 4)) (Rv : (BitVec 2)) (Zn : (BitVec 5)) (U : (BitVec 1)) (S : (BitVec 1)) (o1 : (BitVec 1)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let esize : Nat := 32
      let v : Int := (BitVec.toNat (0b010#3 +++ Rv))
      let n : Int := (BitVec.toNat Zn)
      let m : Int := (BitVec.toNat (0#1 +++ Zm))
      let offset : Int := (BitVec.toNat (o1 +++ 0b00#2))
      let nreg : Nat := 4
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_USMLALL_ZA_ZZV_S4x1 128 esize (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (offset))
            (Sail.Int.toNatChecked (v))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_USMLALL_ZA_ZZV_S4x1 256 esize (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (offset))
            (Sail.Int.toNatChecked (v))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_USMLALL_ZA_ZZV_S4x1 512 esize (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (offset))
            (Sail.Int.toNatChecked (v))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_USMLALL_ZA_ZZV_S4x1 1024 esize (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (offset))
            (Sail.Int.toNatChecked (v))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_USMLALL_ZA_ZZV_S4x1 2048 esize (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (offset))
            (Sail.Int.toNatChecked (v))))
      | _ => (pure (())))


noncomputable def decode_SUMLALL_ZA_ZZV_S4x1 (sz : (BitVec 1)) (Zm : (BitVec 4)) (Rv : (BitVec 2)) (Zn : (BitVec 5)) (U : (BitVec 1)) (S : (BitVec 1)) (o1 : (BitVec 1)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let esize : Nat := 32
      let v : Int := (BitVec.toNat (0b010#3 +++ Rv))
      let n : Int := (BitVec.toNat Zn)
      let m : Int := (BitVec.toNat (0#1 +++ Zm))
      let offset : Int := (BitVec.toNat (o1 +++ 0b00#2))
      let nreg : Nat := 4
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SUMLALL_ZA_ZZV_S4x1 128 esize (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (offset))
            (Sail.Int.toNatChecked (v))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SUMLALL_ZA_ZZV_S4x1 256 esize (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (offset))
            (Sail.Int.toNatChecked (v))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SUMLALL_ZA_ZZV_S4x1 512 esize (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (offset))
            (Sail.Int.toNatChecked (v))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SUMLALL_ZA_ZZV_S4x1 1024 esize (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (offset))
            (Sail.Int.toNatChecked (v))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SUMLALL_ZA_ZZV_S4x1 2048 esize (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (offset))
            (Sail.Int.toNatChecked (v))))
      | _ => (pure (())))


noncomputable def decode_UMLALL_ZA_ZZi_S (Zm : (BitVec 4)) (i4h : (BitVec 1)) (Rv : (BitVec 2)) (i4l : (BitVec 3)) (Zn : (BitVec 5)) (U : (BitVec 1)) (S : (BitVec 1)) (off2 : (BitVec 2)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let esize : Nat := 32
      let v : Int := (BitVec.toNat (0b010#3 +++ Rv))
      let n : Int := (BitVec.toNat Zn)
      let m : Int := (BitVec.toNat (0#1 +++ Zm))
      let offset : Int := (BitVec.toNat (off2 +++ 0b00#2))
      let index : Int := (BitVec.toNat (i4h +++ i4l))
      let nreg : Nat := 1
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLALL_ZA_ZZi_S 128 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLALL_ZA_ZZi_S 256 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLALL_ZA_ZZi_S 512 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLALL_ZA_ZZi_S 1024 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLALL_ZA_ZZi_S 2048 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | _ => (pure (())))


noncomputable def decode_UMLSLL_ZA_ZZi_S (Zm : (BitVec 4)) (i4h : (BitVec 1)) (Rv : (BitVec 2)) (i4l : (BitVec 3)) (Zn : (BitVec 5)) (U : (BitVec 1)) (S : (BitVec 1)) (off2 : (BitVec 2)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let esize : Nat := 32
      let v : Int := (BitVec.toNat (0b010#3 +++ Rv))
      let n : Int := (BitVec.toNat Zn)
      let m : Int := (BitVec.toNat (0#1 +++ Zm))
      let offset : Int := (BitVec.toNat (off2 +++ 0b00#2))
      let index : Int := (BitVec.toNat (i4h +++ i4l))
      let nreg : Nat := 1
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLSLL_ZA_ZZi_S 128 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLSLL_ZA_ZZi_S 256 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLSLL_ZA_ZZi_S 512 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLSLL_ZA_ZZi_S 1024 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLSLL_ZA_ZZi_S 2048 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | _ => (pure (())))


noncomputable def decode_SMLALL_ZA_ZZi_S (Zm : (BitVec 4)) (i4h : (BitVec 1)) (Rv : (BitVec 2)) (i4l : (BitVec 3)) (Zn : (BitVec 5)) (U : (BitVec 1)) (S : (BitVec 1)) (off2 : (BitVec 2)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let esize : Nat := 32
      let v : Int := (BitVec.toNat (0b010#3 +++ Rv))
      let n : Int := (BitVec.toNat Zn)
      let m : Int := (BitVec.toNat (0#1 +++ Zm))
      let offset : Int := (BitVec.toNat (off2 +++ 0b00#2))
      let index : Int := (BitVec.toNat (i4h +++ i4l))
      let nreg : Nat := 1
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SMLALL_ZA_ZZi_S 128 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SMLALL_ZA_ZZi_S 256 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SMLALL_ZA_ZZi_S 512 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SMLALL_ZA_ZZi_S 1024 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SMLALL_ZA_ZZi_S 2048 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | _ => (pure (())))


noncomputable def decode_SMLSLL_ZA_ZZi_S (Zm : (BitVec 4)) (i4h : (BitVec 1)) (Rv : (BitVec 2)) (i4l : (BitVec 3)) (Zn : (BitVec 5)) (U : (BitVec 1)) (S : (BitVec 1)) (off2 : (BitVec 2)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let esize : Nat := 32
      let v : Int := (BitVec.toNat (0b010#3 +++ Rv))
      let n : Int := (BitVec.toNat Zn)
      let m : Int := (BitVec.toNat (0#1 +++ Zm))
      let offset : Int := (BitVec.toNat (off2 +++ 0b00#2))
      let index : Int := (BitVec.toNat (i4h +++ i4l))
      let nreg : Nat := 1
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SMLSLL_ZA_ZZi_S 128 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SMLSLL_ZA_ZZi_S 256 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SMLSLL_ZA_ZZi_S 512 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SMLSLL_ZA_ZZi_S 1024 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SMLSLL_ZA_ZZi_S 2048 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | _ => (pure (())))


noncomputable def decode_USMLALL_ZA_ZZi_S (Zm : (BitVec 4)) (i4h : (BitVec 1)) (Rv : (BitVec 2)) (i4l : (BitVec 3)) (Zn : (BitVec 5)) (U : (BitVec 1)) (S : (BitVec 1)) (off2 : (BitVec 2)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let esize : Nat := 32
      let v : Int := (BitVec.toNat (0b010#3 +++ Rv))
      let n : Int := (BitVec.toNat Zn)
      let m : Int := (BitVec.toNat (0#1 +++ Zm))
      let offset : Int := (BitVec.toNat (off2 +++ 0b00#2))
      let index : Int := (BitVec.toNat (i4h +++ i4l))
      let nreg : Nat := 1
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_USMLALL_ZA_ZZi_S 128 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_USMLALL_ZA_ZZi_S 256 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_USMLALL_ZA_ZZi_S 512 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_USMLALL_ZA_ZZi_S 1024 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_USMLALL_ZA_ZZi_S 2048 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | _ => (pure (())))


noncomputable def decode_SUMLALL_ZA_ZZi_S (Zm : (BitVec 4)) (i4h : (BitVec 1)) (Rv : (BitVec 2)) (i4l : (BitVec 3)) (Zn : (BitVec 5)) (U : (BitVec 1)) (S : (BitVec 1)) (off2 : (BitVec 2)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let esize : Nat := 32
      let v : Int := (BitVec.toNat (0b010#3 +++ Rv))
      let n : Int := (BitVec.toNat Zn)
      let m : Int := (BitVec.toNat (0#1 +++ Zm))
      let offset : Int := (BitVec.toNat (off2 +++ 0b00#2))
      let index : Int := (BitVec.toNat (i4h +++ i4l))
      let nreg : Nat := 1
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SUMLALL_ZA_ZZi_S 128 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SUMLALL_ZA_ZZi_S 256 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SUMLALL_ZA_ZZi_S 512 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SUMLALL_ZA_ZZi_S 1024 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SUMLALL_ZA_ZZi_S 2048 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | _ => (pure (())))


noncomputable def decode_UMLALL_ZA_ZZi_D (Zm : (BitVec 4)) (i3h : (BitVec 1)) (Rv : (BitVec 2)) (i3l : (BitVec 2)) (Zn : (BitVec 5)) (U : (BitVec 1)) (S : (BitVec 1)) (off2 : (BitVec 2)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         (HaveSME2 ())) : Bool)
    then
      (do
        (HaveSMEI16I64 ()))
    else (pure false) ) : SailM Bool )
  if ((! w__2) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let esize : Nat := 64
      let v : Int := (BitVec.toNat (0b010#3 +++ Rv))
      let n : Int := (BitVec.toNat Zn)
      let m : Int := (BitVec.toNat (0#1 +++ Zm))
      let offset : Int := (BitVec.toNat (off2 +++ 0b00#2))
      let index : Int := (BitVec.toNat (i3h +++ i3l))
      let nreg : Nat := 1
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLALL_ZA_ZZi_D 128 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLALL_ZA_ZZi_D 256 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLALL_ZA_ZZi_D 512 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLALL_ZA_ZZi_D 1024 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UMLALL_ZA_ZZi_D 2048 esize (Sail.Int.toNatChecked (index))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg
            (Sail.Int.toNatChecked (offset)) (Sail.Int.toNatChecked (v))))
      | _ => (pure (())))


end ArmFull.Functions
