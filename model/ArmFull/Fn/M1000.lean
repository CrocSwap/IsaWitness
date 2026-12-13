module public import Sail
public import ArmFull.Defs
public import ArmFull.SpecializationV1
public import ArmFull.AbstractReal
public import ArmFull.ArmExtrasFork
public import ArmFull.Fn.M0144
public import ArmFull.Fn.M0147
public import ArmFull.Fn.M0201
public import ArmFull.Fn.M0603
public import ArmFull.Fn.M0906
public import ArmFull.Fn.M0907 set_option backward.proofsInPublic true @[expose] public section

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

noncomputable def decode_RSHRNB_Z_ZI__ (tszh : (BitVec 1)) (tszl : (BitVec 2)) (imm3 : (BitVec 3)) (U : (BitVec 1)) (R : (BitVec 1)) (T : (BitVec 1)) (Zn : (BitVec 5)) (Zd : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSME ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let tsize : (BitVec 3) := (tszh +++ tszl)
      let esize : Int := 8
      let esize ← (( do
        match tsize with
        | 0b000 =>
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((Error_Undefined ())))
        | 0b001 => (pure (8))
        | b__0 =>
          (let esize : Int :=
            if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__0 2 1)) == (0b01#2 : (BitVec 2))) : Bool)
            then 16
            else 32
          (pure (esize))) ) : SailM Int )
      let esize : Int := esize
      let n : Int := (BitVec.toNat Zn)
      let d : Int := (BitVec.toNat Zd)
      let shift : Int := ((2 *i esize) -i (BitVec.toNat (tsize +++ imm3)))
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_RSHRNB_Z_ZI__ 128 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_RSHRNB_Z_ZI__ 256 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_RSHRNB_Z_ZI__ 512 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_RSHRNB_Z_ZI__ 1024 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_RSHRNB_Z_ZI__ 2048 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | _ => (pure (())))


noncomputable def decode_RSHRNT_Z_ZI__ (tszh : (BitVec 1)) (tszl : (BitVec 2)) (imm3 : (BitVec 3)) (U : (BitVec 1)) (R : (BitVec 1)) (T : (BitVec 1)) (Zn : (BitVec 5)) (Zd : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSME ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let tsize : (BitVec 3) := (tszh +++ tszl)
      let esize : Int := 8
      let esize ← (( do
        match tsize with
        | 0b000 =>
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((Error_Undefined ())))
        | 0b001 => (pure (8))
        | b__0 =>
          (let esize : Int :=
            if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__0 2 1)) == (0b01#2 : (BitVec 2))) : Bool)
            then 16
            else 32
          (pure (esize))) ) : SailM Int )
      let esize : Int := esize
      let n : Int := (BitVec.toNat Zn)
      let d : Int := (BitVec.toNat Zd)
      let shift : Int := ((2 *i esize) -i (BitVec.toNat (tsize +++ imm3)))
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_RSHRNT_Z_ZI__ 128 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_RSHRNT_Z_ZI__ 256 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_RSHRNT_Z_ZI__ 512 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_RSHRNT_Z_ZI__ 1024 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_RSHRNT_Z_ZI__ 2048 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | _ => (pure (())))


noncomputable def decode_SQSHRNB_Z_ZI__ (tszh : (BitVec 1)) (tszl : (BitVec 2)) (imm3 : (BitVec 3)) (U : (BitVec 1)) (R : (BitVec 1)) (T : (BitVec 1)) (Zn : (BitVec 5)) (Zd : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSME ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let tsize : (BitVec 3) := (tszh +++ tszl)
      let esize : Int := 8
      let esize ← (( do
        match tsize with
        | 0b000 =>
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((Error_Undefined ())))
        | 0b001 => (pure (8))
        | b__0 =>
          (let esize : Int :=
            if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__0 2 1)) == (0b01#2 : (BitVec 2))) : Bool)
            then 16
            else 32
          (pure (esize))) ) : SailM Int )
      let esize : Int := esize
      let n : Int := (BitVec.toNat Zn)
      let d : Int := (BitVec.toNat Zd)
      let shift : Int := ((2 *i esize) -i (BitVec.toNat (tsize +++ imm3)))
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQSHRNB_Z_ZI__ 128 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQSHRNB_Z_ZI__ 256 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQSHRNB_Z_ZI__ 512 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQSHRNB_Z_ZI__ 1024 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQSHRNB_Z_ZI__ 2048 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | _ => (pure (())))


noncomputable def decode_SQSHRNT_Z_ZI__ (tszh : (BitVec 1)) (tszl : (BitVec 2)) (imm3 : (BitVec 3)) (U : (BitVec 1)) (R : (BitVec 1)) (T : (BitVec 1)) (Zn : (BitVec 5)) (Zd : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSME ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let tsize : (BitVec 3) := (tszh +++ tszl)
      let esize : Int := 8
      let esize ← (( do
        match tsize with
        | 0b000 =>
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((Error_Undefined ())))
        | 0b001 => (pure (8))
        | b__0 =>
          (let esize : Int :=
            if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__0 2 1)) == (0b01#2 : (BitVec 2))) : Bool)
            then 16
            else 32
          (pure (esize))) ) : SailM Int )
      let esize : Int := esize
      let n : Int := (BitVec.toNat Zn)
      let d : Int := (BitVec.toNat Zd)
      let shift : Int := ((2 *i esize) -i (BitVec.toNat (tsize +++ imm3)))
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQSHRNT_Z_ZI__ 128 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQSHRNT_Z_ZI__ 256 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQSHRNT_Z_ZI__ 512 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQSHRNT_Z_ZI__ 1024 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQSHRNT_Z_ZI__ 2048 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | _ => (pure (())))


noncomputable def decode_UQSHRNB_Z_ZI__ (tszh : (BitVec 1)) (tszl : (BitVec 2)) (imm3 : (BitVec 3)) (U : (BitVec 1)) (R : (BitVec 1)) (T : (BitVec 1)) (Zn : (BitVec 5)) (Zd : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSME ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let tsize : (BitVec 3) := (tszh +++ tszl)
      let esize : Int := 8
      let esize ← (( do
        match tsize with
        | 0b000 =>
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((Error_Undefined ())))
        | 0b001 => (pure (8))
        | b__0 =>
          (let esize : Int :=
            if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__0 2 1)) == (0b01#2 : (BitVec 2))) : Bool)
            then 16
            else 32
          (pure (esize))) ) : SailM Int )
      let esize : Int := esize
      let n : Int := (BitVec.toNat Zn)
      let d : Int := (BitVec.toNat Zd)
      let shift : Int := ((2 *i esize) -i (BitVec.toNat (tsize +++ imm3)))
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQSHRNB_Z_ZI__ 128 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQSHRNB_Z_ZI__ 256 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQSHRNB_Z_ZI__ 512 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQSHRNB_Z_ZI__ 1024 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQSHRNB_Z_ZI__ 2048 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | _ => (pure (())))


noncomputable def decode_UQSHRNT_Z_ZI__ (tszh : (BitVec 1)) (tszl : (BitVec 2)) (imm3 : (BitVec 3)) (U : (BitVec 1)) (R : (BitVec 1)) (T : (BitVec 1)) (Zn : (BitVec 5)) (Zd : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSME ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let tsize : (BitVec 3) := (tszh +++ tszl)
      let esize : Int := 8
      let esize ← (( do
        match tsize with
        | 0b000 =>
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((Error_Undefined ())))
        | 0b001 => (pure (8))
        | b__0 =>
          (let esize : Int :=
            if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__0 2 1)) == (0b01#2 : (BitVec 2))) : Bool)
            then 16
            else 32
          (pure (esize))) ) : SailM Int )
      let esize : Int := esize
      let n : Int := (BitVec.toNat Zn)
      let d : Int := (BitVec.toNat Zd)
      let shift : Int := ((2 *i esize) -i (BitVec.toNat (tsize +++ imm3)))
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQSHRNT_Z_ZI__ 128 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQSHRNT_Z_ZI__ 256 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQSHRNT_Z_ZI__ 512 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQSHRNT_Z_ZI__ 1024 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQSHRNT_Z_ZI__ 2048 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | _ => (pure (())))


noncomputable def decode_SQRSHRNB_Z_ZI__ (tszh : (BitVec 1)) (tszl : (BitVec 2)) (imm3 : (BitVec 3)) (U : (BitVec 1)) (R : (BitVec 1)) (T : (BitVec 1)) (Zn : (BitVec 5)) (Zd : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSME ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let tsize : (BitVec 3) := (tszh +++ tszl)
      let esize : Int := 8
      let esize ← (( do
        match tsize with
        | 0b000 =>
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((Error_Undefined ())))
        | 0b001 => (pure (8))
        | b__0 =>
          (let esize : Int :=
            if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__0 2 1)) == (0b01#2 : (BitVec 2))) : Bool)
            then 16
            else 32
          (pure (esize))) ) : SailM Int )
      let esize : Int := esize
      let n : Int := (BitVec.toNat Zn)
      let d : Int := (BitVec.toNat Zd)
      let shift : Int := ((2 *i esize) -i (BitVec.toNat (tsize +++ imm3)))
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQRSHRNB_Z_ZI__ 128 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQRSHRNB_Z_ZI__ 256 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQRSHRNB_Z_ZI__ 512 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQRSHRNB_Z_ZI__ 1024 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQRSHRNB_Z_ZI__ 2048 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | _ => (pure (())))


noncomputable def decode_SQRSHRNT_Z_ZI__ (tszh : (BitVec 1)) (tszl : (BitVec 2)) (imm3 : (BitVec 3)) (U : (BitVec 1)) (R : (BitVec 1)) (T : (BitVec 1)) (Zn : (BitVec 5)) (Zd : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSME ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let tsize : (BitVec 3) := (tszh +++ tszl)
      let esize : Int := 8
      let esize ← (( do
        match tsize with
        | 0b000 =>
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((Error_Undefined ())))
        | 0b001 => (pure (8))
        | b__0 =>
          (let esize : Int :=
            if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__0 2 1)) == (0b01#2 : (BitVec 2))) : Bool)
            then 16
            else 32
          (pure (esize))) ) : SailM Int )
      let esize : Int := esize
      let n : Int := (BitVec.toNat Zn)
      let d : Int := (BitVec.toNat Zd)
      let shift : Int := ((2 *i esize) -i (BitVec.toNat (tsize +++ imm3)))
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQRSHRNT_Z_ZI__ 128 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQRSHRNT_Z_ZI__ 256 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQRSHRNT_Z_ZI__ 512 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQRSHRNT_Z_ZI__ 1024 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_SQRSHRNT_Z_ZI__ 2048 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | _ => (pure (())))


noncomputable def decode_UQRSHRNB_Z_ZI__ (tszh : (BitVec 1)) (tszl : (BitVec 2)) (imm3 : (BitVec 3)) (U : (BitVec 1)) (R : (BitVec 1)) (T : (BitVec 1)) (Zn : (BitVec 5)) (Zd : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSME ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let tsize : (BitVec 3) := (tszh +++ tszl)
      let esize : Int := 8
      let esize ← (( do
        match tsize with
        | 0b000 =>
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((Error_Undefined ())))
        | 0b001 => (pure (8))
        | b__0 =>
          (let esize : Int :=
            if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__0 2 1)) == (0b01#2 : (BitVec 2))) : Bool)
            then 16
            else 32
          (pure (esize))) ) : SailM Int )
      let esize : Int := esize
      let n : Int := (BitVec.toNat Zn)
      let d : Int := (BitVec.toNat Zd)
      let shift : Int := ((2 *i esize) -i (BitVec.toNat (tsize +++ imm3)))
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQRSHRNB_Z_ZI__ 128 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQRSHRNB_Z_ZI__ 256 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQRSHRNB_Z_ZI__ 512 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQRSHRNB_Z_ZI__ 1024 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQRSHRNB_Z_ZI__ 2048 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | _ => (pure (())))


noncomputable def decode_UQRSHRNT_Z_ZI__ (tszh : (BitVec 1)) (tszl : (BitVec 2)) (imm3 : (BitVec 3)) (U : (BitVec 1)) (R : (BitVec 1)) (T : (BitVec 1)) (Zn : (BitVec 5)) (Zd : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSME ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let tsize : (BitVec 3) := (tszh +++ tszl)
      let esize : Int := 8
      let esize ← (( do
        match tsize with
        | 0b000 =>
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((Error_Undefined ())))
        | 0b001 => (pure (8))
        | b__0 =>
          (let esize : Int :=
            if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__0 2 1)) == (0b01#2 : (BitVec 2))) : Bool)
            then 16
            else 32
          (pure (esize))) ) : SailM Int )
      let esize : Int := esize
      let n : Int := (BitVec.toNat Zn)
      let d : Int := (BitVec.toNat Zd)
      let shift : Int := ((2 *i esize) -i (BitVec.toNat (tsize +++ imm3)))
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQRSHRNT_Z_ZI__ 128 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQRSHRNT_Z_ZI__ 256 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQRSHRNT_Z_ZI__ 512 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQRSHRNT_Z_ZI__ 1024 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_UQRSHRNT_Z_ZI__ 2048 (Sail.Int.toNatChecked (d)) (Sail.Int.toNatChecked (esize))
            (Sail.Int.toNatChecked (n)) shift))
      | _ => (pure (())))


end ArmFull.Functions
