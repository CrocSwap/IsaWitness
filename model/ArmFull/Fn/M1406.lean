module public import Sail
public import ArmFull.Defs
public import ArmFull.SpecializationV1
public import ArmFull.AbstractReal
public import ArmFull.ArmExtrasFork
public import ArmFull.Fn.M0144
public import ArmFull.Fn.M0147
public import ArmFull.Fn.M0201
public import ArmFull.Fn.M0603
public import ArmFull.Fn.M1295
public import ArmFull.Fn.M1296
public import ArmFull.Fn.M1297 set_option backward.proofsInPublic true @[expose] public section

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

noncomputable def decode_ST3W_Z_P_BI_Contiguous (msz : (BitVec 2)) (imm4 : (BitVec 4)) (Pg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE ()) ) : SailM Bool )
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
      let t : Int := (BitVec.toNat Zt)
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat Pg)
      let esize : Nat := 32
      let offset : Int := (BitVec.toInt imm4)
      let nreg : Nat := 3
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3W_Z_P_BI_Contiguous 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3W_Z_P_BI_Contiguous 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3W_Z_P_BI_Contiguous 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3W_Z_P_BI_Contiguous 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3W_Z_P_BI_Contiguous 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_ST3D_Z_P_BI_Contiguous (msz : (BitVec 2)) (imm4 : (BitVec 4)) (Pg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE ()) ) : SailM Bool )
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
      let t : Int := (BitVec.toNat Zt)
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat Pg)
      let esize : Nat := 64
      let offset : Int := (BitVec.toInt imm4)
      let nreg : Nat := 3
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3D_Z_P_BI_Contiguous 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3D_Z_P_BI_Contiguous 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3D_Z_P_BI_Contiguous 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3D_Z_P_BI_Contiguous 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3D_Z_P_BI_Contiguous 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_ST4B_Z_P_BI_Contiguous (msz : (BitVec 2)) (imm4 : (BitVec 4)) (Pg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE ()) ) : SailM Bool )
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
      let t : Int := (BitVec.toNat Zt)
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat Pg)
      let esize : Nat := 8
      let offset : Int := (BitVec.toInt imm4)
      let nreg : Nat := 4
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4B_Z_P_BI_Contiguous 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4B_Z_P_BI_Contiguous 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4B_Z_P_BI_Contiguous 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4B_Z_P_BI_Contiguous 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4B_Z_P_BI_Contiguous 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_ST4H_Z_P_BI_Contiguous (msz : (BitVec 2)) (imm4 : (BitVec 4)) (Pg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE ()) ) : SailM Bool )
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
      let t : Int := (BitVec.toNat Zt)
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat Pg)
      let esize : Nat := 16
      let offset : Int := (BitVec.toInt imm4)
      let nreg : Nat := 4
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4H_Z_P_BI_Contiguous 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4H_Z_P_BI_Contiguous 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4H_Z_P_BI_Contiguous 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4H_Z_P_BI_Contiguous 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4H_Z_P_BI_Contiguous 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_ST4W_Z_P_BI_Contiguous (msz : (BitVec 2)) (imm4 : (BitVec 4)) (Pg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE ()) ) : SailM Bool )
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
      let t : Int := (BitVec.toNat Zt)
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat Pg)
      let esize : Nat := 32
      let offset : Int := (BitVec.toInt imm4)
      let nreg : Nat := 4
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4W_Z_P_BI_Contiguous 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4W_Z_P_BI_Contiguous 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4W_Z_P_BI_Contiguous 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4W_Z_P_BI_Contiguous 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4W_Z_P_BI_Contiguous 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_ST4D_Z_P_BI_Contiguous (msz : (BitVec 2)) (imm4 : (BitVec 4)) (Pg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE ()) ) : SailM Bool )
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
      let t : Int := (BitVec.toNat Zt)
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat Pg)
      let esize : Nat := 64
      let offset : Int := (BitVec.toInt imm4)
      let nreg : Nat := 4
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4D_Z_P_BI_Contiguous 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4D_Z_P_BI_Contiguous 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4D_Z_P_BI_Contiguous 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4D_Z_P_BI_Contiguous 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4D_Z_P_BI_Contiguous 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_ST2Q_Z_P_BI_Contiguous (num : (BitVec 2)) (imm4 : (BitVec 4)) (Pg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE2p1 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSME2p1 ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let t : Int := (BitVec.toNat Zt)
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat Pg)
      let esize : Nat := 128
      let offset : Int := (BitVec.toInt imm4)
      let nreg : Nat := 2
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST2Q_Z_P_BI_Contiguous 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST2Q_Z_P_BI_Contiguous 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST2Q_Z_P_BI_Contiguous 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST2Q_Z_P_BI_Contiguous 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST2Q_Z_P_BI_Contiguous 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_ST3Q_Z_P_BI_Contiguous (num : (BitVec 2)) (imm4 : (BitVec 4)) (Pg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE2p1 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSME2p1 ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let t : Int := (BitVec.toNat Zt)
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat Pg)
      let esize : Nat := 128
      let offset : Int := (BitVec.toInt imm4)
      let nreg : Nat := 3
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3Q_Z_P_BI_Contiguous 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3Q_Z_P_BI_Contiguous 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3Q_Z_P_BI_Contiguous 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3Q_Z_P_BI_Contiguous 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST3Q_Z_P_BI_Contiguous 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_ST4Q_Z_P_BI_Contiguous (num : (BitVec 2)) (imm4 : (BitVec 4)) (Pg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSVE2p1 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSME2p1 ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let t : Int := (BitVec.toNat Zt)
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat Pg)
      let esize : Nat := 128
      let offset : Int := (BitVec.toInt imm4)
      let nreg : Nat := 4
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4Q_Z_P_BI_Contiguous 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4Q_Z_P_BI_Contiguous 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4Q_Z_P_BI_Contiguous 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4Q_Z_P_BI_Contiguous 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST4Q_Z_P_BI_Contiguous 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_LDNT1B_Z_P_AR_S_x32_unscaled (msz : (BitVec 2)) (Rm : (BitVec 5)) (U : (BitVec 1)) (Pg : (BitVec 3)) (Zn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSVE2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let t : Int := (BitVec.toNat Zt)
      let n : Int := (BitVec.toNat Zn)
      let m : Int := (BitVec.toNat Rm)
      let g : Int := (BitVec.toNat Pg)
      let esize : Nat := 32
      let msize : Nat := 8
      let is_unsigned : Bool := true
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1B_Z_P_AR_S_x32_unscaled 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1B_Z_P_AR_S_x32_unscaled 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1B_Z_P_AR_S_x32_unscaled 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1B_Z_P_AR_S_x32_unscaled 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1B_Z_P_AR_S_x32_unscaled 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | _ => (pure (())))


noncomputable def decode_LDNT1H_Z_P_AR_S_x32_unscaled (msz : (BitVec 2)) (Rm : (BitVec 5)) (U : (BitVec 1)) (Pg : (BitVec 3)) (Zn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSVE2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let t : Int := (BitVec.toNat Zt)
      let n : Int := (BitVec.toNat Zn)
      let m : Int := (BitVec.toNat Rm)
      let g : Int := (BitVec.toNat Pg)
      let esize : Nat := 32
      let msize : Nat := 16
      let is_unsigned : Bool := true
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1H_Z_P_AR_S_x32_unscaled 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1H_Z_P_AR_S_x32_unscaled 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1H_Z_P_AR_S_x32_unscaled 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1H_Z_P_AR_S_x32_unscaled 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1H_Z_P_AR_S_x32_unscaled 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | _ => (pure (())))


noncomputable def decode_LDNT1W_Z_P_AR_S_x32_unscaled (msz : (BitVec 2)) (Rm : (BitVec 5)) (U : (BitVec 1)) (Pg : (BitVec 3)) (Zn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSVE2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let t : Int := (BitVec.toNat Zt)
      let n : Int := (BitVec.toNat Zn)
      let m : Int := (BitVec.toNat Rm)
      let g : Int := (BitVec.toNat Pg)
      let esize : Nat := 32
      let msize : Nat := 32
      let is_unsigned : Bool := true
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1W_Z_P_AR_S_x32_unscaled 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1W_Z_P_AR_S_x32_unscaled 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1W_Z_P_AR_S_x32_unscaled 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1W_Z_P_AR_S_x32_unscaled 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1W_Z_P_AR_S_x32_unscaled 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t)) is_unsigned))
      | _ => (pure (())))


end ArmFull.Functions
