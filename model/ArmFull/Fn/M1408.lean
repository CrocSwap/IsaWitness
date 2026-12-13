module public import Sail
public import ArmFull.Defs
public import ArmFull.SpecializationV1
public import ArmFull.AbstractReal
public import ArmFull.ArmExtrasFork
public import ArmFull.Fn.M0147
public import ArmFull.Fn.M0201
public import ArmFull.Fn.M0603
public import ArmFull.Fn.M1298
public import ArmFull.Fn.M1299
public import ArmFull.Fn.M1300 set_option backward.proofsInPublic true @[expose] public section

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

noncomputable def decode_STNT1H_Z_P_AR_D_64_unscaled (msz : (BitVec 2)) (Rm : (BitVec 5)) (Pg : (BitVec 3)) (Zn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 64
      let msize : Nat := 16
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1H_Z_P_AR_D_64_unscaled 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1H_Z_P_AR_D_64_unscaled 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1H_Z_P_AR_D_64_unscaled 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1H_Z_P_AR_D_64_unscaled 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1H_Z_P_AR_D_64_unscaled 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_STNT1W_Z_P_AR_D_64_unscaled (msz : (BitVec 2)) (Rm : (BitVec 5)) (Pg : (BitVec 3)) (Zn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 64
      let msize : Nat := 32
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1W_Z_P_AR_D_64_unscaled 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1W_Z_P_AR_D_64_unscaled 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1W_Z_P_AR_D_64_unscaled 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1W_Z_P_AR_D_64_unscaled 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1W_Z_P_AR_D_64_unscaled 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_STNT1D_Z_P_AR_D_64_unscaled (msz : (BitVec 2)) (Rm : (BitVec 5)) (Pg : (BitVec 3)) (Zn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 64
      let msize : Nat := 64
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1D_Z_P_AR_D_64_unscaled 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1D_Z_P_AR_D_64_unscaled 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1D_Z_P_AR_D_64_unscaled 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1D_Z_P_AR_D_64_unscaled 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1D_Z_P_AR_D_64_unscaled 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) msize (Sail.Int.toNatChecked (n))
            (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_LD1Q_Z_P_AR_D_64_unscaled (Rm : (BitVec 5)) (Pg : (BitVec 3)) (Zn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSVE2p1 ()) ) : SailM Bool )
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
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1Q_Z_P_AR_D_64_unscaled 128 (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1Q_Z_P_AR_D_64_unscaled 256 (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1Q_Z_P_AR_D_64_unscaled 512 (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1Q_Z_P_AR_D_64_unscaled 1024 (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1Q_Z_P_AR_D_64_unscaled 2048 (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_ST1Q_Z_P_AR_D_64_unscaled (Rm : (BitVec 5)) (Pg : (BitVec 3)) (Zn : (BitVec 5)) (Zt : (BitVec 5)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSVE2p1 ()) ) : SailM Bool )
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
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST1Q_Z_P_AR_D_64_unscaled 128 (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST1Q_Z_P_AR_D_64_unscaled 256 (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST1Q_Z_P_AR_D_64_unscaled 512 (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST1Q_Z_P_AR_D_64_unscaled 1024 (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_ST1Q_Z_P_AR_D_64_unscaled 2048 (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_LD1B_MZ_P_BR_2 (Rm : (BitVec 5)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 4)) (N : (BitVec 1)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSVE2p1 ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let m : Int := (BitVec.toNat Rm)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 2
      let t : Int := (BitVec.toNat (Zt +++ 0#1))
      let esize : Nat := 8
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZ_P_BR_2 128 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZ_P_BR_2 256 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZ_P_BR_2 512 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZ_P_BR_2 1024 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZ_P_BR_2 2048 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_LD1H_MZ_P_BR_2 (Rm : (BitVec 5)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 4)) (N : (BitVec 1)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSVE2p1 ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let m : Int := (BitVec.toNat Rm)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 2
      let t : Int := (BitVec.toNat (Zt +++ 0#1))
      let esize : Nat := 16
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZ_P_BR_2 128 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZ_P_BR_2 256 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZ_P_BR_2 512 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZ_P_BR_2 1024 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZ_P_BR_2 2048 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_LD1W_MZ_P_BR_2 (Rm : (BitVec 5)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 4)) (N : (BitVec 1)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSVE2p1 ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let m : Int := (BitVec.toNat Rm)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 2
      let t : Int := (BitVec.toNat (Zt +++ 0#1))
      let esize : Nat := 32
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZ_P_BR_2 128 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZ_P_BR_2 256 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZ_P_BR_2 512 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZ_P_BR_2 1024 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZ_P_BR_2 2048 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_LD1D_MZ_P_BR_2 (Rm : (BitVec 5)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 4)) (N : (BitVec 1)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSVE2p1 ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let m : Int := (BitVec.toNat Rm)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 2
      let t : Int := (BitVec.toNat (Zt +++ 0#1))
      let esize : Nat := 64
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZ_P_BR_2 128 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZ_P_BR_2 256 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZ_P_BR_2 512 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZ_P_BR_2 1024 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZ_P_BR_2 2048 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_LD1B_MZ_P_BR_4 (Rm : (BitVec 5)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 3)) (N : (BitVec 1)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSVE2p1 ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let m : Int := (BitVec.toNat Rm)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 4
      let t : Int := (BitVec.toNat (Zt +++ 0b00#2))
      let esize : Nat := 8
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZ_P_BR_4 128 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZ_P_BR_4 256 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZ_P_BR_4 512 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZ_P_BR_4 1024 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZ_P_BR_4 2048 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_LD1H_MZ_P_BR_4 (Rm : (BitVec 5)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 3)) (N : (BitVec 1)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSVE2p1 ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let m : Int := (BitVec.toNat Rm)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 4
      let t : Int := (BitVec.toNat (Zt +++ 0b00#2))
      let esize : Nat := 16
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZ_P_BR_4 128 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZ_P_BR_4 256 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZ_P_BR_4 512 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZ_P_BR_4 1024 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZ_P_BR_4 2048 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_LD1W_MZ_P_BR_4 (Rm : (BitVec 5)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 3)) (N : (BitVec 1)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSVE2p1 ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let m : Int := (BitVec.toNat Rm)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 4
      let t : Int := (BitVec.toNat (Zt +++ 0b00#2))
      let esize : Nat := 32
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZ_P_BR_4 128 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZ_P_BR_4 256 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZ_P_BR_4 512 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZ_P_BR_4 1024 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZ_P_BR_4 2048 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


noncomputable def decode_LD1D_MZ_P_BR_4 (Rm : (BitVec 5)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (Zt : (BitVec 3)) (N : (BitVec 1)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__2 ← (( do
    if ((← do
         let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
         (pure (((! w__0) : Bool)))) : Bool)
    then
      (do
        let w__1 ← (( do (HaveSVE2p1 ()) ) : SailM Bool )
        (pure (((! w__1) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__2 : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let m : Int := (BitVec.toNat Rm)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 4
      let t : Int := (BitVec.toNat (Zt +++ 0b00#2))
      let esize : Nat := 64
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZ_P_BR_4 128 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZ_P_BR_4 256 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZ_P_BR_4 512 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZ_P_BR_4 1024 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZ_P_BR_4 2048 esize (Sail.Int.toNatChecked (g)) (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))))
      | _ => (pure (())))


end ArmFull.Functions
