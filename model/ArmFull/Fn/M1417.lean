module public import Sail
public import ArmFull.Defs
public import ArmFull.SpecializationV1
public import ArmFull.AbstractReal
public import ArmFull.ArmExtrasFork
public import ArmFull.Fn.M0147
public import ArmFull.Fn.M0201
public import ArmFull.Fn.M0603
public import ArmFull.Fn.M1316
public import ArmFull.Fn.M1317
public import ArmFull.Fn.M1318 set_option backward.proofsInPublic true @[expose] public section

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

noncomputable def decode_STNT1W_MZx_P_BR_4x4 (Rm : (BitVec 5)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (T : (BitVec 1)) (N : (BitVec 1)) (Zt : (BitVec 2)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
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
      let tstride : Nat := 4
      let t : Int := (BitVec.toNat ((T +++ 0b00#2) +++ Zt))
      let esize : Nat := 32
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1W_MZx_P_BR_4x4 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))
            tstride))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1W_MZx_P_BR_4x4 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))
            tstride))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1W_MZx_P_BR_4x4 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))
            tstride))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1W_MZx_P_BR_4x4 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))
            tstride))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1W_MZx_P_BR_4x4 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))
            tstride))
      | _ => (pure (())))


noncomputable def decode_STNT1D_MZx_P_BR_4x4 (Rm : (BitVec 5)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (T : (BitVec 1)) (N : (BitVec 1)) (Zt : (BitVec 2)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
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
      let tstride : Nat := 4
      let t : Int := (BitVec.toNat ((T +++ 0b00#2) +++ Zt))
      let esize : Nat := 64
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1D_MZx_P_BR_4x4 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))
            tstride))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1D_MZx_P_BR_4x4 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))
            tstride))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1D_MZx_P_BR_4x4 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))
            tstride))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1D_MZx_P_BR_4x4 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))
            tstride))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_STNT1D_MZx_P_BR_4x4 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (m)) (Sail.Int.toNatChecked (n)) nreg (Sail.Int.toNatChecked (t))
            tstride))
      | _ => (pure (())))


noncomputable def decode_LD1B_MZx_P_BI_2x8 (imm4 : (BitVec 4)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (T : (BitVec 1)) (N : (BitVec 1)) (Zt : (BitVec 3)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 2
      let tstride : Nat := 8
      let t : Int := (BitVec.toNat ((T +++ 0#1) +++ Zt))
      let esize : Nat := 8
      let offset : Int := (BitVec.toInt imm4)
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZx_P_BI_2x8 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZx_P_BI_2x8 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZx_P_BI_2x8 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZx_P_BI_2x8 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZx_P_BI_2x8 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | _ => (pure (())))


noncomputable def decode_LD1H_MZx_P_BI_2x8 (imm4 : (BitVec 4)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (T : (BitVec 1)) (N : (BitVec 1)) (Zt : (BitVec 3)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 2
      let tstride : Nat := 8
      let t : Int := (BitVec.toNat ((T +++ 0#1) +++ Zt))
      let esize : Nat := 16
      let offset : Int := (BitVec.toInt imm4)
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZx_P_BI_2x8 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZx_P_BI_2x8 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZx_P_BI_2x8 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZx_P_BI_2x8 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZx_P_BI_2x8 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | _ => (pure (())))


noncomputable def decode_LD1W_MZx_P_BI_2x8 (imm4 : (BitVec 4)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (T : (BitVec 1)) (N : (BitVec 1)) (Zt : (BitVec 3)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 2
      let tstride : Nat := 8
      let t : Int := (BitVec.toNat ((T +++ 0#1) +++ Zt))
      let esize : Nat := 32
      let offset : Int := (BitVec.toInt imm4)
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZx_P_BI_2x8 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZx_P_BI_2x8 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZx_P_BI_2x8 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZx_P_BI_2x8 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZx_P_BI_2x8 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | _ => (pure (())))


noncomputable def decode_LD1D_MZx_P_BI_2x8 (imm4 : (BitVec 4)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (T : (BitVec 1)) (N : (BitVec 1)) (Zt : (BitVec 3)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 2
      let tstride : Nat := 8
      let t : Int := (BitVec.toNat ((T +++ 0#1) +++ Zt))
      let esize : Nat := 64
      let offset : Int := (BitVec.toInt imm4)
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZx_P_BI_2x8 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZx_P_BI_2x8 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZx_P_BI_2x8 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZx_P_BI_2x8 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZx_P_BI_2x8 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | _ => (pure (())))


noncomputable def decode_LDNT1B_MZx_P_BI_2x8 (imm4 : (BitVec 4)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (T : (BitVec 1)) (N : (BitVec 1)) (Zt : (BitVec 3)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 2
      let tstride : Nat := 8
      let t : Int := (BitVec.toNat ((T +++ 0#1) +++ Zt))
      let esize : Nat := 8
      let offset : Int := (BitVec.toInt imm4)
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1B_MZx_P_BI_2x8 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1B_MZx_P_BI_2x8 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1B_MZx_P_BI_2x8 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1B_MZx_P_BI_2x8 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1B_MZx_P_BI_2x8 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | _ => (pure (())))


noncomputable def decode_LDNT1H_MZx_P_BI_2x8 (imm4 : (BitVec 4)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (T : (BitVec 1)) (N : (BitVec 1)) (Zt : (BitVec 3)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 2
      let tstride : Nat := 8
      let t : Int := (BitVec.toNat ((T +++ 0#1) +++ Zt))
      let esize : Nat := 16
      let offset : Int := (BitVec.toInt imm4)
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1H_MZx_P_BI_2x8 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1H_MZx_P_BI_2x8 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1H_MZx_P_BI_2x8 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1H_MZx_P_BI_2x8 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1H_MZx_P_BI_2x8 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | _ => (pure (())))


noncomputable def decode_LDNT1W_MZx_P_BI_2x8 (imm4 : (BitVec 4)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (T : (BitVec 1)) (N : (BitVec 1)) (Zt : (BitVec 3)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 2
      let tstride : Nat := 8
      let t : Int := (BitVec.toNat ((T +++ 0#1) +++ Zt))
      let esize : Nat := 32
      let offset : Int := (BitVec.toInt imm4)
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1W_MZx_P_BI_2x8 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1W_MZx_P_BI_2x8 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1W_MZx_P_BI_2x8 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1W_MZx_P_BI_2x8 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1W_MZx_P_BI_2x8 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | _ => (pure (())))


noncomputable def decode_LDNT1D_MZx_P_BI_2x8 (imm4 : (BitVec 4)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (T : (BitVec 1)) (N : (BitVec 1)) (Zt : (BitVec 3)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 2
      let tstride : Nat := 8
      let t : Int := (BitVec.toNat ((T +++ 0#1) +++ Zt))
      let esize : Nat := 64
      let offset : Int := (BitVec.toInt imm4)
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1D_MZx_P_BI_2x8 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1D_MZx_P_BI_2x8 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1D_MZx_P_BI_2x8 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1D_MZx_P_BI_2x8 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LDNT1D_MZx_P_BI_2x8 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | _ => (pure (())))


noncomputable def decode_LD1B_MZx_P_BI_4x4 (imm4 : (BitVec 4)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (T : (BitVec 1)) (N : (BitVec 1)) (Zt : (BitVec 2)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 4
      let tstride : Nat := 4
      let t : Int := (BitVec.toNat ((T +++ 0b00#2) +++ Zt))
      let esize : Nat := 8
      let offset : Int := (BitVec.toInt imm4)
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZx_P_BI_4x4 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZx_P_BI_4x4 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZx_P_BI_4x4 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZx_P_BI_4x4 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1B_MZx_P_BI_4x4 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | _ => (pure (())))


noncomputable def decode_LD1H_MZx_P_BI_4x4 (imm4 : (BitVec 4)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (T : (BitVec 1)) (N : (BitVec 1)) (Zt : (BitVec 2)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 4
      let tstride : Nat := 4
      let t : Int := (BitVec.toNat ((T +++ 0b00#2) +++ Zt))
      let esize : Nat := 16
      let offset : Int := (BitVec.toInt imm4)
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZx_P_BI_4x4 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZx_P_BI_4x4 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZx_P_BI_4x4 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZx_P_BI_4x4 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1H_MZx_P_BI_4x4 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | _ => (pure (())))


noncomputable def decode_LD1W_MZx_P_BI_4x4 (imm4 : (BitVec 4)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (T : (BitVec 1)) (N : (BitVec 1)) (Zt : (BitVec 2)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 4
      let tstride : Nat := 4
      let t : Int := (BitVec.toNat ((T +++ 0b00#2) +++ Zt))
      let esize : Nat := 32
      let offset : Int := (BitVec.toInt imm4)
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZx_P_BI_4x4 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZx_P_BI_4x4 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZx_P_BI_4x4 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZx_P_BI_4x4 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1W_MZx_P_BI_4x4 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | _ => (pure (())))


noncomputable def decode_LD1D_MZx_P_BI_4x4 (imm4 : (BitVec 4)) (msz : (BitVec 2)) (PNg : (BitVec 3)) (Rn : (BitVec 5)) (T : (BitVec 1)) (N : (BitVec 1)) (Zt : (BitVec 2)) : SailM Unit := do
  let VL ← (( do (CurrentVL_read ()) ) : SailM Int )
  let w__0 ← (( do (HaveSME2 ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let n : Int := (BitVec.toNat Rn)
      let g : Int := (BitVec.toNat (1#1 +++ PNg))
      let nreg : Nat := 4
      let tstride : Nat := 4
      let t : Int := (BitVec.toNat ((T +++ 0b00#2) +++ Zt))
      let esize : Nat := 64
      let offset : Int := (BitVec.toInt imm4)
      match VL with
      | 128 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZx_P_BI_4x4 128 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 256 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZx_P_BI_4x4 256 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 512 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZx_P_BI_4x4 512 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 1024 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZx_P_BI_4x4 1024 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | 2048 =>
        (do
          (__ArmCertEndOfDecode ())
          (execute_LD1D_MZx_P_BI_4x4 2048 esize (Sail.Int.toNatChecked (g))
            (Sail.Int.toNatChecked (n)) nreg offset (Sail.Int.toNatChecked (t)) tstride))
      | _ => (pure (())))


end ArmFull.Functions
