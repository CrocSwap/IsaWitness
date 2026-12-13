module public import Sail
public import ArmFull.Defs
public import ArmFull.SpecializationV1
public import ArmFull.AbstractReal
public import ArmFull.ArmExtrasFork
public import ArmFull.Fn.M0018
public import ArmFull.Fn.M0116
public import ArmFull.Fn.M0145
public import ArmFull.Fn.M0149
public import ArmFull.Fn.M0178
public import ArmFull.Fn.M0603
public import ArmFull.Fn.M1129 set_option backward.proofsInPublic true @[expose] public section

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

noncomputable def decode_frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (Rd : (BitVec 5)) (Rn : (BitVec 5)) (o1 : (BitVec 1)) (sz : (BitVec 1)) (o2 : (BitVec 1)) (U : (BitVec 1)) (Q : (BitVec 1)) : SailM Unit := do
  let d : Int := (BitVec.toNat Rd)
  let n : Int := (BitVec.toNat Rn)
  if (((sz +++ Q) == 0b10#2) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let esize : Int := (Int.shiftl 32 (BitVec.toNat sz))
      let datasize : Int :=
        if ((Q == 1#1) : Bool)
        then 128
        else 64
      let elements : Int :=
        (Int.ediv (Sail.Int.toNatChecked (datasize)) (Sail.Int.toNatChecked (esize)))
      let exact : Bool := false
      let rounding ← (( do (undefined_FPRounding (← occLabel 4308) ()) ) : SailM FPRounding )
      let b__0 := ((U +++ o1) +++ o2)
      let (exact, rounding) ← (( do
        if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__0 2 2)) == (0#1 : (BitVec 1))) : Bool)
        then
          (do
            let w__0 ← (( do (FPDecodeRounding (o1 +++ o2)) ) : SailM FPRounding )
            let rounding := (w__0 : FPRounding)
            (pure ((exact, rounding))))
        else
          (do
            match b__0 with
            | 0b100 =>
              (let rounding : FPRounding := FPRounding_TIEAWAY
              (pure ((exact, rounding))))
            | 0b101 =>
              (do
                (__ArmCertEndOfDecode ())
                sailThrow ((Error_Undefined ())))
            | 0b110 =>
              (do
                let w__1 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__2 ← (( do (FPRoundingMode w__1) ) : SailM FPRounding )
                let rounding := (w__2 : FPRounding)
                let exact : Bool := true
                (pure ((exact, rounding))))
            | _ =>
              (do
                let w__3 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__4 ← (( do (FPRoundingMode w__3) ) : SailM FPRounding )
                let rounding := (w__4 : FPRounding)
                (pure ((exact, rounding))))) ) : SailM (Bool × FPRounding) )
      let rounding := rounding
      (__ArmCertEndOfDecode ())
      (execute_aarch64_instrs_vector_arithmetic_unary_fp16_round (Sail.Int.toNatChecked (d))
        (Sail.Int.toNatChecked (datasize)) elements (Sail.Int.toNatChecked (esize)) exact
        (Sail.Int.toNatChecked (n)) rounding))


noncomputable def decode_frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (Rd : (BitVec 5)) (Rn : (BitVec 5)) (o1 : (BitVec 1)) (o2 : (BitVec 1)) (U : (BitVec 1)) (Q : (BitVec 1)) : SailM Unit := do
  let w__0 ← (( do (HaveFP16Ext ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let d : Int := (BitVec.toNat Rd)
      let n : Int := (BitVec.toNat Rn)
      let esize : Nat := 16
      let datasize : Int :=
        if ((Q == 1#1) : Bool)
        then 128
        else 64
      let elements : Int := (Int.ediv (Sail.Int.toNatChecked (datasize)) esize)
      let exact : Bool := false
      let rounding ← (( do (undefined_FPRounding (← occLabel 4309) ()) ) : SailM FPRounding )
      let b__0 := ((U +++ o1) +++ o2)
      let (exact, rounding) ← (( do
        if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__0 2 2)) == (0#1 : (BitVec 1))) : Bool)
        then
          (do
            let w__1 ← (( do (FPDecodeRounding (o1 +++ o2)) ) : SailM FPRounding )
            let rounding := (w__1 : FPRounding)
            (pure ((exact, rounding))))
        else
          (do
            match b__0 with
            | 0b100 =>
              (let rounding : FPRounding := FPRounding_TIEAWAY
              (pure ((exact, rounding))))
            | 0b101 =>
              (do
                (__ArmCertEndOfDecode ())
                sailThrow ((Error_Undefined ())))
            | 0b110 =>
              (do
                let w__2 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__3 ← (( do (FPRoundingMode w__2) ) : SailM FPRounding )
                let rounding := (w__3 : FPRounding)
                let exact : Bool := true
                (pure ((exact, rounding))))
            | _ =>
              (do
                let w__4 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__5 ← (( do (FPRoundingMode w__4) ) : SailM FPRounding )
                let rounding := (w__5 : FPRounding)
                (pure ((exact, rounding))))) ) : SailM (Bool × FPRounding) )
      let rounding := rounding
      (__ArmCertEndOfDecode ())
      (execute_aarch64_instrs_vector_arithmetic_unary_fp16_round (Sail.Int.toNatChecked (d))
        (Sail.Int.toNatChecked (datasize)) elements esize exact (Sail.Int.toNatChecked (n)) rounding))


noncomputable def decode_frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (Rd : (BitVec 5)) (Rn : (BitVec 5)) (o1 : (BitVec 1)) (sz : (BitVec 1)) (o2 : (BitVec 1)) (U : (BitVec 1)) (Q : (BitVec 1)) : SailM Unit := do
  let d : Int := (BitVec.toNat Rd)
  let n : Int := (BitVec.toNat Rn)
  if (((sz +++ Q) == 0b10#2) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let esize : Int := (Int.shiftl 32 (BitVec.toNat sz))
      let datasize : Int :=
        if ((Q == 1#1) : Bool)
        then 128
        else 64
      let elements : Int :=
        (Int.ediv (Sail.Int.toNatChecked (datasize)) (Sail.Int.toNatChecked (esize)))
      let exact : Bool := false
      let rounding ← (( do (undefined_FPRounding (← occLabel 4310) ()) ) : SailM FPRounding )
      let b__0 := ((U +++ o1) +++ o2)
      let (exact, rounding) ← (( do
        if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__0 2 2)) == (0#1 : (BitVec 1))) : Bool)
        then
          (do
            let w__0 ← (( do (FPDecodeRounding (o1 +++ o2)) ) : SailM FPRounding )
            let rounding := (w__0 : FPRounding)
            (pure ((exact, rounding))))
        else
          (do
            match b__0 with
            | 0b100 =>
              (let rounding : FPRounding := FPRounding_TIEAWAY
              (pure ((exact, rounding))))
            | 0b101 =>
              (do
                (__ArmCertEndOfDecode ())
                sailThrow ((Error_Undefined ())))
            | 0b110 =>
              (do
                let w__1 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__2 ← (( do (FPRoundingMode w__1) ) : SailM FPRounding )
                let rounding := (w__2 : FPRounding)
                let exact : Bool := true
                (pure ((exact, rounding))))
            | _ =>
              (do
                let w__3 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__4 ← (( do (FPRoundingMode w__3) ) : SailM FPRounding )
                let rounding := (w__4 : FPRounding)
                (pure ((exact, rounding))))) ) : SailM (Bool × FPRounding) )
      let rounding := rounding
      (__ArmCertEndOfDecode ())
      (execute_aarch64_instrs_vector_arithmetic_unary_fp16_round (Sail.Int.toNatChecked (d))
        (Sail.Int.toNatChecked (datasize)) elements (Sail.Int.toNatChecked (esize)) exact
        (Sail.Int.toNatChecked (n)) rounding))


noncomputable def decode_frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (Rd : (BitVec 5)) (Rn : (BitVec 5)) (o1 : (BitVec 1)) (o2 : (BitVec 1)) (U : (BitVec 1)) (Q : (BitVec 1)) : SailM Unit := do
  let w__0 ← (( do (HaveFP16Ext ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let d : Int := (BitVec.toNat Rd)
      let n : Int := (BitVec.toNat Rn)
      let esize : Nat := 16
      let datasize : Int :=
        if ((Q == 1#1) : Bool)
        then 128
        else 64
      let elements : Int := (Int.ediv (Sail.Int.toNatChecked (datasize)) esize)
      let exact : Bool := false
      let rounding ← (( do (undefined_FPRounding (← occLabel 4311) ()) ) : SailM FPRounding )
      let b__0 := ((U +++ o1) +++ o2)
      let (exact, rounding) ← (( do
        if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__0 2 2)) == (0#1 : (BitVec 1))) : Bool)
        then
          (do
            let w__1 ← (( do (FPDecodeRounding (o1 +++ o2)) ) : SailM FPRounding )
            let rounding := (w__1 : FPRounding)
            (pure ((exact, rounding))))
        else
          (do
            match b__0 with
            | 0b100 =>
              (let rounding : FPRounding := FPRounding_TIEAWAY
              (pure ((exact, rounding))))
            | 0b101 =>
              (do
                (__ArmCertEndOfDecode ())
                sailThrow ((Error_Undefined ())))
            | 0b110 =>
              (do
                let w__2 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__3 ← (( do (FPRoundingMode w__2) ) : SailM FPRounding )
                let rounding := (w__3 : FPRounding)
                let exact : Bool := true
                (pure ((exact, rounding))))
            | _ =>
              (do
                let w__4 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__5 ← (( do (FPRoundingMode w__4) ) : SailM FPRounding )
                let rounding := (w__5 : FPRounding)
                (pure ((exact, rounding))))) ) : SailM (Bool × FPRounding) )
      let rounding := rounding
      (__ArmCertEndOfDecode ())
      (execute_aarch64_instrs_vector_arithmetic_unary_fp16_round (Sail.Int.toNatChecked (d))
        (Sail.Int.toNatChecked (datasize)) elements esize exact (Sail.Int.toNatChecked (n)) rounding))


noncomputable def decode_frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (Rd : (BitVec 5)) (Rn : (BitVec 5)) (o1 : (BitVec 1)) (sz : (BitVec 1)) (o2 : (BitVec 1)) (U : (BitVec 1)) (Q : (BitVec 1)) : SailM Unit := do
  let d : Int := (BitVec.toNat Rd)
  let n : Int := (BitVec.toNat Rn)
  if (((sz +++ Q) == 0b10#2) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let esize : Int := (Int.shiftl 32 (BitVec.toNat sz))
      let datasize : Int :=
        if ((Q == 1#1) : Bool)
        then 128
        else 64
      let elements : Int :=
        (Int.ediv (Sail.Int.toNatChecked (datasize)) (Sail.Int.toNatChecked (esize)))
      let exact : Bool := false
      let rounding ← (( do (undefined_FPRounding (← occLabel 4312) ()) ) : SailM FPRounding )
      let b__0 := ((U +++ o1) +++ o2)
      let (exact, rounding) ← (( do
        if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__0 2 2)) == (0#1 : (BitVec 1))) : Bool)
        then
          (do
            let w__0 ← (( do (FPDecodeRounding (o1 +++ o2)) ) : SailM FPRounding )
            let rounding := (w__0 : FPRounding)
            (pure ((exact, rounding))))
        else
          (do
            match b__0 with
            | 0b100 =>
              (let rounding : FPRounding := FPRounding_TIEAWAY
              (pure ((exact, rounding))))
            | 0b101 =>
              (do
                (__ArmCertEndOfDecode ())
                sailThrow ((Error_Undefined ())))
            | 0b110 =>
              (do
                let w__1 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__2 ← (( do (FPRoundingMode w__1) ) : SailM FPRounding )
                let rounding := (w__2 : FPRounding)
                let exact : Bool := true
                (pure ((exact, rounding))))
            | _ =>
              (do
                let w__3 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__4 ← (( do (FPRoundingMode w__3) ) : SailM FPRounding )
                let rounding := (w__4 : FPRounding)
                (pure ((exact, rounding))))) ) : SailM (Bool × FPRounding) )
      let rounding := rounding
      (__ArmCertEndOfDecode ())
      (execute_aarch64_instrs_vector_arithmetic_unary_fp16_round (Sail.Int.toNatChecked (d))
        (Sail.Int.toNatChecked (datasize)) elements (Sail.Int.toNatChecked (esize)) exact
        (Sail.Int.toNatChecked (n)) rounding))


noncomputable def decode_frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (Rd : (BitVec 5)) (Rn : (BitVec 5)) (o1 : (BitVec 1)) (o2 : (BitVec 1)) (U : (BitVec 1)) (Q : (BitVec 1)) : SailM Unit := do
  let w__0 ← (( do (HaveFP16Ext ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let d : Int := (BitVec.toNat Rd)
      let n : Int := (BitVec.toNat Rn)
      let esize : Nat := 16
      let datasize : Int :=
        if ((Q == 1#1) : Bool)
        then 128
        else 64
      let elements : Int := (Int.ediv (Sail.Int.toNatChecked (datasize)) esize)
      let exact : Bool := false
      let rounding ← (( do (undefined_FPRounding (← occLabel 4313) ()) ) : SailM FPRounding )
      let b__0 := ((U +++ o1) +++ o2)
      let (exact, rounding) ← (( do
        if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__0 2 2)) == (0#1 : (BitVec 1))) : Bool)
        then
          (do
            let w__1 ← (( do (FPDecodeRounding (o1 +++ o2)) ) : SailM FPRounding )
            let rounding := (w__1 : FPRounding)
            (pure ((exact, rounding))))
        else
          (do
            match b__0 with
            | 0b100 =>
              (let rounding : FPRounding := FPRounding_TIEAWAY
              (pure ((exact, rounding))))
            | 0b101 =>
              (do
                (__ArmCertEndOfDecode ())
                sailThrow ((Error_Undefined ())))
            | 0b110 =>
              (do
                let w__2 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__3 ← (( do (FPRoundingMode w__2) ) : SailM FPRounding )
                let rounding := (w__3 : FPRounding)
                let exact : Bool := true
                (pure ((exact, rounding))))
            | _ =>
              (do
                let w__4 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__5 ← (( do (FPRoundingMode w__4) ) : SailM FPRounding )
                let rounding := (w__5 : FPRounding)
                (pure ((exact, rounding))))) ) : SailM (Bool × FPRounding) )
      let rounding := rounding
      (__ArmCertEndOfDecode ())
      (execute_aarch64_instrs_vector_arithmetic_unary_fp16_round (Sail.Int.toNatChecked (d))
        (Sail.Int.toNatChecked (datasize)) elements esize exact (Sail.Int.toNatChecked (n)) rounding))


noncomputable def decode_frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (Rd : (BitVec 5)) (Rn : (BitVec 5)) (o1 : (BitVec 1)) (sz : (BitVec 1)) (o2 : (BitVec 1)) (U : (BitVec 1)) (Q : (BitVec 1)) : SailM Unit := do
  let d : Int := (BitVec.toNat Rd)
  let n : Int := (BitVec.toNat Rn)
  if (((sz +++ Q) == 0b10#2) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let esize : Int := (Int.shiftl 32 (BitVec.toNat sz))
      let datasize : Int :=
        if ((Q == 1#1) : Bool)
        then 128
        else 64
      let elements : Int :=
        (Int.ediv (Sail.Int.toNatChecked (datasize)) (Sail.Int.toNatChecked (esize)))
      let exact : Bool := false
      let rounding ← (( do (undefined_FPRounding (← occLabel 4314) ()) ) : SailM FPRounding )
      let b__0 := ((U +++ o1) +++ o2)
      let (exact, rounding) ← (( do
        if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__0 2 2)) == (0#1 : (BitVec 1))) : Bool)
        then
          (do
            let w__0 ← (( do (FPDecodeRounding (o1 +++ o2)) ) : SailM FPRounding )
            let rounding := (w__0 : FPRounding)
            (pure ((exact, rounding))))
        else
          (do
            match b__0 with
            | 0b100 =>
              (let rounding : FPRounding := FPRounding_TIEAWAY
              (pure ((exact, rounding))))
            | 0b101 =>
              (do
                (__ArmCertEndOfDecode ())
                sailThrow ((Error_Undefined ())))
            | 0b110 =>
              (do
                let w__1 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__2 ← (( do (FPRoundingMode w__1) ) : SailM FPRounding )
                let rounding := (w__2 : FPRounding)
                let exact : Bool := true
                (pure ((exact, rounding))))
            | _ =>
              (do
                let w__3 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__4 ← (( do (FPRoundingMode w__3) ) : SailM FPRounding )
                let rounding := (w__4 : FPRounding)
                (pure ((exact, rounding))))) ) : SailM (Bool × FPRounding) )
      let rounding := rounding
      (__ArmCertEndOfDecode ())
      (execute_aarch64_instrs_vector_arithmetic_unary_fp16_round (Sail.Int.toNatChecked (d))
        (Sail.Int.toNatChecked (datasize)) elements (Sail.Int.toNatChecked (esize)) exact
        (Sail.Int.toNatChecked (n)) rounding))


noncomputable def decode_frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round (Rd : (BitVec 5)) (Rn : (BitVec 5)) (o1 : (BitVec 1)) (o2 : (BitVec 1)) (U : (BitVec 1)) (Q : (BitVec 1)) : SailM Unit := do
  let w__0 ← (( do (HaveFP16Ext ()) ) : SailM Bool )
  if ((! w__0) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let d : Int := (BitVec.toNat Rd)
      let n : Int := (BitVec.toNat Rn)
      let esize : Nat := 16
      let datasize : Int :=
        if ((Q == 1#1) : Bool)
        then 128
        else 64
      let elements : Int := (Int.ediv (Sail.Int.toNatChecked (datasize)) esize)
      let exact : Bool := false
      let rounding ← (( do (undefined_FPRounding (← occLabel 4315) ()) ) : SailM FPRounding )
      let b__0 := ((U +++ o1) +++ o2)
      let (exact, rounding) ← (( do
        if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__0 2 2)) == (0#1 : (BitVec 1))) : Bool)
        then
          (do
            let w__1 ← (( do (FPDecodeRounding (o1 +++ o2)) ) : SailM FPRounding )
            let rounding := (w__1 : FPRounding)
            (pure ((exact, rounding))))
        else
          (do
            match b__0 with
            | 0b100 =>
              (let rounding : FPRounding := FPRounding_TIEAWAY
              (pure ((exact, rounding))))
            | 0b101 =>
              (do
                (__ArmCertEndOfDecode ())
                sailThrow ((Error_Undefined ())))
            | 0b110 =>
              (do
                let w__2 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__3 ← (( do (FPRoundingMode w__2) ) : SailM FPRounding )
                let rounding := (w__3 : FPRounding)
                let exact : Bool := true
                (pure ((exact, rounding))))
            | _ =>
              (do
                let w__4 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__5 ← (( do (FPRoundingMode w__4) ) : SailM FPRounding )
                let rounding := (w__5 : FPRounding)
                (pure ((exact, rounding))))) ) : SailM (Bool × FPRounding) )
      let rounding := rounding
      (__ArmCertEndOfDecode ())
      (execute_aarch64_instrs_vector_arithmetic_unary_fp16_round (Sail.Int.toNatChecked (d))
        (Sail.Int.toNatChecked (datasize)) elements esize exact (Sail.Int.toNatChecked (n)) rounding))


noncomputable def decode_frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round (Rd : (BitVec 5)) (Rn : (BitVec 5)) (o1 : (BitVec 1)) (sz : (BitVec 1)) (o2 : (BitVec 1)) (U : (BitVec 1)) (Q : (BitVec 1)) : SailM Unit := do
  let d : Int := (BitVec.toNat Rd)
  let n : Int := (BitVec.toNat Rn)
  if (((sz +++ Q) == 0b10#2) : Bool)
  then
    (do
      (__ArmCertEndOfDecode ())
      sailThrow ((Error_Undefined ())))
  else
    (do
      let esize : Int := (Int.shiftl 32 (BitVec.toNat sz))
      let datasize : Int :=
        if ((Q == 1#1) : Bool)
        then 128
        else 64
      let elements : Int :=
        (Int.ediv (Sail.Int.toNatChecked (datasize)) (Sail.Int.toNatChecked (esize)))
      let exact : Bool := false
      let rounding ← (( do (undefined_FPRounding (← occLabel 4316) ()) ) : SailM FPRounding )
      let b__0 := ((U +++ o1) +++ o2)
      let (exact, rounding) ← (( do
        if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__0 2 2)) == (0#1 : (BitVec 1))) : Bool)
        then
          (do
            let w__0 ← (( do (FPDecodeRounding (o1 +++ o2)) ) : SailM FPRounding )
            let rounding := (w__0 : FPRounding)
            (pure ((exact, rounding))))
        else
          (do
            match b__0 with
            | 0b100 =>
              (let rounding : FPRounding := FPRounding_TIEAWAY
              (pure ((exact, rounding))))
            | 0b101 =>
              (do
                (__ArmCertEndOfDecode ())
                sailThrow ((Error_Undefined ())))
            | 0b110 =>
              (do
                let w__1 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__2 ← (( do (FPRoundingMode w__1) ) : SailM FPRounding )
                let rounding := (w__2 : FPRounding)
                let exact : Bool := true
                (pure ((exact, rounding))))
            | _ =>
              (do
                let w__3 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
                let w__4 ← (( do (FPRoundingMode w__3) ) : SailM FPRounding )
                let rounding := (w__4 : FPRounding)
                (pure ((exact, rounding))))) ) : SailM (Bool × FPRounding) )
      let rounding := rounding
      (__ArmCertEndOfDecode ())
      (execute_aarch64_instrs_vector_arithmetic_unary_fp16_round (Sail.Int.toNatChecked (d))
        (Sail.Int.toNatChecked (datasize)) elements (Sail.Int.toNatChecked (esize)) exact
        (Sail.Int.toNatChecked (n)) rounding))


noncomputable def decode_frinta_float_aarch64_instrs_float_arithmetic_round_frint (Rd : (BitVec 5)) (Rn : (BitVec 5)) (rmode : (BitVec 3)) (ftype : (BitVec 2)) : SailM Unit := do
  let d : Int := (BitVec.toNat Rd)
  let n : Int := (BitVec.toNat Rn)
  let esize : Int := 16
  let esize ← (( do
    match ftype with
    | 0b00 => (pure (32))
    | 0b01 => (pure (64))
    | 0b10 =>
      (do
        (__ArmCertEndOfDecode ())
        sailThrow ((Error_Undefined ())))
    | _ =>
      (do
        let w__0 ← (( do (HaveFP16Ext ()) ) : SailM Bool )
        if (w__0 : Bool)
        then (pure (16))
        else
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((Error_Undefined ())))) ) : SailM Int )
  let esize : Int := esize
  let exact : Bool := false
  let rounding ← (( do (undefined_FPRounding (← occLabel 4317) ()) ) : SailM FPRounding )
  let b__0 := rmode
  let (exact, rounding) ← (( do
    if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__0 2 2)) == (0#1 : (BitVec 1))) : Bool)
    then
      (do
        let w__1 ← (( do (FPDecodeRounding (Sail.BitVec.extractLsb rmode 1 0)) ) : SailM
          FPRounding )
        let rounding := (w__1 : FPRounding)
        (pure ((exact, rounding))))
    else
      (do
        match b__0 with
        | 0b100 =>
          (let rounding : FPRounding := FPRounding_TIEAWAY
          (pure ((exact, rounding))))
        | 0b101 =>
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((Error_Undefined ())))
        | 0b110 =>
          (do
            let w__2 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
            let w__3 ← (( do (FPRoundingMode w__2) ) : SailM FPRounding )
            let rounding := (w__3 : FPRounding)
            let exact : Bool := true
            (pure ((exact, rounding))))
        | _ =>
          (do
            let w__4 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
            let w__5 ← (( do (FPRoundingMode w__4) ) : SailM FPRounding )
            let rounding := (w__5 : FPRounding)
            (pure ((exact, rounding))))) ) : SailM (Bool × FPRounding) )
  let rounding := rounding
  (__ArmCertEndOfDecode ())
  (execute_aarch64_instrs_float_arithmetic_round_frint (Sail.Int.toNatChecked (d))
    (Sail.Int.toNatChecked (esize)) exact (Sail.Int.toNatChecked (n)) rounding)


noncomputable def decode_frinti_float_aarch64_instrs_float_arithmetic_round_frint (Rd : (BitVec 5)) (Rn : (BitVec 5)) (rmode : (BitVec 3)) (ftype : (BitVec 2)) : SailM Unit := do
  let d : Int := (BitVec.toNat Rd)
  let n : Int := (BitVec.toNat Rn)
  let esize : Int := 16
  let esize ← (( do
    match ftype with
    | 0b00 => (pure (32))
    | 0b01 => (pure (64))
    | 0b10 =>
      (do
        (__ArmCertEndOfDecode ())
        sailThrow ((Error_Undefined ())))
    | _ =>
      (do
        let w__0 ← (( do (HaveFP16Ext ()) ) : SailM Bool )
        if (w__0 : Bool)
        then (pure (16))
        else
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((Error_Undefined ())))) ) : SailM Int )
  let esize : Int := esize
  let exact : Bool := false
  let rounding ← (( do (undefined_FPRounding (← occLabel 4318) ()) ) : SailM FPRounding )
  let b__0 := rmode
  let (exact, rounding) ← (( do
    if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__0 2 2)) == (0#1 : (BitVec 1))) : Bool)
    then
      (do
        let w__1 ← (( do (FPDecodeRounding (Sail.BitVec.extractLsb rmode 1 0)) ) : SailM
          FPRounding )
        let rounding := (w__1 : FPRounding)
        (pure ((exact, rounding))))
    else
      (do
        match b__0 with
        | 0b100 =>
          (let rounding : FPRounding := FPRounding_TIEAWAY
          (pure ((exact, rounding))))
        | 0b101 =>
          (do
            (__ArmCertEndOfDecode ())
            sailThrow ((Error_Undefined ())))
        | 0b110 =>
          (do
            let w__2 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
            let w__3 ← (( do (FPRoundingMode w__2) ) : SailM FPRounding )
            let rounding := (w__3 : FPRounding)
            let exact : Bool := true
            (pure ((exact, rounding))))
        | _ =>
          (do
            let w__4 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
            let w__5 ← (( do (FPRoundingMode w__4) ) : SailM FPRounding )
            let rounding := (w__5 : FPRounding)
            (pure ((exact, rounding))))) ) : SailM (Bool × FPRounding) )
  let rounding := rounding
  (__ArmCertEndOfDecode ())
  (execute_aarch64_instrs_float_arithmetic_round_frint (Sail.Int.toNatChecked (d))
    (Sail.Int.toNatChecked (esize)) exact (Sail.Int.toNatChecked (n)) rounding)


end ArmFull.Functions
