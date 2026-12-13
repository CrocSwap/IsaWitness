module public import Sail
public import ArmFull.Defs
public import ArmFull.SpecializationV1
public import ArmFull.AbstractReal
public import ArmFull.ArmExtrasFork
public import ArmFull.Fn.M0124
public import ArmFull.Fn.M1060 set_option backward.proofsInPublic true @[expose] public section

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

noncomputable def decode_aarch32_instrs_VSHRN_A1enc_A_txt (D : (BitVec 1)) (imm6 : (BitVec 6)) (Vd : (BitVec 4)) (M : (BitVec 1)) (Vm : (BitVec 4)) : SailM Unit := do
  let w__0 ← (( do (ConditionPassed ()) ) : SailM Bool )
  if (w__0 : Bool)
  then
    (do
      if ((let b__0 := imm6
         (if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__0 5 3)) == (0b000#3 : (BitVec 3))) : Bool)
         then true
         else false : Bool)) : Bool)
      then sailThrow ((Error_See "Related encodings"))
      else (pure (()))
      if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access Vm 0)])) == 1#1) : Bool)
      then sailThrow ((Error_Undefined ()))
      else (pure (()))
      let esize : Int := 8
      let elements : Int := 2
      let shift_amount ← (( do (undefined_int_at (← occLabel 3739) ()) ) : SailM Int )
      let b__1 := imm6
      let (elements, esize, shift_amount) : (Int × Int × Int) :=
        if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__1 5 3)) == (0b001#3 : (BitVec 3))) : Bool)
        then
          (let esize : Int := 8
          let elements : Int := 8
          let shift_amount : Int := (16 -i (BitVec.toNat imm6))
          (elements, esize, shift_amount))
        else
          (let (elements, esize, shift_amount) : (Int × Int × Int) :=
            if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__1 5 4)) == (0b01#2 : (BitVec 2))) : Bool)
            then
              (let esize : Int := 16
              let elements : Int := 4
              let shift_amount : Int := (32 -i (BitVec.toNat imm6))
              (elements, esize, shift_amount))
            else
              (let (elements, esize, shift_amount) : (Int × Int × Int) :=
                if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__1 5 5)) == (1#1 : (BitVec 1))) : Bool)
                then
                  (let esize : Int := 32
                  let elements : Int := 2
                  let shift_amount : Int := (64 -i (BitVec.toNat imm6))
                  (elements, esize, shift_amount))
                else (elements, esize, shift_amount)
              (elements, esize, shift_amount))
          (elements, esize, shift_amount))
      let shift_amount : Int := shift_amount
      let esize : Int := esize
      let elements : Int := elements
      let d : Int := (BitVec.toNat (D +++ Vd))
      let m : Int := (BitVec.toNat (M +++ Vm))
      (execute_aarch32_instrs_VSHRN_Op_A_txt (Sail.Int.toNatChecked (d))
        (Sail.Int.toNatChecked (elements)) (Sail.Int.toNatChecked (esize))
        (Sail.Int.toNatChecked (m)) shift_amount))
  else (pure (()))


noncomputable def decode_aarch32_instrs_VSHRN_T1enc_A_txt (D : (BitVec 1)) (imm6 : (BitVec 6)) (Vd : (BitVec 4)) (M : (BitVec 1)) (Vm : (BitVec 4)) : SailM Unit := do
  let w__0 ← (( do (ConditionPassed ()) ) : SailM Bool )
  if (w__0 : Bool)
  then
    (do
      if ((let b__0 := imm6
         (if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__0 5 3)) == (0b000#3 : (BitVec 3))) : Bool)
         then true
         else false : Bool)) : Bool)
      then sailThrow ((Error_See "Related encodings"))
      else (pure (()))
      if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access Vm 0)])) == 1#1) : Bool)
      then sailThrow ((Error_Undefined ()))
      else (pure (()))
      let esize : Int := 8
      let elements : Int := 2
      let shift_amount ← (( do (undefined_int_at (← occLabel 3740) ()) ) : SailM Int )
      let b__1 := imm6
      let (elements, esize, shift_amount) : (Int × Int × Int) :=
        if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__1 5 3)) == (0b001#3 : (BitVec 3))) : Bool)
        then
          (let esize : Int := 8
          let elements : Int := 8
          let shift_amount : Int := (16 -i (BitVec.toNat imm6))
          (elements, esize, shift_amount))
        else
          (let (elements, esize, shift_amount) : (Int × Int × Int) :=
            if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__1 5 4)) == (0b01#2 : (BitVec 2))) : Bool)
            then
              (let esize : Int := 16
              let elements : Int := 4
              let shift_amount : Int := (32 -i (BitVec.toNat imm6))
              (elements, esize, shift_amount))
            else
              (let (elements, esize, shift_amount) : (Int × Int × Int) :=
                if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__1 5 5)) == (1#1 : (BitVec 1))) : Bool)
                then
                  (let esize : Int := 32
                  let elements : Int := 2
                  let shift_amount : Int := (64 -i (BitVec.toNat imm6))
                  (elements, esize, shift_amount))
                else (elements, esize, shift_amount)
              (elements, esize, shift_amount))
          (elements, esize, shift_amount))
      let shift_amount : Int := shift_amount
      let esize : Int := esize
      let elements : Int := elements
      let d : Int := (BitVec.toNat (D +++ Vd))
      let m : Int := (BitVec.toNat (M +++ Vm))
      (execute_aarch32_instrs_VSHRN_Op_A_txt (Sail.Int.toNatChecked (d))
        (Sail.Int.toNatChecked (elements)) (Sail.Int.toNatChecked (esize))
        (Sail.Int.toNatChecked (m)) shift_amount))
  else (pure (()))


noncomputable def decode_aarch32_instrs_VSLI_A1enc_A_txt (D : (BitVec 1)) (imm6 : (BitVec 6)) (Vd : (BitVec 4)) (L : (BitVec 1)) (Q : (BitVec 1)) (M : (BitVec 1)) (Vm : (BitVec 4)) : SailM Unit := do
  let w__0 ← (( do (ConditionPassed ()) ) : SailM Bool )
  if (w__0 : Bool)
  then
    (do
      if ((let b__0 := (L +++ imm6)
         (if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb b__0 6 3)) == (0x0#4 : (BitVec 4))) : Bool)
         then true
         else false : Bool)) : Bool)
      then sailThrow ((Error_See "Related encodings"))
      else (pure (()))
      if (((Q == 1#1) && (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access Vd 0)])) == 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   Vm 0)])) == 1#1))) : Bool)
      then sailThrow ((Error_Undefined ()))
      else (pure (()))
      let esize : Int := 8
      let elements : Int := 1
      let shift_amount ← (( do (undefined_int_at (← occLabel 3742) ()) ) : SailM Int )
      let b__1 := (L +++ imm6)
      let (elements, esize, shift_amount) : (Int × Int × Int) :=
        if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb b__1 6 3)) == (0x1#4 : (BitVec 4))) : Bool)
        then
          (let esize : Int := 8
          let elements : Int := 8
          let shift_amount : Int := ((BitVec.toNat imm6) -i 8)
          (elements, esize, shift_amount))
        else
          (let (elements, esize, shift_amount) : (Int × Int × Int) :=
            if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__1 6 4)) == (0b001#3 : (BitVec 3))) : Bool)
            then
              (let esize : Int := 16
              let elements : Int := 4
              let shift_amount : Int := ((BitVec.toNat imm6) -i 16)
              (elements, esize, shift_amount))
            else
              (let (elements, esize, shift_amount) : (Int × Int × Int) :=
                if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__1 6 5)) == (0b01#2 : (BitVec 2))) : Bool)
                then
                  (let esize : Int := 32
                  let elements : Int := 2
                  let shift_amount : Int := ((BitVec.toNat imm6) -i 32)
                  (elements, esize, shift_amount))
                else
                  (let (elements, esize, shift_amount) : (Int × Int × Int) :=
                    if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__1 6 6)) == (1#1 : (BitVec 1))) : Bool)
                    then
                      (let esize : Int := 64
                      let elements : Int := 1
                      let shift_amount : Int := (BitVec.toNat imm6)
                      (elements, esize, shift_amount))
                    else (elements, esize, shift_amount)
                  (elements, esize, shift_amount))
              (elements, esize, shift_amount))
          (elements, esize, shift_amount))
      let shift_amount : Int := shift_amount
      let esize : Int := esize
      let elements : Int := elements
      let d : Int := (BitVec.toNat (D +++ Vd))
      let m : Int := (BitVec.toNat (M +++ Vm))
      let regs : Int :=
        if ((Q == 0#1) : Bool)
        then 1
        else 2
      match esize with
      | 8 =>
        (do
          (execute_aarch32_instrs_VSLI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 8 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | 16 =>
        (do
          (execute_aarch32_instrs_VSLI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 16 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | 32 =>
        (do
          (execute_aarch32_instrs_VSLI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 32 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | 64 =>
        (do
          (execute_aarch32_instrs_VSLI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 64 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | _ =>
        (do
          ArmFull.assert false "sail-inputs/14-instrs32.sail:36729.26-36729.27"
          throw Error.Exit))
  else (pure (()))


noncomputable def decode_aarch32_instrs_VSLI_T1enc_A_txt (D : (BitVec 1)) (imm6 : (BitVec 6)) (Vd : (BitVec 4)) (L : (BitVec 1)) (Q : (BitVec 1)) (M : (BitVec 1)) (Vm : (BitVec 4)) : SailM Unit := do
  let w__0 ← (( do (ConditionPassed ()) ) : SailM Bool )
  if (w__0 : Bool)
  then
    (do
      if ((let b__0 := (L +++ imm6)
         (if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb b__0 6 3)) == (0x0#4 : (BitVec 4))) : Bool)
         then true
         else false : Bool)) : Bool)
      then sailThrow ((Error_See "Related encodings"))
      else (pure (()))
      if (((Q == 1#1) && (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access Vd 0)])) == 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   Vm 0)])) == 1#1))) : Bool)
      then sailThrow ((Error_Undefined ()))
      else (pure (()))
      let esize : Int := 8
      let elements : Int := 1
      let shift_amount ← (( do (undefined_int_at (← occLabel 3743) ()) ) : SailM Int )
      let b__1 := (L +++ imm6)
      let (elements, esize, shift_amount) : (Int × Int × Int) :=
        if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb b__1 6 3)) == (0x1#4 : (BitVec 4))) : Bool)
        then
          (let esize : Int := 8
          let elements : Int := 8
          let shift_amount : Int := ((BitVec.toNat imm6) -i 8)
          (elements, esize, shift_amount))
        else
          (let (elements, esize, shift_amount) : (Int × Int × Int) :=
            if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__1 6 4)) == (0b001#3 : (BitVec 3))) : Bool)
            then
              (let esize : Int := 16
              let elements : Int := 4
              let shift_amount : Int := ((BitVec.toNat imm6) -i 16)
              (elements, esize, shift_amount))
            else
              (let (elements, esize, shift_amount) : (Int × Int × Int) :=
                if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__1 6 5)) == (0b01#2 : (BitVec 2))) : Bool)
                then
                  (let esize : Int := 32
                  let elements : Int := 2
                  let shift_amount : Int := ((BitVec.toNat imm6) -i 32)
                  (elements, esize, shift_amount))
                else
                  (let (elements, esize, shift_amount) : (Int × Int × Int) :=
                    if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__1 6 6)) == (1#1 : (BitVec 1))) : Bool)
                    then
                      (let esize : Int := 64
                      let elements : Int := 1
                      let shift_amount : Int := (BitVec.toNat imm6)
                      (elements, esize, shift_amount))
                    else (elements, esize, shift_amount)
                  (elements, esize, shift_amount))
              (elements, esize, shift_amount))
          (elements, esize, shift_amount))
      let shift_amount : Int := shift_amount
      let esize : Int := esize
      let elements : Int := elements
      let d : Int := (BitVec.toNat (D +++ Vd))
      let m : Int := (BitVec.toNat (M +++ Vm))
      let regs : Int :=
        if ((Q == 0#1) : Bool)
        then 1
        else 2
      match esize with
      | 8 =>
        (do
          (execute_aarch32_instrs_VSLI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 8 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | 16 =>
        (do
          (execute_aarch32_instrs_VSLI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 16 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | 32 =>
        (do
          (execute_aarch32_instrs_VSLI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 32 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | 64 =>
        (do
          (execute_aarch32_instrs_VSLI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 64 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | _ =>
        (do
          ArmFull.assert false "sail-inputs/14-instrs32.sail:36807.26-36807.27"
          throw Error.Exit))
  else (pure (()))


noncomputable def decode_aarch32_instrs_VSRA_A1enc_A_txt (U : (BitVec 1)) (D : (BitVec 1)) (imm6 : (BitVec 6)) (Vd : (BitVec 4)) (L : (BitVec 1)) (Q : (BitVec 1)) (M : (BitVec 1)) (Vm : (BitVec 4)) : SailM Unit := do
  let w__0 ← (( do (ConditionPassed ()) ) : SailM Bool )
  if (w__0 : Bool)
  then
    (do
      if ((let b__0 := (L +++ imm6)
         (if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb b__0 6 3)) == (0x0#4 : (BitVec 4))) : Bool)
         then true
         else false : Bool)) : Bool)
      then sailThrow ((Error_See "Related encodings"))
      else (pure (()))
      if (((Q == 1#1) && (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access Vd 0)])) == 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   Vm 0)])) == 1#1))) : Bool)
      then sailThrow ((Error_Undefined ()))
      else (pure (()))
      let esize : Int := 8
      let elements : Int := 1
      let shift_amount ← (( do (undefined_int_at (← occLabel 3749) ()) ) : SailM Int )
      let b__1 := (L +++ imm6)
      let (elements, esize, shift_amount) : (Int × Int × Int) :=
        if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb b__1 6 3)) == (0x1#4 : (BitVec 4))) : Bool)
        then
          (let esize : Int := 8
          let elements : Int := 8
          let shift_amount : Int := (16 -i (BitVec.toNat imm6))
          (elements, esize, shift_amount))
        else
          (let (elements, esize, shift_amount) : (Int × Int × Int) :=
            if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__1 6 4)) == (0b001#3 : (BitVec 3))) : Bool)
            then
              (let esize : Int := 16
              let elements : Int := 4
              let shift_amount : Int := (32 -i (BitVec.toNat imm6))
              (elements, esize, shift_amount))
            else
              (let (elements, esize, shift_amount) : (Int × Int × Int) :=
                if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__1 6 5)) == (0b01#2 : (BitVec 2))) : Bool)
                then
                  (let esize : Int := 32
                  let elements : Int := 2
                  let shift_amount : Int := (64 -i (BitVec.toNat imm6))
                  (elements, esize, shift_amount))
                else
                  (let (elements, esize, shift_amount) : (Int × Int × Int) :=
                    if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__1 6 6)) == (1#1 : (BitVec 1))) : Bool)
                    then
                      (let esize : Int := 64
                      let elements : Int := 1
                      let shift_amount : Int := (64 -i (BitVec.toNat imm6))
                      (elements, esize, shift_amount))
                    else (elements, esize, shift_amount)
                  (elements, esize, shift_amount))
              (elements, esize, shift_amount))
          (elements, esize, shift_amount))
      let shift_amount : Int := shift_amount
      let esize : Int := esize
      let elements : Int := elements
      let is_unsigned : Bool := (U == 1#1)
      let d : Int := (BitVec.toNat (D +++ Vd))
      let m : Int := (BitVec.toNat (M +++ Vm))
      let regs : Int :=
        if ((Q == 0#1) : Bool)
        then 1
        else 2
      match esize with
      | 8 =>
        (do
          (execute_aarch32_instrs_VSRA_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 8 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount is_unsigned))
      | 16 =>
        (do
          (execute_aarch32_instrs_VSRA_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 16 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount is_unsigned))
      | 32 =>
        (do
          (execute_aarch32_instrs_VSRA_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 32 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount is_unsigned))
      | 64 =>
        (do
          (execute_aarch32_instrs_VSRA_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 64 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount is_unsigned))
      | _ =>
        (do
          ArmFull.assert false "sail-inputs/14-instrs32.sail:37028.26-37028.27"
          throw Error.Exit))
  else (pure (()))


noncomputable def decode_aarch32_instrs_VSRA_T1enc_A_txt (U : (BitVec 1)) (D : (BitVec 1)) (imm6 : (BitVec 6)) (Vd : (BitVec 4)) (L : (BitVec 1)) (Q : (BitVec 1)) (M : (BitVec 1)) (Vm : (BitVec 4)) : SailM Unit := do
  let w__0 ← (( do (ConditionPassed ()) ) : SailM Bool )
  if (w__0 : Bool)
  then
    (do
      if ((let b__0 := (L +++ imm6)
         (if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb b__0 6 3)) == (0x0#4 : (BitVec 4))) : Bool)
         then true
         else false : Bool)) : Bool)
      then sailThrow ((Error_See "Related encodings"))
      else (pure (()))
      if (((Q == 1#1) && (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access Vd 0)])) == 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   Vm 0)])) == 1#1))) : Bool)
      then sailThrow ((Error_Undefined ()))
      else (pure (()))
      let esize : Int := 8
      let elements : Int := 1
      let shift_amount ← (( do (undefined_int_at (← occLabel 3750) ()) ) : SailM Int )
      let b__1 := (L +++ imm6)
      let (elements, esize, shift_amount) : (Int × Int × Int) :=
        if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb b__1 6 3)) == (0x1#4 : (BitVec 4))) : Bool)
        then
          (let esize : Int := 8
          let elements : Int := 8
          let shift_amount : Int := (16 -i (BitVec.toNat imm6))
          (elements, esize, shift_amount))
        else
          (let (elements, esize, shift_amount) : (Int × Int × Int) :=
            if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__1 6 4)) == (0b001#3 : (BitVec 3))) : Bool)
            then
              (let esize : Int := 16
              let elements : Int := 4
              let shift_amount : Int := (32 -i (BitVec.toNat imm6))
              (elements, esize, shift_amount))
            else
              (let (elements, esize, shift_amount) : (Int × Int × Int) :=
                if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__1 6 5)) == (0b01#2 : (BitVec 2))) : Bool)
                then
                  (let esize : Int := 32
                  let elements : Int := 2
                  let shift_amount : Int := (64 -i (BitVec.toNat imm6))
                  (elements, esize, shift_amount))
                else
                  (let (elements, esize, shift_amount) : (Int × Int × Int) :=
                    if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__1 6 6)) == (1#1 : (BitVec 1))) : Bool)
                    then
                      (let esize : Int := 64
                      let elements : Int := 1
                      let shift_amount : Int := (64 -i (BitVec.toNat imm6))
                      (elements, esize, shift_amount))
                    else (elements, esize, shift_amount)
                  (elements, esize, shift_amount))
              (elements, esize, shift_amount))
          (elements, esize, shift_amount))
      let shift_amount : Int := shift_amount
      let esize : Int := esize
      let elements : Int := elements
      let is_unsigned : Bool := (U == 1#1)
      let d : Int := (BitVec.toNat (D +++ Vd))
      let m : Int := (BitVec.toNat (M +++ Vm))
      let regs : Int :=
        if ((Q == 0#1) : Bool)
        then 1
        else 2
      match esize with
      | 8 =>
        (do
          (execute_aarch32_instrs_VSRA_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 8 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount is_unsigned))
      | 16 =>
        (do
          (execute_aarch32_instrs_VSRA_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 16 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount is_unsigned))
      | 32 =>
        (do
          (execute_aarch32_instrs_VSRA_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 32 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount is_unsigned))
      | 64 =>
        (do
          (execute_aarch32_instrs_VSRA_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 64 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount is_unsigned))
      | _ =>
        (do
          ArmFull.assert false "sail-inputs/14-instrs32.sail:37108.26-37108.27"
          throw Error.Exit))
  else (pure (()))


noncomputable def decode_aarch32_instrs_VSRI_A1enc_A_txt (D : (BitVec 1)) (imm6 : (BitVec 6)) (Vd : (BitVec 4)) (L : (BitVec 1)) (Q : (BitVec 1)) (M : (BitVec 1)) (Vm : (BitVec 4)) : SailM Unit := do
  let w__0 ← (( do (ConditionPassed ()) ) : SailM Bool )
  if (w__0 : Bool)
  then
    (do
      if ((let b__0 := (L +++ imm6)
         (if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb b__0 6 3)) == (0x0#4 : (BitVec 4))) : Bool)
         then true
         else false : Bool)) : Bool)
      then sailThrow ((Error_See "Related encodings"))
      else (pure (()))
      if (((Q == 1#1) && (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access Vd 0)])) == 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   Vm 0)])) == 1#1))) : Bool)
      then sailThrow ((Error_Undefined ()))
      else (pure (()))
      let esize : Int := 8
      let elements : Int := 1
      let shift_amount ← (( do (undefined_int_at (← occLabel 3752) ()) ) : SailM Int )
      let b__1 := (L +++ imm6)
      let (elements, esize, shift_amount) : (Int × Int × Int) :=
        if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb b__1 6 3)) == (0x1#4 : (BitVec 4))) : Bool)
        then
          (let esize : Int := 8
          let elements : Int := 8
          let shift_amount : Int := (16 -i (BitVec.toNat imm6))
          (elements, esize, shift_amount))
        else
          (let (elements, esize, shift_amount) : (Int × Int × Int) :=
            if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__1 6 4)) == (0b001#3 : (BitVec 3))) : Bool)
            then
              (let esize : Int := 16
              let elements : Int := 4
              let shift_amount : Int := (32 -i (BitVec.toNat imm6))
              (elements, esize, shift_amount))
            else
              (let (elements, esize, shift_amount) : (Int × Int × Int) :=
                if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__1 6 5)) == (0b01#2 : (BitVec 2))) : Bool)
                then
                  (let esize : Int := 32
                  let elements : Int := 2
                  let shift_amount : Int := (64 -i (BitVec.toNat imm6))
                  (elements, esize, shift_amount))
                else
                  (let (elements, esize, shift_amount) : (Int × Int × Int) :=
                    if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__1 6 6)) == (1#1 : (BitVec 1))) : Bool)
                    then
                      (let esize : Int := 64
                      let elements : Int := 1
                      let shift_amount : Int := (64 -i (BitVec.toNat imm6))
                      (elements, esize, shift_amount))
                    else (elements, esize, shift_amount)
                  (elements, esize, shift_amount))
              (elements, esize, shift_amount))
          (elements, esize, shift_amount))
      let shift_amount : Int := shift_amount
      let esize : Int := esize
      let elements : Int := elements
      let d : Int := (BitVec.toNat (D +++ Vd))
      let m : Int := (BitVec.toNat (M +++ Vm))
      let regs : Int :=
        if ((Q == 0#1) : Bool)
        then 1
        else 2
      match esize with
      | 8 =>
        (do
          (execute_aarch32_instrs_VSRI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 8 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | 16 =>
        (do
          (execute_aarch32_instrs_VSRI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 16 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | 32 =>
        (do
          (execute_aarch32_instrs_VSRI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 32 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | 64 =>
        (do
          (execute_aarch32_instrs_VSRI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 64 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | _ =>
        (do
          ArmFull.assert false "sail-inputs/14-instrs32.sail:37204.26-37204.27"
          throw Error.Exit))
  else (pure (()))


noncomputable def decode_aarch32_instrs_VSRI_T1enc_A_txt (D : (BitVec 1)) (imm6 : (BitVec 6)) (Vd : (BitVec 4)) (L : (BitVec 1)) (Q : (BitVec 1)) (M : (BitVec 1)) (Vm : (BitVec 4)) : SailM Unit := do
  let w__0 ← (( do (ConditionPassed ()) ) : SailM Bool )
  if (w__0 : Bool)
  then
    (do
      if ((let b__0 := (L +++ imm6)
         (if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb b__0 6 3)) == (0x0#4 : (BitVec 4))) : Bool)
         then true
         else false : Bool)) : Bool)
      then sailThrow ((Error_See "Related encodings"))
      else (pure (()))
      if (((Q == 1#1) && (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access Vd 0)])) == 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   Vm 0)])) == 1#1))) : Bool)
      then sailThrow ((Error_Undefined ()))
      else (pure (()))
      let esize : Int := 8
      let elements : Int := 1
      let shift_amount ← (( do (undefined_int_at (← occLabel 3753) ()) ) : SailM Int )
      let b__1 := (L +++ imm6)
      let (elements, esize, shift_amount) : (Int × Int × Int) :=
        if (((Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb b__1 6 3)) == (0x1#4 : (BitVec 4))) : Bool)
        then
          (let esize : Int := 8
          let elements : Int := 8
          let shift_amount : Int := (16 -i (BitVec.toNat imm6))
          (elements, esize, shift_amount))
        else
          (let (elements, esize, shift_amount) : (Int × Int × Int) :=
            if (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__1 6 4)) == (0b001#3 : (BitVec 3))) : Bool)
            then
              (let esize : Int := 16
              let elements : Int := 4
              let shift_amount : Int := (32 -i (BitVec.toNat imm6))
              (elements, esize, shift_amount))
            else
              (let (elements, esize, shift_amount) : (Int × Int × Int) :=
                if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb b__1 6 5)) == (0b01#2 : (BitVec 2))) : Bool)
                then
                  (let esize : Int := 32
                  let elements : Int := 2
                  let shift_amount : Int := (64 -i (BitVec.toNat imm6))
                  (elements, esize, shift_amount))
                else
                  (let (elements, esize, shift_amount) : (Int × Int × Int) :=
                    if (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb b__1 6 6)) == (1#1 : (BitVec 1))) : Bool)
                    then
                      (let esize : Int := 64
                      let elements : Int := 1
                      let shift_amount : Int := (64 -i (BitVec.toNat imm6))
                      (elements, esize, shift_amount))
                    else (elements, esize, shift_amount)
                  (elements, esize, shift_amount))
              (elements, esize, shift_amount))
          (elements, esize, shift_amount))
      let shift_amount : Int := shift_amount
      let esize : Int := esize
      let elements : Int := elements
      let d : Int := (BitVec.toNat (D +++ Vd))
      let m : Int := (BitVec.toNat (M +++ Vm))
      let regs : Int :=
        if ((Q == 0#1) : Bool)
        then 1
        else 2
      match esize with
      | 8 =>
        (do
          (execute_aarch32_instrs_VSRI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 8 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | 16 =>
        (do
          (execute_aarch32_instrs_VSRI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 16 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | 32 =>
        (do
          (execute_aarch32_instrs_VSRI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 32 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | 64 =>
        (do
          (execute_aarch32_instrs_VSRI_Op_A_txt (Sail.Int.toNatChecked (d))
            (Sail.Int.toNatChecked (elements)) 64 (Sail.Int.toNatChecked (m))
            (Sail.Int.toNatChecked (regs)) shift_amount))
      | _ =>
        (do
          ArmFull.assert false "sail-inputs/14-instrs32.sail:37282.26-37282.27"
          throw Error.Exit))
  else (pure (()))


end ArmFull.Functions
