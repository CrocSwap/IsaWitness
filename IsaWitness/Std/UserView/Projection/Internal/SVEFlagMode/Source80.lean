/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Projection.Internal.SVEFlagMode.Core
import all IsaWitness.Std.UserView.Projection.Internal.SVEFlagMode.Core
public section
namespace IsaWitness.Std.UserView.SVEFlagMode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core.SuccessFrame
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3700000
set_option Elab.async false
open Sail
open Sail.ConcurrencyInterfaceV1
open ConcurrencyInterfaceV1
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

noncomputable def SVEFlags_WHILEHS_PN_RR__ (VL : Nat) (d : Nat) (esize : Nat) (invert : Bool) (m : Nat) (n : Nat) (op : SVECmp) (rsize : Nat) (is_unsigned : Bool) (width : Nat) : SailM Unit := do
  let w__0 ← (( do (HaveSVE2p1 ()) ) : SailM Bool )
  if (w__0 : Bool)
  then
    (do
      (CheckSVEEnabled ()))
  else
    (do
      (CheckStreamingSVEEnabled ()))
  let VL : Nat := VL
  let PL : Nat := (Sail.Int.toNatChecked ((Int.ediv VL 8)))
  let elements : Nat := (Sail.Int.toNatChecked ((width *i (Int.ediv VL esize))))
  let operand1 ← (( do ((Sail.BitVec.castWidth ) <$> (X_read n rsize)) ) : SailM (BitVec rsize) )
  let operand2 ← (( do ((Sail.BitVec.castWidth ) <$> (X_read m rsize)) ) : SailM (BitVec rsize) )
  let last : Bool := true
  let count : Int := 0
  let (count, last, operand1) ← (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (count, last, operand1)
      for e in [loop_e_upper:loop_e_lower:-1]i do
        let (count, last, operand1) := loop_vars
        loop_vars ← do
          let cond ← (( do (undefined_bool_at (← occLabel 5750) ()) ) : SailM Bool )
          let cond ← (( do
            if op == .Cmp_GT then
              (do
                let w__1 ← (( do (asl_Int operand1 is_unsigned) ) : SailM Int )
                let w__2 ← (( do (asl_Int operand2 is_unsigned) ) : SailM Int )
                let cond := ((w__1 >b w__2) : Bool)
                (pure (cond)))
            else if op == .Cmp_GE then
              (do
                let w__3 ← (( do (asl_Int operand1 is_unsigned) ) : SailM Int )
                let w__4 ← (( do (asl_Int operand2 is_unsigned) ) : SailM Int )
                let cond := ((w__3 ≥b w__4) : Bool)
                (pure (cond)))
            else (pure (cond)) ) : SailM Bool )
          let last : Bool := (last && cond)
          let count : Int :=
            if (last : Bool)
            then (count +i 1)
            else count
          let operand1 : (BitVec rsize) := (BitVec.subInt operand1 1)
          (pure ((count, last, operand1)))
      (pure loop_vars)) ) : SailM (Int × Bool × (BitVec rsize)) )
  let count : Int := count
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (EncodePredCount esize elements count invert PL)) ) : SailM
    (BitVec (Sail.Int.toNatChecked PL)) )
  let split_vec ← (( do (PredCountTest elements count invert) ) : SailM (BitVec 4) )
  (writeNZCV split_vec)
  (P_set d PL (Sail.BitVec.castWidth result))


end IsaWitness.Std.UserView.SVEFlagMode
end
