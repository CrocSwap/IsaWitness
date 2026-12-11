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

noncomputable def SVEFlags_PFIRST_P_P_P__ (VL : Nat) (dn : Nat) (esize : Nat) (g : Nat) : SailM Unit := do
  (CheckSVEEnabled ())
  let VL : Nat := VL
  let PL : Nat := (Sail.Int.toNatChecked ((Int.ediv VL 8)))
  let elements : Nat := (Sail.Int.toNatChecked ((Int.ediv VL esize)))
  let mask ← (( do ((Sail.BitVec.castWidth ) <$> (P_read g PL)) ) : SailM
    (BitVec (Sail.Int.toNatChecked PL)) )
  let result ← (( do ((Sail.BitVec.castWidth ) <$> (P_read dn PL)) ) : SailM
    (BitVec (Sail.Int.toNatChecked PL)) )
  let first : Int := (Neg.neg 1)
  let psize : Nat := (Sail.Int.toNatChecked ((Int.ediv esize 8)))
  let first ← (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := first
      for e in [loop_e_lower:loop_e_upper:1]i do
        let first := loop_vars
        loop_vars ← do
          let w__1 ← (( do
            (pure ((← do
                  (ActivePredicateElement mask e esize)) && ((first == (Neg.neg 1)) : Bool))) ) :
            SailM Bool )
          let first : Int :=
            if (w__1 : Bool)
            then e
            else first
          (pure (first))
      (pure loop_vars)) ) : SailM Int )
  let first : Int := first
  let result ← (( do
    if ((first ≥b 0) : Bool)
    then
      (do
        (Elem_set result first psize (Sail.BitVec.castWidth (Sail.BitVec.zeroExtend 1#1 psize))))
    else (pure (result)) ) : SailM (BitVec (Sail.Int.toNatChecked PL)) )
  let split_vec ← (( do (PredTest mask result esize) ) : SailM (BitVec 4) )
  (writeNZCV split_vec)
  (P_set dn PL (Sail.BitVec.castWidth result))


end IsaWitness.Std.UserView.SVEFlagMode
end
