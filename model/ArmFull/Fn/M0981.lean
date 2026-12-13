module public import Sail
public import ArmFull.Defs
public import ArmFull.SpecializationV1
public import ArmFull.AbstractReal
public import ArmFull.ArmExtrasFork
public import ArmFull.Fn.M0144
public import ArmFull.Fn.M0603
public import ArmFull.Fn.M0893
public import ArmFull.Fn.M0894 set_option backward.proofsInPublic true @[expose] public section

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

noncomputable def decode_UQINCB_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 8
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := true
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_UQINCB_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_UQINCH_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 16
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := true
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_UQINCH_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_UQINCW_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 32
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := true
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_UQINCW_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_UQINCD_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 64
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := true
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_UQINCD_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_SQINCB_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 8
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := false
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_SQINCB_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_SQINCH_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 16
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := false
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_SQINCH_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_SQINCW_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 32
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := false
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_SQINCW_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_SQINCD_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 64
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := false
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_SQINCD_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_UQDECB_R_RS_UW (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 8
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := true
      let ssize : Nat := 32
      (__ArmCertEndOfDecode ())
      (execute_UQDECB_R_RS_UW (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_UQDECH_R_RS_UW (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 16
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := true
      let ssize : Nat := 32
      (__ArmCertEndOfDecode ())
      (execute_UQDECH_R_RS_UW (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_UQDECW_R_RS_UW (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 32
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := true
      let ssize : Nat := 32
      (__ArmCertEndOfDecode ())
      (execute_UQDECW_R_RS_UW (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_UQDECD_R_RS_UW (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 64
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := true
      let ssize : Nat := 32
      (__ArmCertEndOfDecode ())
      (execute_UQDECD_R_RS_UW (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_SQDECB_R_RS_SX (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 8
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := false
      let ssize : Nat := 32
      (__ArmCertEndOfDecode ())
      (execute_SQDECB_R_RS_SX (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_SQDECH_R_RS_SX (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 16
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := false
      let ssize : Nat := 32
      (__ArmCertEndOfDecode ())
      (execute_SQDECH_R_RS_SX (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_SQDECW_R_RS_SX (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 32
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := false
      let ssize : Nat := 32
      (__ArmCertEndOfDecode ())
      (execute_SQDECW_R_RS_SX (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_SQDECD_R_RS_SX (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 64
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := false
      let ssize : Nat := 32
      (__ArmCertEndOfDecode ())
      (execute_SQDECD_R_RS_SX (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_UQDECB_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 8
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := true
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_UQDECB_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_UQDECH_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 16
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := true
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_UQDECH_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_UQDECW_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 32
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := true
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_UQDECW_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_UQDECD_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 64
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := true
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_UQDECD_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_SQDECB_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 8
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := false
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_SQDECB_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_SQDECH_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 16
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := false
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_SQDECH_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


noncomputable def decode_SQDECW_R_RS_X (size : (BitVec 2)) (sf : (BitVec 1)) (imm4 : (BitVec 4)) (D : (BitVec 1)) (U : (BitVec 1)) (pattern : (BitVec 5)) (Rdn : (BitVec 5)) : SailM Unit := do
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
      let esize : Nat := 32
      let dn : Int := (BitVec.toNat Rdn)
      let pat : (BitVec 5) := pattern
      let imm : Int := ((BitVec.toNat imm4) +i 1)
      let is_unsigned : Bool := false
      let ssize : Nat := 64
      (__ArmCertEndOfDecode ())
      (execute_SQDECW_R_RS_X (Sail.Int.toNatChecked (dn)) esize (Sail.Int.toNatChecked (imm)) pat
        ssize is_unsigned))


end ArmFull.Functions
