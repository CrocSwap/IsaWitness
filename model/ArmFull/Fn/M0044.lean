module public import Sail
public import ArmFull.Defs
public import ArmFull.SpecializationV1
public import ArmFull.AbstractReal
public import ArmFull.ArmExtrasFork set_option backward.proofsInPublic true @[expose] public section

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

noncomputable def _update_EDECCR_Type_RLR1 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 21 21 x)


noncomputable def _get_EDECCR_Type_RLR2 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)


noncomputable def _update_EDECCR_Type_RLR2 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 22 22 x)


noncomputable def _get_EDECCR_Type_SE0 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _update_EDECCR_Type_SE0 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _get_EDECCR_Type_SE1 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _update_EDECCR_Type_SE1 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _get_EDECCR_Type_SE2 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _update_EDECCR_Type_SE2 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _get_EDECCR_Type_SE3 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def _update_EDECCR_Type_SE3 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def _get_EDECCR_Type_SR0 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _update_EDECCR_Type_SR0 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _get_EDECCR_Type_SR1 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def _update_EDECCR_Type_SR1 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _get_EDECCR_Type_SR2 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)


noncomputable def _update_EDECCR_Type_SR2 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 10 10 x)


noncomputable def _get_EDECCR_Type_SR3 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)


noncomputable def _update_EDECCR_Type_SR3 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 11 11 x)


noncomputable def undefined_OSECCR_EL1_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_OSECCR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_OSECCR_EL1_Type_EDECCR (v : (BitVec 64)) : (BitVec 32) :=
  (Sail.BitVec.extractLsb v 31 0)


noncomputable def _update_OSECCR_EL1_Type_EDECCR (v : (BitVec 64)) (x : (BitVec 32)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 0 x)


noncomputable def _update_DBGOSECCR_Type_EDECCR (v : (BitVec 32)) (x : (BitVec 32)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 0 x)


noncomputable def _get_DBGOSECCR_Type_EDECCR (v : (BitVec 32)) : (BitVec 32) :=
  (Sail.BitVec.extractLsb v 31 0)


noncomputable def EDECCR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _EDECCR ) : SailM EDECCR_Type )
  let w__0 ← (( do readReg OSECCR_EL1 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 0 32)) : (BitVec 32))
  (pure (r))


noncomputable def undefined_EDESR_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector_at (ℓ.child 0) 32)


noncomputable def Mk_EDESR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_EDESR_Type_OSUC (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _update_EDESR_Type_OSUC (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _get_EDESR_Type_RC (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _update_EDESR_Type_RC (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def VBAR_NS_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _VBAR_NS ) : SailM VBAR_Type )
  let w__0 ← (( do readReg VBAR_EL1 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 0 32)) : (BitVec 32))
  (pure (r))


noncomputable def FIQPending (_ : Unit) : (Bool × Bool) :=
  (false, false)


noncomputable def IsPhysicalSErrorPending (_ : Unit) : Bool :=
  false


noncomputable def ThisInstr (_ : Unit) : SailM (BitVec 32) := do
  readReg __ThisInstr


noncomputable def AArch32_CurrentCond (_ : Unit) : SailM (BitVec 4) := do
  readReg __currentCond


noncomputable def ClearEventRegister (_ : Unit) : SailM Unit := do
  writeReg EventRegister 0#1


noncomputable def IsEventRegisterSet (_ : Unit) : SailM Bool := do
  let w__0 ← (( do readReg EventRegister ) : SailM (BitVec 1) )
  (pure ((w__0 == 1#1)))


noncomputable def EnterLowPowerState (_ : Unit) : Unit :=
  ()


noncomputable def SendEventLocal (_ : Unit) : SailM Unit := do
  writeReg EventRegister 1#1


noncomputable def undefined_GCSCRE0_EL1_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_GCSCRE0_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_GCSCRE0_EL1_Type_nTR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)


noncomputable def _update_GCSCRE0_EL1_Type_nTR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 10 x)


noncomputable def undefined_HCRX_EL2_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_HCRX_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_HCRX_EL2_Type_EnSDERR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)


noncomputable def _update_HCRX_EL2_Type_EnSDERR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 20 20 x)


noncomputable def _get_HCRX_EL2_Type_EnSNERR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 18 18)


noncomputable def _update_HCRX_EL2_Type_EnSNERR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 18 18 x)


noncomputable def _get_HCRX_EL2_Type_FGTnXS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)


noncomputable def _update_HCRX_EL2_Type_FGTnXS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)


noncomputable def _get_HCRX_EL2_Type_FnXS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def _update_HCRX_EL2_Type_FnXS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def _get_HCRX_EL2_Type_MCE2 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)


noncomputable def _update_HCRX_EL2_Type_MCE2 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 10 x)


noncomputable def _get_HCRX_EL2_Type_SMPME (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)


noncomputable def _update_HCRX_EL2_Type_SMPME (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)


noncomputable def _get_HCRX_EL2_Type_TALLINT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)


noncomputable def _update_HCRX_EL2_Type_TALLINT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)


noncomputable def _get_HCRX_EL2_Type_VFNMI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _update_HCRX_EL2_Type_VFNMI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _get_HCRX_EL2_Type_VINMI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)


noncomputable def _update_HCRX_EL2_Type_VINMI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)


noncomputable def TAG_GRANULE : Nat := 16


noncomputable def IsDataAccess (acctype : AccessType) : Bool :=
  (! ((BEq.beq acctype AccessType_IFETCH) || ((BEq.beq acctype AccessType_TTW) || ((BEq.beq acctype
            AccessType_DC) || ((BEq.beq acctype AccessType_IC) || (BEq.beq acctype AccessType_AT))))))


noncomputable def undefined_MPAM2_EL2_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_MPAM2_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_MPAM2_EL2_Type_ALTSP_EL2 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 55 55)


noncomputable def _update_MPAM2_EL2_Type_ALTSP_EL2 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 55 55 x)


noncomputable def _get_MPAM2_EL2_Type_ALTSP_FRCD (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 54 54)


noncomputable def _update_MPAM2_EL2_Type_ALTSP_FRCD (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 54 54 x)


noncomputable def _update_MPAM1_EL1_Type_ALTSP_FRCD (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 54 54 x)


noncomputable def _get_MPAM1_EL1_Type_ALTSP_FRCD (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 54 54)


noncomputable def _get_MPAM2_EL2_Type_ALTSP_HFC (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 56 56)


noncomputable def _update_MPAM2_EL2_Type_ALTSP_HFC (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 56 56 x)


noncomputable def _update_MPAM3_EL3_Type_ALTSP_HFC (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 56 56 x)


noncomputable def _get_MPAM3_EL3_Type_ALTSP_HFC (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 56 56)


noncomputable def _get_MPAM2_EL2_Type_EnMPAMSM (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 50 50)


noncomputable def _update_MPAM2_EL2_Type_EnMPAMSM (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 50 50 x)


noncomputable def _get_MPAM2_EL2_Type_MPAMEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)


noncomputable def _update_MPAM2_EL2_Type_MPAMEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 63 x)


noncomputable def _update_MPAM1_EL1_Type_MPAMEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 63 x)


noncomputable def _update_MPAM3_EL3_Type_MPAMEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 63 x)


noncomputable def _get_MPAM1_EL1_Type_MPAMEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)


noncomputable def _get_MPAM3_EL3_Type_MPAMEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)


noncomputable def _get_MPAM2_EL2_Type_PARTID_D (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)


noncomputable def _update_MPAM2_EL2_Type_PARTID_D (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 16 x)


noncomputable def _update_MPAM0_EL1_Type_PARTID_D (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 16 x)


noncomputable def _update_MPAM1_EL1_Type_PARTID_D (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 16 x)


noncomputable def _update_MPAM3_EL3_Type_PARTID_D (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 16 x)


noncomputable def _update_MPAMSM_EL1_Type_PARTID_D (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 16 x)


noncomputable def _get_MPAM0_EL1_Type_PARTID_D (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)


noncomputable def _get_MPAM1_EL1_Type_PARTID_D (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)


noncomputable def _get_MPAM3_EL3_Type_PARTID_D (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)


noncomputable def _get_MPAMSM_EL1_Type_PARTID_D (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)


noncomputable def _get_MPAM2_EL2_Type_PARTID_I (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)


noncomputable def _update_MPAM2_EL2_Type_PARTID_I (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 0 x)


noncomputable def _update_MPAM0_EL1_Type_PARTID_I (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 0 x)


noncomputable def _update_MPAM1_EL1_Type_PARTID_I (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 0 x)


noncomputable def _update_MPAM3_EL3_Type_PARTID_I (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 0 x)


noncomputable def _get_MPAM0_EL1_Type_PARTID_I (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)


noncomputable def _get_MPAM1_EL1_Type_PARTID_I (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)


noncomputable def _get_MPAM3_EL3_Type_PARTID_I (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)


noncomputable def _get_MPAM2_EL2_Type_PMG_D (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 47 40)


noncomputable def _update_MPAM2_EL2_Type_PMG_D (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 47 40 x)


noncomputable def _update_MPAM0_EL1_Type_PMG_D (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 47 40 x)


noncomputable def _update_MPAM1_EL1_Type_PMG_D (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 47 40 x)


noncomputable def _update_MPAM3_EL3_Type_PMG_D (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 47 40 x)


noncomputable def _update_MPAMSM_EL1_Type_PMG_D (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 47 40 x)


noncomputable def _get_MPAM0_EL1_Type_PMG_D (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 47 40)


noncomputable def _get_MPAM1_EL1_Type_PMG_D (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 47 40)


noncomputable def _get_MPAM3_EL3_Type_PMG_D (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 47 40)


noncomputable def _get_MPAMSM_EL1_Type_PMG_D (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 47 40)


noncomputable def _get_MPAM2_EL2_Type_PMG_I (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 39 32)


noncomputable def _update_MPAM2_EL2_Type_PMG_I (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 39 32 x)


noncomputable def _update_MPAM0_EL1_Type_PMG_I (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 39 32 x)


noncomputable def _update_MPAM1_EL1_Type_PMG_I (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 39 32 x)


noncomputable def _update_MPAM3_EL3_Type_PMG_I (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 39 32 x)


noncomputable def _get_MPAM0_EL1_Type_PMG_I (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 39 32)


noncomputable def _get_MPAM1_EL1_Type_PMG_I (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 39 32)


noncomputable def _get_MPAM3_EL3_Type_PMG_I (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 39 32)


noncomputable def _get_MPAM2_EL2_Type_TIDR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 58 58)


noncomputable def _update_MPAM2_EL2_Type_TIDR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 58 58 x)


noncomputable def _get_MPAM2_EL2_Type_TRAPMPAM0EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 49 49)


noncomputable def _update_MPAM2_EL2_Type_TRAPMPAM0EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 49 49 x)


noncomputable def _get_MPAM2_EL2_Type_TRAPMPAM1EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 48 48)


noncomputable def _update_MPAM2_EL2_Type_TRAPMPAM1EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 48 48 x)


noncomputable def undefined_MPAM3_EL3_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_MPAM3_EL3_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_MPAM3_EL3_Type_ALTSP_EL3 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 55 55)


noncomputable def _update_MPAM3_EL3_Type_ALTSP_EL3 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 55 55 x)


noncomputable def _get_MPAM3_EL3_Type_ALTSP_HEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 57 57)


noncomputable def _update_MPAM3_EL3_Type_ALTSP_HEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 57 57 x)


noncomputable def _get_MPAM3_EL3_Type_FORCE_NS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 60 60)


noncomputable def _update_MPAM3_EL3_Type_FORCE_NS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 60 60 x)


noncomputable def _get_MPAM3_EL3_Type_RT_ALTSP_NS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 52 52)


noncomputable def _update_MPAM3_EL3_Type_RT_ALTSP_NS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 52 52 x)


noncomputable def _get_MPAM3_EL3_Type_SDEFLT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 61 61)


noncomputable def _update_MPAM3_EL3_Type_SDEFLT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 61 61 x)


noncomputable def _get_MPAM3_EL3_Type_TRAPLOWER (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 62 62)


noncomputable def _update_MPAM3_EL3_Type_TRAPLOWER (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 62 62 x)


noncomputable def undefined_MPAM1_EL1_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_MPAM1_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_MPAM1_EL1_Type_FORCED_NS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 60 60)


noncomputable def _update_MPAM1_EL1_Type_FORCED_NS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 60 60 x)


noncomputable def undefined_MPAMIDR_EL1_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_MPAMIDR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_MPAMIDR_EL1_Type_HAS_ALTSP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 57 57)


noncomputable def _update_MPAMIDR_EL1_Type_HAS_ALTSP (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 57 57 x)


noncomputable def _get_MPAMIDR_EL1_Type_HAS_FORCE_NS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 60 60)


noncomputable def _update_MPAMIDR_EL1_Type_HAS_FORCE_NS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 60 60 x)


noncomputable def _get_MPAMIDR_EL1_Type_HAS_HCR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)


noncomputable def _update_MPAMIDR_EL1_Type_HAS_HCR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 17 17 x)


noncomputable def _get_MPAMIDR_EL1_Type_HAS_SDEFLT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 61 61)


noncomputable def _update_MPAMIDR_EL1_Type_HAS_SDEFLT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 61 61 x)


noncomputable def _get_MPAMIDR_EL1_Type_HAS_TIDR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 58 58)


noncomputable def _update_MPAMIDR_EL1_Type_HAS_TIDR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 58 58 x)


noncomputable def _get_MPAMIDR_EL1_Type_PARTID_MAX (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)


noncomputable def _update_MPAMIDR_EL1_Type_PARTID_MAX (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 0 x)


noncomputable def _get_MPAMIDR_EL1_Type_PMG_MAX (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 39 32)


noncomputable def _update_MPAMIDR_EL1_Type_PMG_MAX (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 39 32 x)


noncomputable def _get_MPAMIDR_EL1_Type_SP4 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 59 59)


noncomputable def _update_MPAMIDR_EL1_Type_SP4 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 59 59 x)


noncomputable def _get_MPAMIDR_EL1_Type_VPMR_MAX (v : (BitVec 64)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 20 18)


noncomputable def _update_MPAMIDR_EL1_Type_VPMR_MAX (v : (BitVec 64)) (x : (BitVec 3)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 20 18 x)


noncomputable def PARTIDspaceFromSS (security : SecurityState) : PARTIDspaceType :=
  match security with
  | .SS_NonSecure => PIdSpace_NonSecure
  | .SS_Root => PIdSpace_Root
  | .SS_Realm => PIdSpace_Realm
  | .SS_Secure => PIdSpace_Secure


noncomputable def undefined_MPAMHCR_EL2_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_MPAMHCR_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_MPAMHCR_EL2_Type_EL0_VPMEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _update_MPAMHCR_EL2_Type_EL0_VPMEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _get_MPAMHCR_EL2_Type_EL1_VPMEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _update_MPAMHCR_EL2_Type_EL1_VPMEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _get_MPAMHCR_EL2_Type_GSTAPP_PLK (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _update_MPAMHCR_EL2_Type_GSTAPP_PLK (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _get_MPAMHCR_EL2_Type_TRAP_MPAMIDR_EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)


noncomputable def _update_MPAMHCR_EL2_Type_TRAP_MPAMIDR_EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 31 x)


noncomputable def undefined_MPAMVPM0_EL2_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_MPAMVPM0_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_MPAMVPM0_EL2_Type_PhyPARTID0 (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)


noncomputable def _update_MPAMVPM0_EL2_Type_PhyPARTID0 (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 0 x)


noncomputable def _get_MPAMVPM0_EL2_Type_PhyPARTID1 (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)


noncomputable def _update_MPAMVPM0_EL2_Type_PhyPARTID1 (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 16 x)


noncomputable def _get_MPAMVPM0_EL2_Type_PhyPARTID2 (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 47 32)


noncomputable def _update_MPAMVPM0_EL2_Type_PhyPARTID2 (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 47 32 x)


noncomputable def _get_MPAMVPM0_EL2_Type_PhyPARTID3 (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 63 48)


noncomputable def _update_MPAMVPM0_EL2_Type_PhyPARTID3 (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 48 x)


noncomputable def undefined_MPAMVPMV_EL2_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_MPAMVPMV_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_MPAMVPMV_EL2_Type_VPM_V0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _update_MPAMVPMV_EL2_Type_VPM_V0 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _get_MPAMVPMV_EL2_Type_VPM_V1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _update_MPAMVPMV_EL2_Type_VPM_V1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _get_MPAMVPMV_EL2_Type_VPM_V10 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)


noncomputable def _update_MPAMVPMV_EL2_Type_VPM_V10 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 10 x)


noncomputable def _get_MPAMVPMV_EL2_Type_VPM_V11 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)


end ArmFull.Functions
