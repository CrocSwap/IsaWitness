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

noncomputable def _get_EDPRSR_Type_SPD (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def undefined_SDER32_EL2_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_SDER32_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_SDER32_EL2_Type_SUIDEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _update_SDER32_EL2_Type_SUIDEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _update_SDER32_EL3_Type_SUIDEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _update_SDER_Type_SUIDEN (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _get_SDER32_EL3_Type_SUIDEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _get_SDER_Type_SUIDEN (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _get_SDER32_EL2_Type_SUNIDEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _update_SDER32_EL2_Type_SUNIDEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _update_SDER32_EL3_Type_SUNIDEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _update_SDER_Type_SUNIDEN (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _get_SDER32_EL3_Type_SUNIDEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _get_SDER_Type_SUNIDEN (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def undefined_SDER32_EL3_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_SDER32_EL3_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def SDER32_EL3_read (_ : Unit) : SailM (BitVec 64) := do
  let r ← (( do readReg _SDER32_EL3 ) : SailM SDER32_EL3_Type )
  let w__0 ← (( do readReg SDER32_EL2 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 63 0 (BitVec.slice w__0 0 64)) : (BitVec 64))
  (pure (r))


noncomputable def undefined_SDER_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector_at (ℓ.child 0) 32)


noncomputable def Mk_SDER_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def undefined_PMICNTR_EL0_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_PMICNTR_EL0_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_PMICNTR_EL0_Type_ICNT (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v 63 0)


noncomputable def _update_PMICNTR_EL0_Type_ICNT (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 0 x)


noncomputable def _update_PMICNTSVR_EL1_Type_ICNT (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 0 x)


noncomputable def _get_PMICNTSVR_EL1_Type_ICNT (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v 63 0)


noncomputable def undefined_PMOVSSET_EL0_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_PMOVSSET_EL0_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def HasElapsed64Cycles (_ : Unit) : SailM Bool := do
  let w__0 ← (( do readReg __clock_divider ) : SailM Int )
  if ((w__0 == 63) : Bool)
  then
    (do
      writeReg __clock_divider 0
      (pure (true)))
  else
    (do
      let w__1 ← (( do readReg __clock_divider ) : SailM Int )
      writeReg __clock_divider (w__1 +i 1)
      (pure (false)))


noncomputable def undefined_BRBCR_EL1_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_BRBCR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_BRBCR_EL1_Type_E0BRE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _update_BRBCR_EL1_Type_E0BRE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _get_BRBCR_EL1_Type_E1BRE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _update_BRBCR_EL1_Type_E1BRE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _get_BRBCR_EL1_Type_ERTN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)


noncomputable def _update_BRBCR_EL1_Type_ERTN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)


noncomputable def _update_BRBCR_EL2_Type_ERTN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)


noncomputable def _get_BRBCR_EL2_Type_ERTN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)


noncomputable def _get_BRBCR_EL1_Type_EXCEPTION (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)


noncomputable def _update_BRBCR_EL1_Type_EXCEPTION (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 23 x)


noncomputable def _update_BRBCR_EL2_Type_EXCEPTION (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 23 x)


noncomputable def _get_BRBCR_EL2_Type_EXCEPTION (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)


noncomputable def _get_BRBCR_EL1_Type_FZP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _update_BRBCR_EL1_Type_FZP (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _update_BRBCR_EL2_Type_FZP (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _get_BRBCR_EL2_Type_FZP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _get_BRBCR_EL1_Type_FZPSS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def _update_BRBCR_EL1_Type_FZPSS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _update_BRBCR_EL2_Type_FZPSS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _get_BRBCR_EL2_Type_FZPSS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def undefined_BRBCR_EL2_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_BRBCR_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_BRBCR_EL2_Type_E0HBRE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _update_BRBCR_EL2_Type_E0HBRE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _get_BRBCR_EL2_Type_E2BRE (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _update_BRBCR_EL2_Type_E2BRE (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def undefined_BRBFCR_EL1_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_BRBFCR_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_BRBFCR_EL1_Type_BANK (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 29 28)


noncomputable def _update_BRBFCR_EL1_Type_BANK (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 29 28 x)


noncomputable def _update_MDSELR_EL1_Type_BANK (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 4 x)


noncomputable def _update_SPMSELR_EL0_Type_BANK (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 0 x)


noncomputable def _get_MDSELR_EL1_Type_BANK (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 5 4)


noncomputable def _get_SPMSELR_EL0_Type_BANK (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 1 0)


noncomputable def _get_BRBFCR_EL1_Type_CONDDIR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)


noncomputable def _update_BRBFCR_EL1_Type_CONDDIR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)


noncomputable def _get_BRBFCR_EL1_Type_DIRCALL (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)


noncomputable def _update_BRBFCR_EL1_Type_DIRCALL (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 21 21 x)


noncomputable def _get_BRBFCR_EL1_Type_DIRECT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)


noncomputable def _update_BRBFCR_EL1_Type_DIRECT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 17 17 x)


noncomputable def _get_BRBFCR_EL1_Type_EnI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 16 16)


noncomputable def _update_BRBFCR_EL1_Type_EnI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 16 16 x)


noncomputable def _get_BRBFCR_EL1_Type_INDCALL (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)


noncomputable def _update_BRBFCR_EL1_Type_INDCALL (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 20 20 x)


noncomputable def _get_BRBFCR_EL1_Type_INDIRECT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 18 18)


noncomputable def _update_BRBFCR_EL1_Type_INDIRECT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 18 18 x)


noncomputable def _get_BRBFCR_EL1_Type_PAUSED (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)


noncomputable def _update_BRBFCR_EL1_Type_PAUSED (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)


noncomputable def _get_BRBFCR_EL1_Type_RTN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 19 19)


noncomputable def _update_BRBFCR_EL1_Type_RTN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 19 19 x)


noncomputable def undefined_BRBTS_EL1_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_BRBTS_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def PhysicalCountInt (_ : Unit) : SailM (BitVec 64) := do
  let w__0 ← (( do readReg PhysicalCount ) : SailM (BitVec 88) )
  (pure ((Sail.BitVec.extractLsb w__0 87 24)))


noncomputable def undefined_CNTHCTL_EL2_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_CNTHCTL_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_CNTHCTL_EL2_Type_CNTPMASK (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 19 19)


noncomputable def _update_CNTHCTL_EL2_Type_CNTPMASK (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 19 19 x)


noncomputable def _get_CNTHCTL_EL2_Type_CNTVMASK (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 18 18)


noncomputable def _update_CNTHCTL_EL2_Type_CNTVMASK (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 18 18 x)


noncomputable def _get_CNTHCTL_EL2_Type_ECV (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 12 12)


noncomputable def _update_CNTHCTL_EL2_Type_ECV (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 12 12 x)


noncomputable def _update_ID_AA64MMFR0_EL1_Type_ECV (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 60 x)


noncomputable def _get_ID_AA64MMFR0_EL1_Type_ECV (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 63 60)


noncomputable def _get_CNTHCTL_EL2_Type_EL0PCTEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _update_CNTHCTL_EL2_Type_EL0PCTEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _update_CNTEL0ACR_Type_EL0PCTEN (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _update_CNTKCTL_EL1_Type_EL0PCTEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _get_CNTEL0ACR_Type_EL0PCTEN (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _get_CNTKCTL_EL1_Type_EL0PCTEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _get_CNTHCTL_EL2_Type_EL0PTEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def _update_CNTHCTL_EL2_Type_EL0PTEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _update_CNTEL0ACR_Type_EL0PTEN (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _update_CNTKCTL_EL1_Type_EL0PTEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _get_CNTEL0ACR_Type_EL0PTEN (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def _get_CNTKCTL_EL1_Type_EL0PTEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def _get_CNTHCTL_EL2_Type_EL0VCTEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _update_CNTHCTL_EL2_Type_EL0VCTEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _update_CNTEL0ACR_Type_EL0VCTEN (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _update_CNTKCTL_EL1_Type_EL0VCTEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _get_CNTEL0ACR_Type_EL0VCTEN (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _get_CNTKCTL_EL1_Type_EL0VCTEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _get_CNTHCTL_EL2_Type_EL0VTEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _update_CNTHCTL_EL2_Type_EL0VTEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _update_CNTEL0ACR_Type_EL0VTEN (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _update_CNTKCTL_EL1_Type_EL0VTEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _get_CNTEL0ACR_Type_EL0VTEN (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _get_CNTKCTL_EL1_Type_EL0VTEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _get_CNTHCTL_EL2_Type_EL1NVPCT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 15 15)


noncomputable def _update_CNTHCTL_EL2_Type_EL1NVPCT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 15 x)


noncomputable def _get_CNTHCTL_EL2_Type_EL1NVVCT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 16 16)


noncomputable def _update_CNTHCTL_EL2_Type_EL1NVVCT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 16 16 x)


noncomputable def _get_CNTHCTL_EL2_Type_EL1PCEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _update_CNTHCTL_EL2_Type_EL1PCEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _get_CNTHCTL_EL2_Type_EL1PTEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)


noncomputable def _update_CNTHCTL_EL2_Type_EL1PTEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)


noncomputable def _get_CNTHCTL_EL2_Type_EL1TVCT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 14 14)


noncomputable def _update_CNTHCTL_EL2_Type_EL1TVCT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 14 14 x)


noncomputable def _get_CNTHCTL_EL2_Type_EL1TVT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 13 13)


noncomputable def _update_CNTHCTL_EL2_Type_EL1TVT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 13 13 x)


noncomputable def _get_CNTHCTL_EL2_Type_EVNTDIR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def _update_CNTHCTL_EL2_Type_EVNTDIR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def _update_CNTHCTL_Type_EVNTDIR (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def _update_CNTKCTL_EL1_Type_EVNTDIR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def _update_CNTKCTL_Type_EVNTDIR (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def _get_CNTHCTL_Type_EVNTDIR (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def _get_CNTKCTL_EL1_Type_EVNTDIR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def _get_CNTKCTL_Type_EVNTDIR (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def _get_CNTHCTL_EL2_Type_EVNTEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _update_CNTHCTL_EL2_Type_EVNTEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _update_CNTHCTL_Type_EVNTEN (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _update_CNTKCTL_EL1_Type_EVNTEN (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _update_CNTKCTL_Type_EVNTEN (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _get_CNTHCTL_Type_EVNTEN (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _get_CNTKCTL_EL1_Type_EVNTEN (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _get_CNTKCTL_Type_EVNTEN (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _get_CNTHCTL_EL2_Type_EVNTI (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 7 4)


noncomputable def _update_CNTHCTL_EL2_Type_EVNTI (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 4 x)


noncomputable def _update_CNTHCTL_Type_EVNTI (v : (BitVec 32)) (x : (BitVec 4)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 7 4 x)


noncomputable def _update_CNTKCTL_EL1_Type_EVNTI (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 4 x)


noncomputable def _update_CNTKCTL_Type_EVNTI (v : (BitVec 32)) (x : (BitVec 4)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 7 4 x)


noncomputable def _get_CNTHCTL_Type_EVNTI (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 7 4)


noncomputable def _get_CNTKCTL_EL1_Type_EVNTI (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 7 4)


noncomputable def _get_CNTKCTL_Type_EVNTI (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 7 4)


noncomputable def _get_CNTHCTL_EL2_Type_EVNTIS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)


noncomputable def _update_CNTHCTL_EL2_Type_EVNTIS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 17 17 x)


noncomputable def _update_CNTHCTL_Type_EVNTIS (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 17 17 x)


noncomputable def _update_CNTKCTL_EL1_Type_EVNTIS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 17 17 x)


noncomputable def _update_CNTKCTL_Type_EVNTIS (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 17 17 x)


noncomputable def _get_CNTHCTL_Type_EVNTIS (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)


noncomputable def _get_CNTKCTL_EL1_Type_EVNTIS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)


noncomputable def _get_CNTKCTL_Type_EVNTIS (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)


noncomputable def undefined_EDECR_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector_at (ℓ.child 0) 32)


noncomputable def Mk_EDECR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_EDECR_Type_OSUCE (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _update_EDECR_Type_OSUCE (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _update_CTIDEVCTL_Type_OSUCE (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _get_CTIDEVCTL_Type_OSUCE (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _get_EDECR_Type_PME (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)


noncomputable def _update_EDECR_Type_PME (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 4 4 x)


noncomputable def _get_EDECR_Type_RCE (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _update_EDECR_Type_RCE (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _update_CTIDEVCTL_Type_RCE (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _get_CTIDEVCTL_Type_RCE (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _get_EDECR_Type_SS (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _update_EDECR_Type_SS (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _update_DBGVCR32_EL2_Type_SS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _update_DBGVCR_Type_SS (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _update_DSPSR_EL0_Type_SS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 21 21 x)


noncomputable def _update_DSPSR_Type_SS (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 21 21 x)


noncomputable def _update_EDESR_Type_SS (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _update_MDSCR_EL1_Type_SS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _update_PAR_Type_SS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _update_PMCFGR_Type_SS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 22 22 x)


noncomputable def _update_PMPCSCTL_Type_SS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)


noncomputable def _update_PMSSCR_EL1_Type_SS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _update_SPSR_EL1_Type_SS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 21 21 x)


noncomputable def _update_SPSR_EL2_Type_SS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 21 21 x)


noncomputable def _update_SPSR_EL3_Type_SS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 21 21 x)


noncomputable def _get_DBGVCR32_EL2_Type_SS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _get_DBGVCR_Type_SS (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _get_DSPSR_EL0_Type_SS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)


noncomputable def _get_DSPSR_Type_SS (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)


noncomputable def _get_EDESR_Type_SS (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _get_MDSCR_EL1_Type_SS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _get_PAR_Type_SS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


end ArmFull.Functions
