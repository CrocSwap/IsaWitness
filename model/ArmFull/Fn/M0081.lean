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

noncomputable def Mk_GICR_CLRLPIR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_GICR_INVALLR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_GICR_INVALLR_Type_vPEID (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 47 32)


noncomputable def _update_GICR_INVALLR_Type_vPEID (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 47 32 x)


noncomputable def _update_GICR_INVLPIR_Type_vPEID (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 47 32 x)


noncomputable def _update_GICR_VPENDBASER_Type_vPEID (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 0 x)


noncomputable def _update_GICR_VSGIR_Type_vPEID (v : (BitVec 32)) (x : (BitVec 16)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 15 0 x)


noncomputable def _update_GITS_SGIR_Type_vPEID (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 47 32 x)


noncomputable def _get_GICR_INVLPIR_Type_vPEID (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 47 32)


noncomputable def _get_GICR_VPENDBASER_Type_vPEID (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)


noncomputable def _get_GICR_VSGIR_Type_vPEID (v : (BitVec 32)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)


noncomputable def _get_GITS_SGIR_Type_vPEID (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 47 32)


noncomputable def Mk_EDHSR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_EDHSR_Type_FnP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 15 15)


noncomputable def _update_EDHSR_Type_FnP (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 15 x)


noncomputable def _get_EDHSR_Type_VNCR (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 13 13)


noncomputable def _update_EDHSR_Type_VNCR (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 13 13 x)


noncomputable def _get_EDHSR_Type_WPF (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 16 16)


noncomputable def _update_EDHSR_Type_WPF (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 16 16 x)


noncomputable def _get_EDHSR_Type_WPT (v : (BitVec 64)) : (BitVec 6) :=
  (Sail.BitVec.extractLsb v 23 18)


noncomputable def _update_EDHSR_Type_WPT (v : (BitVec 64)) (x : (BitVec 6)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 18 x)


noncomputable def _get_EDHSR_Type_WPTV (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)


noncomputable def _update_EDHSR_Type_WPTV (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 17 17 x)


noncomputable def Mk_EDPCSR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_GICR_VPENDBASER_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_GICR_VPENDBASER_Type_Dirty (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 60 60)


noncomputable def _update_GICR_VPENDBASER_Type_Dirty (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 60 60 x)


noncomputable def _get_GICR_VPENDBASER_Type_Doorbell (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 62 62)


noncomputable def _update_GICR_VPENDBASER_Type_Doorbell (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 62 62 x)


noncomputable def _get_GICR_VPENDBASER_Type_IDAI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 62 62)


noncomputable def _update_GICR_VPENDBASER_Type_IDAI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 62 62 x)


noncomputable def _get_GICR_VPENDBASER_Type_PendingLast (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 61 61)


noncomputable def _update_GICR_VPENDBASER_Type_PendingLast (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 61 61 x)


noncomputable def _get_GICR_VPENDBASER_Type_VGrp0En (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 59 59)


noncomputable def _update_GICR_VPENDBASER_Type_VGrp0En (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 59 59 x)


noncomputable def _get_GICR_VPENDBASER_Type_VGrp1En (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 58 58)


noncomputable def _update_GICR_VPENDBASER_Type_VGrp1En (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 58 58 x)


noncomputable def Mk_GITS_TYPER_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_GITS_TYPER_Type_CCT (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _update_GITS_TYPER_Type_CCT (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _get_GITS_TYPER_Type_CIDbits (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 35 32)


noncomputable def _update_GITS_TYPER_Type_CIDbits (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 35 32 x)


noncomputable def _get_GITS_TYPER_Type_CIL (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 36 36)


noncomputable def _update_GITS_TYPER_Type_CIL (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 36 36 x)


noncomputable def _get_GITS_TYPER_Type_Devbits (v : (BitVec 64)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 17 13)


noncomputable def _update_GITS_TYPER_Type_Devbits (v : (BitVec 64)) (x : (BitVec 5)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 17 13 x)


noncomputable def _get_GITS_TYPER_Type_HCC (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 31 24)


noncomputable def _update_GITS_TYPER_Type_HCC (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 24 x)


noncomputable def _get_GITS_TYPER_Type_ID_bits (v : (BitVec 64)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 12 8)


noncomputable def _update_GITS_TYPER_Type_ID_bits (v : (BitVec 64)) (x : (BitVec 5)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 12 8 x)


noncomputable def _get_GITS_TYPER_Type_INV (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 46 46)


noncomputable def _update_GITS_TYPER_Type_INV (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 46 46 x)


noncomputable def _get_GITS_TYPER_Type_ITT_entry_size (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 7 4)


noncomputable def _update_GITS_TYPER_Type_ITT_entry_size (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 4 x)


noncomputable def _get_GITS_TYPER_Type_PTA (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 19 19)


noncomputable def _update_GITS_TYPER_Type_PTA (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 19 19 x)


noncomputable def _get_GITS_TYPER_Type_Physical (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _update_GITS_TYPER_Type_Physical (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def _get_GITS_TYPER_Type_SVPET (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 42 41)


noncomputable def _update_GITS_TYPER_Type_SVPET (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 42 41 x)


noncomputable def _get_GITS_TYPER_Type_UMSI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 44 44)


noncomputable def _update_GITS_TYPER_Type_UMSI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 44 44 x)


noncomputable def _update_GITS_STATUSR_Type_UMSI (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 4 4 x)


noncomputable def _get_GITS_STATUSR_Type_UMSI (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)


noncomputable def _get_GITS_TYPER_Type_UMSIirq (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 45 45)


noncomputable def _update_GITS_TYPER_Type_UMSIirq (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 45 45 x)


noncomputable def _update_GITS_CTLR_Type_UMSIirq (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _get_GITS_CTLR_Type_UMSIirq (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _get_GITS_TYPER_Type_VMAPP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 40 40)


noncomputable def _update_GITS_TYPER_Type_VMAPP (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 40 40 x)


noncomputable def _get_GITS_TYPER_Type_VMOVP (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 37 37)


noncomputable def _update_GITS_TYPER_Type_VMOVP (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 37 37 x)


noncomputable def _get_GITS_TYPER_Type_VSGI (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 39 39)


noncomputable def _update_GITS_TYPER_Type_VSGI (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 39 39 x)


noncomputable def _get_GITS_TYPER_Type_Virtual (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _update_GITS_TYPER_Type_Virtual (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _get_GITS_TYPER_Type_nID (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 43 43)


noncomputable def _update_GITS_TYPER_Type_nID (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 43 43 x)


noncomputable def Mk_GITS_SGIR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_EDDFR1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_GITS_CWRITER_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_GITS_CWRITER_Type_Retry (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _update_GITS_CWRITER_Type_Retry (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def Mk_EDDFR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_GICR_INVLPIR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_EDAA32PFR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_EDAA32PFR_Type_MSA_frac (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 19 16)


noncomputable def _update_EDAA32PFR_Type_MSA_frac (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 19 16 x)


noncomputable def Mk_GITS_CBASER_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_GICR_SETLPIR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_PMCFGR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_PMCFGR_Type_CCD (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 15 15)


noncomputable def _update_PMCFGR_Type_CCD (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 15 x)


noncomputable def _get_PMCFGR_Type_NA (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)


noncomputable def _update_PMCFGR_Type_NA (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 17 17 x)


noncomputable def Mk_PMIIDR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_PMIIDR_Type_ProductID (v : (BitVec 64)) : (BitVec 12) :=
  (Sail.BitVec.extractLsb v 31 20)


noncomputable def _update_PMIIDR_Type_ProductID (v : (BitVec 64)) (x : (BitVec 12)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 20 x)


noncomputable def _update_AMIIDR_Type_ProductID (v : (BitVec 32)) (x : (BitVec 12)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 20 x)


noncomputable def _update_GICD_IIDR_Type_ProductID (v : (BitVec 32)) (x : (BitVec 8)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 24 x)


noncomputable def _update_GICM_IIDR_Type_ProductID (v : (BitVec 32)) (x : (BitVec 8)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 24 x)


noncomputable def _update_GICR_IIDR_Type_ProductID (v : (BitVec 32)) (x : (BitVec 8)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 24 x)


noncomputable def _update_GITS_IIDR_Type_ProductID (v : (BitVec 32)) (x : (BitVec 8)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 24 x)


noncomputable def _get_AMIIDR_Type_ProductID (v : (BitVec 32)) : (BitVec 12) :=
  (Sail.BitVec.extractLsb v 31 20)


noncomputable def _get_GICD_IIDR_Type_ProductID (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 31 24)


noncomputable def _get_GICM_IIDR_Type_ProductID (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 31 24)


noncomputable def _get_GICR_IIDR_Type_ProductID (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 31 24)


noncomputable def _get_GITS_IIDR_Type_ProductID (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 31 24)


noncomputable def Mk_PMPCSCTL_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_PMVCIDSR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def AIFSR_NS_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _AIFSR_NS ) : SailM AIFSR_Type )
  let w__0 ← (( do readReg AFSR1_EL1 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 0 32)) : (BitVec 32))
  (pure (r))


noncomputable def AIFSR_NS_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : AIFSR_Type := value_name
  let w__0 ← (( do readReg AFSR1_EL1 ) : SailM (BitVec 64) )
  writeReg AFSR1_EL1 (Sail.BitVec.updateSubrange w__0 31 0 (BitVec.slice r 0 32))
  writeReg _AIFSR_NS r


noncomputable def Mk_ID_DFR0_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def HACR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _HACR ) : SailM HACR_Type )
  let w__0 ← (( do readReg HACR_EL2 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 0 32)) : (BitVec 32))
  (pure (r))


noncomputable def HACR_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : HACR_Type := value_name
  let w__0 ← (( do readReg HACR_EL2 ) : SailM (BitVec 64) )
  writeReg HACR_EL2 (Sail.BitVec.updateSubrange w__0 31 0 (BitVec.slice r 0 32))
  writeReg _HACR r


/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n < 16 -/
noncomputable def DBGBVR_set (n : Nat) (value_name : (BitVec 32)) : SailM Unit := do
  let r : DBGBVR_Type := value_name
  let w__0 ← (( do readReg DBGBVR_EL1 ) : SailM (Vector (BitVec 64) 64) )
  let w__1 ← (( do readReg DBGBVR_EL1 ) : SailM (Vector (BitVec 64) 64) )
  writeReg DBGBVR_EL1 (vectorUpdate w__0 n
    (Sail.BitVec.updateSubrange (GetElem?.getElem! w__1 n) 31 0 (BitVec.slice r 0 32)))
  let w__2 ← (( do readReg _DBGBVR ) : SailM (Vector (BitVec 32) 16) )
  writeReg _DBGBVR (vectorUpdate w__2 n r)


noncomputable def PMCEID1_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _PMCEID1 ) : SailM PMCEID1_Type )
  let w__0 ← (( do readReg PMCEID1_EL0 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 0 32)) : (BitVec 32))
  (pure (r))


noncomputable def PMCNTENSET_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : PMCNTENSET_Type := value_name
  let w__0 ← (( do readReg PMCNTENSET_EL0 ) : SailM (BitVec 64) )
  writeReg PMCNTENSET_EL0 (Sail.BitVec.updateSubrange w__0 31 0 (BitVec.slice r 0 32))
  writeReg _PMCNTENSET r


noncomputable def Mk_ID_MMFR3_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def PMCEID0_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _PMCEID0 ) : SailM PMCEID0_Type )
  let w__0 ← (( do readReg PMCEID0_EL0 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 0 32)) : (BitVec 32))
  (pure (r))


/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n < 16 -/
noncomputable def DBGBXVR_set (n : Nat) (value_name : (BitVec 32)) : SailM Unit := do
  let r : DBGBXVR_Type := value_name
  let w__0 ← (( do readReg DBGBVR_EL1 ) : SailM (Vector (BitVec 64) 64) )
  let w__1 ← (( do readReg DBGBVR_EL1 ) : SailM (Vector (BitVec 64) 64) )
  writeReg DBGBVR_EL1 (vectorUpdate w__0 n
    (Sail.BitVec.updateSubrange (GetElem?.getElem! w__1 n) 63 32 (BitVec.slice r 0 32)))
  let w__2 ← (( do readReg _DBGBXVR ) : SailM (Vector (BitVec 32) 16) )
  writeReg _DBGBXVR (vectorUpdate w__2 n r)


noncomputable def HACTLR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _HACTLR ) : SailM HACTLR_Type )
  let w__0 ← (( do readReg ACTLR_EL2 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 0 32)) : (BitVec 32))
  (pure (r))


noncomputable def HACTLR_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : HACTLR_Type := value_name
  let w__0 ← (( do readReg ACTLR_EL2 ) : SailM (BitVec 64) )
  writeReg ACTLR_EL2 (Sail.BitVec.updateSubrange w__0 31 0 (BitVec.slice r 0 32))
  writeReg _HACTLR r


/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n < 16 -/
noncomputable def DBGWVR_set (n : Nat) (value_name : (BitVec 32)) : SailM Unit := do
  let r : DBGWVR_Type := value_name
  let w__0 ← (( do readReg DBGWVR_EL1 ) : SailM (Vector (BitVec 64) 64) )
  let w__1 ← (( do readReg DBGWVR_EL1 ) : SailM (Vector (BitVec 64) 64) )
  writeReg DBGWVR_EL1 (vectorUpdate w__0 n
    (Sail.BitVec.updateSubrange (GetElem?.getElem! w__1 n) 31 0 (BitVec.slice r 0 32)))
  let w__2 ← (( do readReg _DBGWVR ) : SailM (Vector (BitVec 32) 16) )
  writeReg _DBGWVR (vectorUpdate w__2 n r)


/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n < 4 -/
noncomputable def ICV_AP0R_read (n : Nat) : SailM (BitVec 32) := do
  let w__0 ← (( do readReg _ICV_AP0R ) : SailM (Vector (BitVec 32) 4) )
  let r : ICV_AP0R_Type := (GetElem?.getElem! w__0 n)
  let w__1 ← (( do readReg ICV_AP0R_EL1 ) : SailM (Vector (BitVec 64) 4) )
  let r :=
    ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (GetElem?.getElem! w__1 n) 0 32)) : (BitVec 32))
  (pure (r))


/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n < 4 -/
noncomputable def ICV_AP0R_set (n : Nat) (value_name : (BitVec 32)) : SailM Unit := do
  let r : ICV_AP0R_Type := value_name
  let w__0 ← (( do readReg ICV_AP0R_EL1 ) : SailM (Vector (BitVec 64) 4) )
  let w__1 ← (( do readReg ICV_AP0R_EL1 ) : SailM (Vector (BitVec 64) 4) )
  writeReg ICV_AP0R_EL1 (vectorUpdate w__0 n
    (Sail.BitVec.updateSubrange (GetElem?.getElem! w__1 n) 31 0 (BitVec.slice r 0 32)))
  let w__2 ← (( do readReg _ICV_AP0R ) : SailM (Vector (BitVec 32) 4) )
  writeReg _ICV_AP0R (vectorUpdate w__2 n r)


noncomputable def HMAIR0_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : HMAIR0_Type := value_name
  let w__0 ← (( do readReg MAIR_EL2 ) : SailM (BitVec 64) )
  writeReg MAIR_EL2 (Sail.BitVec.updateSubrange w__0 31 0 (BitVec.slice r 0 32))
  writeReg _HMAIR0 r


noncomputable def DACR_NS_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : DACR_Type := value_name
  let w__0 ← (( do readReg DACR32_EL2 ) : SailM (BitVec 64) )
  writeReg DACR32_EL2 (Sail.BitVec.updateSubrange w__0 31 0 (BitVec.slice r 0 32))
  writeReg _DACR_NS r


/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n < 16 -/
noncomputable def DBGWCR_set (n : Nat) (value_name : (BitVec 32)) : SailM Unit := do
  let r : DBGWCR_Type := value_name
  let w__0 ← (( do readReg DBGWCR_EL1 ) : SailM (Vector (BitVec 64) 64) )
  let w__1 ← (( do readReg DBGWCR_EL1 ) : SailM (Vector (BitVec 64) 64) )
  writeReg DBGWCR_EL1 (vectorUpdate w__0 n
    (Sail.BitVec.updateSubrange (GetElem?.getElem! w__1 n) 31 0 (BitVec.slice r 0 32)))
  let w__2 ← (( do readReg _DBGWCR ) : SailM (Vector (BitVec 32) 16) )
  writeReg _DBGWCR (vectorUpdate w__2 n r)


noncomputable def Mk_DBGDEVID1_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_DBGDEVID1_Type_PCSROffset (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)


noncomputable def _update_DBGDEVID1_Type_PCSROffset (v : (BitVec 32)) (x : (BitVec 4)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 0 x)


noncomputable def _update_EDDEVID1_Type_PCSROffset (v : (BitVec 32)) (x : (BitVec 4)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 0 x)


noncomputable def _get_EDDEVID1_Type_PCSROffset (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)


noncomputable def PMINTENCLR_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : PMINTENCLR_Type := value_name
  let w__0 ← (( do readReg PMINTENCLR_EL1 ) : SailM (BitVec 64) )
  writeReg PMINTENCLR_EL1 (Sail.BitVec.updateSubrange w__0 31 0 (BitVec.slice r 0 32))
  writeReg _PMINTENCLR r


noncomputable def Mk_ID_MMFR4_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def TPIDRURW_NS_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _TPIDRURW_NS ) : SailM TPIDRURW_Type )
  let w__0 ← (( do readReg TPIDR_EL0 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 0 32)) : (BitVec 32))
  (pure (r))


noncomputable def TPIDRURW_NS_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : TPIDRURW_Type := value_name
  let w__0 ← (( do readReg TPIDR_EL0 ) : SailM (BitVec 64) )
  writeReg TPIDR_EL0 (Sail.BitVec.updateSubrange w__0 31 0 (BitVec.slice r 0 32))
  writeReg _TPIDRURW_NS r


/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n < 4 -/
noncomputable def ICV_AP1R_read (n : Nat) : SailM (BitVec 32) := do
  let w__0 ← (( do readReg _ICV_AP1R ) : SailM (Vector (BitVec 32) 4) )
  let r : ICV_AP1R_Type := (GetElem?.getElem! w__0 n)
  let w__1 ← (( do readReg ICV_AP1R_EL1 ) : SailM (Vector (BitVec 64) 4) )
  let r :=
    ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice (GetElem?.getElem! w__1 n) 0 32)) : (BitVec 32))
  (pure (r))


/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n < 4 -/
noncomputable def ICV_AP1R_set (n : Nat) (value_name : (BitVec 32)) : SailM Unit := do
  let r : ICV_AP1R_Type := value_name
  let w__0 ← (( do readReg ICV_AP1R_EL1 ) : SailM (Vector (BitVec 64) 4) )
  let w__1 ← (( do readReg ICV_AP1R_EL1 ) : SailM (Vector (BitVec 64) 4) )
  writeReg ICV_AP1R_EL1 (vectorUpdate w__0 n
    (Sail.BitVec.updateSubrange (GetElem?.getElem! w__1 n) 31 0 (BitVec.slice r 0 32)))
  let w__2 ← (( do readReg _ICV_AP1R ) : SailM (Vector (BitVec 32) 4) )
  writeReg _ICV_AP1R (vectorUpdate w__2 n r)


noncomputable def ADFSR_NS_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _ADFSR_NS ) : SailM ADFSR_Type )
  let w__0 ← (( do readReg AFSR0_EL1 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 0 32)) : (BitVec 32))
  (pure (r))


noncomputable def ADFSR_NS_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : ADFSR_Type := value_name
  let w__0 ← (( do readReg AFSR0_EL1 ) : SailM (BitVec 64) )
  writeReg AFSR0_EL1 (Sail.BitVec.updateSubrange w__0 31 0 (BitVec.slice r 0 32))
  writeReg _ADFSR_NS r


noncomputable def _get_CNTHCTL_Type_PL1PCEN (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)


noncomputable def _update_CNTHCTL_Type_PL1PCEN (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 1 x)


noncomputable def _get_CNTHCTL_Type_PL1PCTEN (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)


noncomputable def _update_CNTHCTL_Type_PL1PCTEN (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 0 0 x)


noncomputable def REVIDR_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _REVIDR ) : SailM REVIDR_Type )
  let w__0 ← (( do readReg REVIDR_EL1 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 0 32)) : (BitVec 32))
  (pure (r))


noncomputable def Mk_ID_MMFR1_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_ICC_MSRE_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMMIR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def MAIR0_S_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : MAIR0_Type := value_name
  let w__0 ← (( do readReg PRRR_S ) : SailM (BitVec 32) )
  writeReg PRRR_S (Sail.BitVec.updateSubrange w__0 31 0 (BitVec.slice r 0 32))
  writeReg _MAIR0_S r


noncomputable def Mk_FPSID_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_FPSID_Type_Subarchitecture (v : (BitVec 32)) : (BitVec 7) :=
  (Sail.BitVec.extractLsb v 22 16)


noncomputable def _update_FPSID_Type_Subarchitecture (v : (BitVec 32)) (x : (BitVec 7)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 22 16 x)


noncomputable def Mk_ICC_MCTLR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def TPIDRURO_NS_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _TPIDRURO_NS ) : SailM TPIDRURO_Type )
  let w__0 ← (( do readReg TPIDRRO_EL0 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 0 32)) : (BitVec 32))
  (pure (r))


noncomputable def TPIDRURO_NS_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : TPIDRURO_Type := value_name
  let w__0 ← (( do readReg TPIDRRO_EL0 ) : SailM (BitVec 64) )
  writeReg TPIDRRO_EL0 (Sail.BitVec.updateSubrange w__0 31 0 (BitVec.slice r 0 32))
  writeReg _TPIDRURO_NS r


noncomputable def undefined_DBGDTRTXext_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector_at (ℓ.child 0) 32)


noncomputable def Mk_DBGDTRTXext_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_DBGDTRTXext_Type_DTRTX (v : (BitVec 32)) : (BitVec 32) :=
  (Sail.BitVec.extractLsb v 31 0)


noncomputable def _update_DBGDTRTXext_Type_DTRTX (v : (BitVec 32)) (x : (BitVec 32)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 0 x)


noncomputable def _update_DBGDTRTXint_Type_DTRTX (v : (BitVec 32)) (x : (BitVec 32)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 0 x)


end ArmFull.Functions
