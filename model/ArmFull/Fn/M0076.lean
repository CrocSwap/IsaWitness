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

noncomputable def Mk_HDFGRTR2_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_HDFGRTR2_EL2_Type_nPMSSDATA (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)


noncomputable def _update_HDFGRTR2_EL2_Type_nPMSSDATA (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)


noncomputable def _get_HDFGRTR2_EL2_Type_nSPMDEVAFF_EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 18 18)


noncomputable def _update_HDFGRTR2_EL2_Type_nSPMDEVAFF_EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 18 18 x)


noncomputable def _get_HDFGRTR2_EL2_Type_nSPMID (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)


noncomputable def _update_HDFGRTR2_EL2_Type_nSPMID (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 17 17 x)


noncomputable def Mk_VMPIDR_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_VMPIDR_EL2_Type_Aff0 (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 7 0)


noncomputable def _update_VMPIDR_EL2_Type_Aff0 (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 0 x)


noncomputable def _update_MPIDR_EL1_Type_Aff0 (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 0 x)


noncomputable def _get_MPIDR_EL1_Type_Aff0 (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 7 0)


noncomputable def _get_MPIDR_Type_Aff0 (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 7 0)


noncomputable def _get_VMPIDR_Type_Aff0 (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 7 0)


noncomputable def Mk_ID_AA64MMFR3_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_ID_AA64MMFR3_EL1_Type_ADERR (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 59 56)


noncomputable def _update_ID_AA64MMFR3_EL1_Type_ADERR (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 59 56 x)


noncomputable def _get_ID_AA64MMFR3_EL1_Type_ANERR (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 47 44)


noncomputable def _update_ID_AA64MMFR3_EL1_Type_ANERR (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 47 44 x)


noncomputable def _get_ID_AA64MMFR3_EL1_Type_D128_2 (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 39 36)


noncomputable def _update_ID_AA64MMFR3_EL1_Type_D128_2 (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 39 36 x)


noncomputable def _get_ID_AA64MMFR3_EL1_Type_MEC (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 31 28)


noncomputable def _update_ID_AA64MMFR3_EL1_Type_MEC (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 28 x)


noncomputable def _get_ID_AA64MMFR3_EL1_Type_S1PIE (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 11 8)


noncomputable def _update_ID_AA64MMFR3_EL1_Type_S1PIE (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 8 x)


noncomputable def _get_ID_AA64MMFR3_EL1_Type_S1POE (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 19 16)


noncomputable def _update_ID_AA64MMFR3_EL1_Type_S1POE (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 19 16 x)


noncomputable def _get_ID_AA64MMFR3_EL1_Type_SCTLRX (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 7 4)


noncomputable def _update_ID_AA64MMFR3_EL1_Type_SCTLRX (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 4 x)


noncomputable def _get_ID_AA64MMFR3_EL1_Type_SDERR (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 55 52)


noncomputable def _update_ID_AA64MMFR3_EL1_Type_SDERR (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 55 52 x)


noncomputable def _get_ID_AA64MMFR3_EL1_Type_SNERR (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 43 40)


noncomputable def _update_ID_AA64MMFR3_EL1_Type_SNERR (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 43 40 x)


noncomputable def _get_ID_AA64MMFR3_EL1_Type_Spec_FPACC (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 63 60)


noncomputable def _update_ID_AA64MMFR3_EL1_Type_Spec_FPACC (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 60 x)


noncomputable def _get_ID_AA64MMFR3_EL1_Type_TCRX (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)


noncomputable def _update_ID_AA64MMFR3_EL1_Type_TCRX (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 0 x)


noncomputable def Mk_ICH_VTR_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_ICH_VTR_EL2_Type_ListRegs (v : (BitVec 64)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 4 0)


noncomputable def _update_ICH_VTR_EL2_Type_ListRegs (v : (BitVec 64)) (x : (BitVec 5)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 0 x)


noncomputable def _update_GICH_VTR_Type_ListRegs (v : (BitVec 32)) (x : (BitVec 5)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 4 0 x)


noncomputable def _update_ICH_VTR_Type_ListRegs (v : (BitVec 32)) (x : (BitVec 5)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 4 0 x)


noncomputable def _get_GICH_VTR_Type_ListRegs (v : (BitVec 32)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 4 0)


noncomputable def _get_ICH_VTR_Type_ListRegs (v : (BitVec 32)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 4 0)


noncomputable def _get_ICH_VTR_EL2_Type_PREbits (v : (BitVec 64)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 28 26)


noncomputable def _update_ICH_VTR_EL2_Type_PREbits (v : (BitVec 64)) (x : (BitVec 3)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 28 26 x)


noncomputable def _update_GICH_VTR_Type_PREbits (v : (BitVec 32)) (x : (BitVec 3)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 28 26 x)


noncomputable def _update_ICH_VTR_Type_PREbits (v : (BitVec 32)) (x : (BitVec 3)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 28 26 x)


noncomputable def _get_GICH_VTR_Type_PREbits (v : (BitVec 32)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 28 26)


noncomputable def _get_ICH_VTR_Type_PREbits (v : (BitVec 32)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 28 26)


noncomputable def _get_ICH_VTR_EL2_Type_TDS (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 19 19)


noncomputable def _update_ICH_VTR_EL2_Type_TDS (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 19 19 x)


noncomputable def _update_ICH_VTR_Type_TDS (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 19 19 x)


noncomputable def _get_ICH_VTR_Type_TDS (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 19 19)


noncomputable def _get_ICH_VTR_EL2_Type_nV4 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)


noncomputable def _update_ICH_VTR_EL2_Type_nV4 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 20 20 x)


noncomputable def _update_ICH_VTR_Type_nV4 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 20 20 x)


noncomputable def _get_ICH_VTR_Type_nV4 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)


noncomputable def Mk_ID_PFR1_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_ID_PFR1_EL1_Type_GenTimer (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 19 16)


noncomputable def _update_ID_PFR1_EL1_Type_GenTimer (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 19 16 x)


noncomputable def _get_ID_PFR1_Type_GenTimer (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 19 16)


noncomputable def _get_ID_PFR1_EL1_Type_MProgMod (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 11 8)


noncomputable def _update_ID_PFR1_EL1_Type_MProgMod (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 8 x)


noncomputable def _get_ID_PFR1_Type_MProgMod (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 11 8)


noncomputable def _get_ID_PFR1_EL1_Type_ProgMod (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)


noncomputable def _update_ID_PFR1_EL1_Type_ProgMod (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 0 x)


noncomputable def _get_ID_PFR1_Type_ProgMod (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)


noncomputable def _get_ID_PFR1_EL1_Type_Sec_frac (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 23 20)


noncomputable def _update_ID_PFR1_EL1_Type_Sec_frac (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 20 x)


noncomputable def _get_ID_PFR1_Type_Sec_frac (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 23 20)


noncomputable def _get_ID_PFR1_EL1_Type_Security (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 7 4)


noncomputable def _update_ID_PFR1_EL1_Type_Security (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 4 x)


noncomputable def _get_ID_PFR1_Type_Security (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 7 4)


noncomputable def _get_ID_PFR1_EL1_Type_Virt_frac (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 27 24)


noncomputable def _update_ID_PFR1_EL1_Type_Virt_frac (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 27 24 x)


noncomputable def _get_ID_PFR1_Type_Virt_frac (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 27 24)


noncomputable def _get_ID_PFR1_EL1_Type_Virtualization (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 15 12)


noncomputable def _update_ID_PFR1_EL1_Type_Virtualization (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 12 x)


noncomputable def _get_ID_PFR1_Type_Virtualization (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 15 12)


noncomputable def Mk_ICV_EOIR0_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_ID_DFR1_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def undefined_RNDRRS_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_RNDRRS_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_RNDRRS_Type_RNDRRS (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v 63 0)


noncomputable def _update_RNDRRS_Type_RNDRRS (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 0 x)


noncomputable def Mk_LORN_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_LORN_EL1_Type_Num (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 7 0)


noncomputable def _update_LORN_EL1_Type_Num (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 0 x)


noncomputable def Mk_ICV_IGRPEN0_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_CCSIDR_EL1_Type_Associativity (v : (BitVec 64)) : (BitVec 21) :=
  (Sail.BitVec.extractLsb v 23 3)


noncomputable def _update_CCSIDR_EL1_Type_Associativity (v : (BitVec 64)) (x : (BitVec 21)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 3 x)


noncomputable def _get_CCSIDR_Type_Associativity (v : (BitVec 32)) : (BitVec 21) :=
  (Sail.BitVec.extractLsb v 23 3)


noncomputable def _get_CCSIDR_EL1_Type_LineSize (v : (BitVec 64)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 2 0)


noncomputable def _update_CCSIDR_EL1_Type_LineSize (v : (BitVec 64)) (x : (BitVec 3)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 0 x)


noncomputable def _get_CCSIDR_Type_LineSize (v : (BitVec 32)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 2 0)


noncomputable def undefined_SMPRIMAP_EL2_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_SMPRIMAP_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def undefined_RNDR_Type (ℓ : ChoiceLabel) (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector_at (ℓ.child 0) 64)


noncomputable def Mk_RNDR_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_HFGRTR_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_HFGRTR_EL2_Type_AIDR_EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _update_HFGRTR_EL2_Type_AIDR_EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _get_HFGRTR_EL2_Type_CCSIDR_EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def _update_HFGRTR_EL2_Type_CCSIDR_EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def _get_HFGRTR_EL2_Type_CLIDR_EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)


noncomputable def _update_HFGRTR_EL2_Type_CLIDR_EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 10 x)


noncomputable def _get_HFGRTR_EL2_Type_CTR_EL0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 14 14)


noncomputable def _update_HFGRTR_EL2_Type_CTR_EL0 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 14 14 x)


noncomputable def _get_HFGRTR_EL2_Type_DCZID_EL0 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 15 15)


noncomputable def _update_HFGRTR_EL2_Type_DCZID_EL0 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 15 x)


noncomputable def _get_HFGRTR_EL2_Type_ERRIDR_EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 40 40)


noncomputable def _update_HFGRTR_EL2_Type_ERRIDR_EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 40 40 x)


noncomputable def _get_HFGRTR_EL2_Type_ERXFR_EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 42 42)


noncomputable def _update_HFGRTR_EL2_Type_ERXFR_EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 42 42 x)


noncomputable def _get_HFGRTR_EL2_Type_ERXPFGF_EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 46 46)


noncomputable def _update_HFGRTR_EL2_Type_ERXPFGF_EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 46 46 x)


noncomputable def _get_HFGRTR_EL2_Type_ISR_EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 18 18)


noncomputable def _update_HFGRTR_EL2_Type_ISR_EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 18 18 x)


noncomputable def _get_HFGRTR_EL2_Type_LORID_EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)


noncomputable def _update_HFGRTR_EL2_Type_LORID_EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 21 21 x)


noncomputable def _get_HFGRTR_EL2_Type_MIDR_EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 25 25)


noncomputable def _update_HFGRTR_EL2_Type_MIDR_EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 25 25 x)


noncomputable def _get_HFGRTR_EL2_Type_MPIDR_EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 26 26)


noncomputable def _update_HFGRTR_EL2_Type_MPIDR_EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 26 26 x)


noncomputable def _get_HFGRTR_EL2_Type_REVIDR_EL1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 28 28)


noncomputable def _update_HFGRTR_EL2_Type_REVIDR_EL1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 28 28 x)


noncomputable def Mk_ID_DFR0_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _update_ID_DFR0_EL1_Type_CopDbg (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 0 x)


noncomputable def _get_ID_DFR0_EL1_Type_CopSDbg (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 7 4)


noncomputable def _update_ID_DFR0_EL1_Type_CopSDbg (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 4 x)


noncomputable def _get_ID_DFR0_Type_CopSDbg (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 7 4)


noncomputable def _get_ID_DFR0_EL1_Type_CopTrc (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 15 12)


noncomputable def _update_ID_DFR0_EL1_Type_CopTrc (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 12 x)


noncomputable def _get_ID_DFR0_Type_CopTrc (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 15 12)


noncomputable def _get_ID_DFR0_EL1_Type_MMapDbg (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 11 8)


noncomputable def _update_ID_DFR0_EL1_Type_MMapDbg (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 8 x)


noncomputable def _get_ID_DFR0_Type_MMapDbg (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 11 8)


noncomputable def _get_ID_DFR0_EL1_Type_MMapTrc (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 19 16)


noncomputable def _update_ID_DFR0_EL1_Type_MMapTrc (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 19 16 x)


noncomputable def _get_ID_DFR0_Type_MMapTrc (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 19 16)


noncomputable def _get_ID_DFR0_EL1_Type_MProfDbg (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 23 20)


noncomputable def _update_ID_DFR0_EL1_Type_MProfDbg (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 23 20 x)


noncomputable def _get_ID_DFR0_Type_MProfDbg (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 23 20)


noncomputable def _get_ID_DFR0_EL1_Type_PerfMon (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 27 24)


noncomputable def _update_ID_DFR0_EL1_Type_PerfMon (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 27 24 x)


noncomputable def _get_ID_DFR0_Type_PerfMon (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 27 24)


noncomputable def Mk_ICV_IGRPEN1_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_PMXEVCNTR_EL0_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_PMXEVCNTR_EL0_Type_PMEVCNTR (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v 63 0)


noncomputable def _update_PMXEVCNTR_EL0_Type_PMEVCNTR (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 0 x)


noncomputable def Mk_HFGWTR2_EL2_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_ICC_SGI1R_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def Mk_MVFR2_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_MVFR2_EL1_Type_FPMisc (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 7 4)


noncomputable def _update_MVFR2_EL1_Type_FPMisc (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 4 x)


noncomputable def _get_MVFR2_Type_FPMisc (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 7 4)


noncomputable def _get_MVFR2_EL1_Type_SIMDMisc (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)


noncomputable def _update_MVFR2_EL1_Type_SIMDMisc (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 0 x)


noncomputable def _get_MVFR2_Type_SIMDMisc (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)


noncomputable def Mk_DBGAUTHSTATUS_EL1_Type (v : (BitVec 64)) : (BitVec 64) :=
  v


noncomputable def _get_DBGAUTHSTATUS_EL1_Type_NSID (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 1 0)


noncomputable def _update_DBGAUTHSTATUS_EL1_Type_NSID (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 0 x)


noncomputable def _update_CTIAUTHSTATUS_Type_NSID (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 0 x)


noncomputable def _update_DBGAUTHSTATUS_Type_NSID (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 0 x)


noncomputable def _update_PMAUTHSTATUS_Type_NSID (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 0 x)


noncomputable def _get_CTIAUTHSTATUS_Type_NSID (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 1 0)


noncomputable def _get_DBGAUTHSTATUS_Type_NSID (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 1 0)


noncomputable def _get_PMAUTHSTATUS_Type_NSID (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 1 0)


noncomputable def _get_DBGAUTHSTATUS_EL1_Type_NSNID (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 3 2)


noncomputable def _update_DBGAUTHSTATUS_EL1_Type_NSNID (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 2 x)


noncomputable def _update_CTIAUTHSTATUS_Type_NSNID (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 2 x)


noncomputable def _update_DBGAUTHSTATUS_Type_NSNID (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 2 x)


noncomputable def _update_PMAUTHSTATUS_Type_NSNID (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 2 x)


noncomputable def _get_CTIAUTHSTATUS_Type_NSNID (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 3 2)


noncomputable def _get_DBGAUTHSTATUS_Type_NSNID (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 3 2)


noncomputable def _get_PMAUTHSTATUS_Type_NSNID (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 3 2)


noncomputable def _get_DBGAUTHSTATUS_EL1_Type_RLID (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 13 12)


noncomputable def _update_DBGAUTHSTATUS_EL1_Type_RLID (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 13 12 x)


noncomputable def _update_PMAUTHSTATUS_Type_RLID (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 13 12 x)


noncomputable def _get_PMAUTHSTATUS_Type_RLID (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 13 12)


noncomputable def _get_DBGAUTHSTATUS_EL1_Type_RLNID (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 15 14)


noncomputable def _update_DBGAUTHSTATUS_EL1_Type_RLNID (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 14 x)


noncomputable def _update_PMAUTHSTATUS_Type_RLNID (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 15 14 x)


noncomputable def _get_PMAUTHSTATUS_Type_RLNID (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 15 14)


noncomputable def _get_DBGAUTHSTATUS_EL1_Type_RTID (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 25 24)


noncomputable def _update_DBGAUTHSTATUS_EL1_Type_RTID (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 25 24 x)


noncomputable def _update_PMAUTHSTATUS_Type_RTID (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 25 24 x)


noncomputable def _get_PMAUTHSTATUS_Type_RTID (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 25 24)


noncomputable def _get_DBGAUTHSTATUS_EL1_Type_RTNID (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 27 26)


noncomputable def _update_DBGAUTHSTATUS_EL1_Type_RTNID (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 27 26 x)


noncomputable def _update_PMAUTHSTATUS_Type_RTNID (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 27 26 x)


noncomputable def _get_PMAUTHSTATUS_Type_RTNID (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 27 26)


noncomputable def _get_DBGAUTHSTATUS_EL1_Type_SID (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 5 4)


noncomputable def _update_DBGAUTHSTATUS_EL1_Type_SID (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 4 x)


noncomputable def _update_DBGAUTHSTATUS_Type_SID (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 5 4 x)


noncomputable def _update_PMAUTHSTATUS_Type_SID (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 5 4 x)


noncomputable def _get_DBGAUTHSTATUS_Type_SID (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 5 4)


noncomputable def _get_PMAUTHSTATUS_Type_SID (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 5 4)


noncomputable def _get_DBGAUTHSTATUS_EL1_Type_SNID (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 7 6)


end ArmFull.Functions
