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

noncomputable def _get_GICR_ISENABLER0_Type_Set_enable_bit8 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)


noncomputable def _update_GICR_ISENABLER0_Type_Set_enable_bit8 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 8 8 x)


noncomputable def _get_GICR_ISENABLER0_Type_Set_enable_bit9 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)


noncomputable def _update_GICR_ISENABLER0_Type_Set_enable_bit9 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 9 9 x)


noncomputable def Mk_CTICIDR2_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_CTICIDR2_Type_PRMBL_2 (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 7 0)


noncomputable def _update_CTICIDR2_Type_PRMBL_2 (v : (BitVec 32)) (x : (BitVec 8)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 7 0 x)


noncomputable def _update_AMCIDR2_Type_PRMBL_2 (v : (BitVec 32)) (x : (BitVec 8)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 7 0 x)


noncomputable def _update_EDCIDR2_Type_PRMBL_2 (v : (BitVec 32)) (x : (BitVec 8)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 7 0 x)


noncomputable def _update_PMCIDR2_Type_PRMBL_2 (v : (BitVec 32)) (x : (BitVec 8)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 7 0 x)


noncomputable def _get_AMCIDR2_Type_PRMBL_2 (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 7 0)


noncomputable def _get_EDCIDR2_Type_PRMBL_2 (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 7 0)


noncomputable def _get_PMCIDR2_Type_PRMBL_2 (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 7 0)


noncomputable def Mk_EDRCR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_EDRCR_Type_CBRRQ (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)


noncomputable def _update_EDRCR_Type_CBRRQ (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 4 4 x)


noncomputable def _get_EDRCR_Type_CSE (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _update_EDRCR_Type_CSE (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _get_EDRCR_Type_CSPA (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def _update_EDRCR_Type_CSPA (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def Mk_GICV_PMR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_EDDEVID_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_EDDEVID_Type_DebugPower (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 7 4)


noncomputable def _update_EDDEVID_Type_DebugPower (v : (BitVec 32)) (x : (BitVec 4)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 7 4 x)


noncomputable def Mk_GICC_DIR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_EDCIDR0_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_GITS_MPAMIDR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_GICD_SGIR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_GICD_SGIR_Type_CPUTargetList (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 23 16)


noncomputable def _update_GICD_SGIR_Type_CPUTargetList (v : (BitVec 32)) (x : (BitVec 8)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 23 16 x)


noncomputable def _get_GICD_SGIR_Type_NSATT (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 15 15)


noncomputable def _update_GICD_SGIR_Type_NSATT (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 15 15 x)


noncomputable def _get_GICD_SGIR_Type_TargetListFilter (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 25 24)


noncomputable def _update_GICD_SGIR_Type_TargetListFilter (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 25 24 x)


noncomputable def Mk_GICH_VMCR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_EDLAR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_GICC_AEOIR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_GICC_AHPPIR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_GICR_SYNCR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_GICC_ABPR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_CTIPIDR4_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_GITS_MPIDR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_EDCIDR2_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_GICD_SETSPI_NSR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_CNTID_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_CNTID_Type_CNTSC (v : (BitVec 32)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)


noncomputable def _update_CNTID_Type_CNTSC (v : (BitVec 32)) (x : (BitVec 4)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 0 x)


noncomputable def Mk_GITS_IIDR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_EDPIDR0_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_CTIAUTHSTATUS_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_GICH_HCR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_GICH_HCR_Type_EOICount (v : (BitVec 32)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 31 27)


noncomputable def _update_GICH_HCR_Type_EOICount (v : (BitVec 32)) (x : (BitVec 5)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 27 x)


noncomputable def Mk_GICC_BPR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_CTIDEVID_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_CTIDEVID_Type_EXTMUXNUM (v : (BitVec 32)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 4 0)


noncomputable def _update_CTIDEVID_Type_EXTMUXNUM (v : (BitVec 32)) (x : (BitVec 5)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 4 0 x)


noncomputable def _get_CTIDEVID_Type_INOUT (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 25 24)


noncomputable def _update_CTIDEVID_Type_INOUT (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 25 24 x)


noncomputable def _get_CTIDEVID_Type_NUMCHAN (v : (BitVec 32)) : (BitVec 6) :=
  (Sail.BitVec.extractLsb v 21 16)


noncomputable def _update_CTIDEVID_Type_NUMCHAN (v : (BitVec 32)) (x : (BitVec 6)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 21 16 x)


noncomputable def _get_CTIDEVID_Type_NUMTRIG (v : (BitVec 32)) : (BitVec 6) :=
  (Sail.BitVec.extractLsb v 13 8)


noncomputable def _update_CTIDEVID_Type_NUMTRIG (v : (BitVec 32)) (x : (BitVec 6)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 13 8 x)


noncomputable def Mk_GICD_SETSPI_SR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_GICR_STATUSR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_GICC_EOIR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_EDPIDR2_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_CNTNSAR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def _get_CNTNSAR_Type_NS2 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)


noncomputable def _update_CNTNSAR_Type_NS2 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)


noncomputable def _get_CNTNSAR_Type_NS3 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)


noncomputable def _update_CNTNSAR_Type_NS3 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 3 x)


noncomputable def _get_CNTNSAR_Type_NS4 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)


noncomputable def _update_CNTNSAR_Type_NS4 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 4 4 x)


noncomputable def _get_CNTNSAR_Type_NS5 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)


noncomputable def _update_CNTNSAR_Type_NS5 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 5 5 x)


noncomputable def _get_CNTNSAR_Type_NS6 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)


noncomputable def _update_CNTNSAR_Type_NS6 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 6 6 x)


noncomputable def _get_CNTNSAR_Type_NS7 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)


noncomputable def _update_CNTNSAR_Type_NS7 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 7 7 x)


noncomputable def Mk_EDITCTRL_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_GICD_IIDR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_EDCIDR1_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_GICC_AIAR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_AMPIDR2_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_AMPIDR4_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_AMIIDR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_AMPIDR3_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_AMCIDR3_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_AMDEVARCH_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_AMPIDR0_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_AMCIDR2_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_AMCIDR0_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_AMPIDR1_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_AMCIDR1_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_AMDEVTYPE_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def HACTLR2_read (_ : Unit) : SailM (BitVec 32) := do
  let r ← (( do readReg _HACTLR2 ) : SailM HACTLR2_Type )
  let w__0 ← (( do readReg ACTLR_EL2 ) : SailM (BitVec 64) )
  let r := ((Sail.BitVec.updateSubrange r 31 0 (BitVec.slice w__0 32 32)) : (BitVec 32))
  (pure (r))


noncomputable def HACTLR2_write (value_name : (BitVec 32)) : SailM Unit := do
  let r : HACTLR2_Type := value_name
  let w__0 ← (( do readReg ACTLR_EL2 ) : SailM (BitVec 64) )
  writeReg ACTLR_EL2 (Sail.BitVec.updateSubrange w__0 63 32 (BitVec.slice r 0 32))
  writeReg _HACTLR2 r


noncomputable def Mk_PMAUTHSTATUS_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMCGCR0_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMCIDR0_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMCIDR1_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMCIDR2_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMCIDR3_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMDEVID_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMDEVTYPE_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMITCTRL_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMLAR_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMPIDR0_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMPIDR1_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMPIDR2_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMPIDR3_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def Mk_PMPIDR4_Type (v : (BitVec 32)) : (BitVec 32) :=
  v


noncomputable def __get_ICC_AP0R_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : ICC_AP0R_EL1_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFF00000000#64))


noncomputable def __get_VBAR_EL2 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : VBAR_EL2_Type := value_name
  (tmp &&& (Sail.BitVec.castWidth (m := 64) (Complement.complement
      (Sail.BitVec.zeroExtend 0x1F#8 64))))


noncomputable def __get_HFGITR2_EL2 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : HFGITR2_EL2_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFFFFFFFFFF#64))


noncomputable def __get_ICV_AP0R_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : ICV_AP0R_EL1_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFF00000000#64))


noncomputable def __get_VBAR_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : VBAR_EL1_Type := value_name
  (tmp &&& (Sail.BitVec.castWidth (m := 64) (Complement.complement
      (Sail.BitVec.zeroExtend 0x1F#8 64))))


noncomputable def __get_CNTFRQ_EL0 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : CNTFRQ_EL0_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFF00000000#64))


noncomputable def __get_DBGDTRRX_EL0 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : DBGDTRRX_EL0_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFF00000000#64))


noncomputable def __get_OSDTRRX_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : OSDTRRX_EL1_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFF00000000#64))


noncomputable def __get_OSDTRTX_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : OSDTRTX_EL1_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFF00000000#64))


noncomputable def __get_VBAR_EL3 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : VBAR_EL3_Type := value_name
  (tmp &&& (Sail.BitVec.castWidth (m := 64) (Complement.complement
      (Sail.BitVec.zeroExtend 0x7FF#12 64))))


noncomputable def __get_ID_AA64AFR1_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : ID_AA64AFR1_EL1_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFFFFFFFFFF#64))


noncomputable def __get_ID_AA64AFR0_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : ID_AA64AFR0_EL1_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFF00000000#64))


noncomputable def __get_DBGDSAR (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : DBGDSAR_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFFFFFFFFFF#64))


noncomputable def __get_JOSCR (value_name : (BitVec 32)) : (BitVec 32) :=
  let tmp : JOSCR_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFF#32))


noncomputable def __get_JIDR (value_name : (BitVec 32)) : (BitVec 32) :=
  let tmp : JIDR_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFF#32))


noncomputable def __get_VBAR (value_name : (BitVec 32)) : (BitVec 32) :=
  let tmp : VBAR_Type := value_name
  (tmp &&& (Sail.BitVec.castWidth (m := 32) (Complement.complement
      (Sail.BitVec.zeroExtend 0x1F#8 32))))


noncomputable def __get_VBAR_NS (value_name : (BitVec 32)) : (BitVec 32) :=
  let tmp : VBAR_Type := value_name
  (tmp &&& (Sail.BitVec.castWidth (m := 32) (Complement.complement
      (Sail.BitVec.zeroExtend 0x1F#8 32))))


noncomputable def __get_VBAR_S (value_name : (BitVec 32)) : (BitVec 32) :=
  let tmp : VBAR_Type := value_name
  (tmp &&& (Sail.BitVec.castWidth (m := 32) (Complement.complement
      (Sail.BitVec.zeroExtend 0x1F#8 32))))


noncomputable def __get_HVBAR (value_name : (BitVec 32)) : (BitVec 32) :=
  let tmp : HVBAR_Type := value_name
  (tmp &&& (Sail.BitVec.castWidth (m := 32) (Complement.complement
      (Sail.BitVec.zeroExtend 0x1F#8 32))))


noncomputable def __get_FCSEIDR (value_name : (BitVec 32)) : (BitVec 32) :=
  let tmp : FCSEIDR_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFF#32))


noncomputable def __get_JMCR (value_name : (BitVec 32)) : (BitVec 32) :=
  let tmp : JMCR_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFF#32))


noncomputable def __get_DBGWFAR (value_name : (BitVec 32)) : (BitVec 32) :=
  let tmp : DBGWFAR_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFF#32))


noncomputable def __get_DBGDEVID2 (value_name : (BitVec 32)) : (BitVec 32) :=
  let tmp : DBGDEVID2_Type := value_name
  (tmp &&& (Complement.complement 0xFFFFFFFF#32))


/-- Type quantifiers: Rt : Int, k_acq_rel : Bool, k_sign_extend : Bool, size : Int -/
noncomputable def AArch32_SetLSInstructionSyndrome (size : Int) (sign_extend : Bool) (Rt : Int) (acq_rel : Bool) : Unit :=
  ()


noncomputable def BPIALL (_ : Unit) : Unit :=
  ()


noncomputable def BPIALLIS (_ : Unit) : Unit :=
  ()


noncomputable def BPIMVA (val_name : (BitVec 32)) : Unit :=
  ()


noncomputable def CP15DMB (_ : Unit) : Unit :=
  ()


noncomputable def CP15DSB (_ : Unit) : Unit :=
  ()


noncomputable def CP15ISB (_ : Unit) : Unit :=
  ()


noncomputable def CommitTransactionalWrites (_ : Unit) : Unit :=
  ()


noncomputable def ConstrainUnpredictableProcedure (which : Unpredictable) : Unit :=
  ()


noncomputable def ConsumptionOfSpeculativeDataBarrier (_ : Unit) : SailM Unit := do
  (sail_barrier_ext (Barrier_CSDB ()))


noncomputable def DC_CIGDPAPA (val_name : (BitVec 64)) : Unit :=
  ()


noncomputable def DC_CIPAPA (val_name : (BitVec 64)) : Unit :=
  ()


noncomputable def Hint_CLRBHB (_ : Unit) : Unit :=
  ()


noncomputable def Hint_DGH (_ : Unit) : Unit :=
  ()


noncomputable def Hint_PreloadData (address : (BitVec 32)) : Unit :=
  ()


noncomputable def Hint_PreloadDataForWrite (address : (BitVec 32)) : Unit :=
  ()


noncomputable def Hint_PreloadInstr (address : (BitVec 32)) : Unit :=
  ()


/-- Type quantifiers: count : Int, length : Int, reuse : Int, stride : Int -/
noncomputable def Hint_RangePrefetch (address : (BitVec 64)) (length : Int) (stride : Int) (count : Int) (reuse : Int) (operation : (BitVec 6)) : Unit :=
  ()


noncomputable def Hint_Yield (_ : Unit) : Unit :=
  ()


noncomputable def ProfilingSynchronizationBarrier (_ : Unit) : Unit :=
  ()


noncomputable def SendEvent (_ : Unit) : Unit :=
  ()


noncomputable def SetIss2 (rs : (BitVec 5)) : Unit :=
  ()


noncomputable def SetLoadStoreType (instr : (BitVec 2)) : Unit :=
  ()


noncomputable def SpeculativeStoreBypassBarrierToPA (_ : Unit) : Unit :=
  ()


noncomputable def SpeculativeStoreBypassBarrierToVA (_ : Unit) : SailM Unit := do
  (sail_barrier (Barrier_SSBB ()))


noncomputable def StartTrackingTransactionalReadsWrites (_ : Unit) : Unit :=
  ()


noncomputable def return_exception (x : (BitVec 56)) : SailM Unit := do
  (sail_return_exception x)


noncomputable def Init_Devices (_ : Unit) : SailM Unit := do
  writeReg __GIC_Pending none
  writeReg __GIC_Active none


noncomputable def ExclusiveMonitorsStatus (_ : Unit) : SailM (BitVec 1) := do
  (undefined_bitvector_at (← occLabel 2887) 1)


/-- Type quantifiers: Rt : Int, k_acq_rel : Bool, k_sign_extend : Bool, k_sixty_four : Bool, size :
  Int -/
noncomputable def AArch64_SetLSInstructionSyndrome (size : Int) (sign_extend : Bool) (Rt : Int) (sixty_four : Bool) (acq_rel : Bool) : Unit :=
  ()


noncomputable def DataMemoryBarrier (domain : MBReqDomain) (types : MBReqTypes) : SailM Unit := do
  (sail_barrier
    (Barrier_DMB
      { domain := domain
        types := types
        nXS := false }))


/-- Type quantifiers: k_nXS : Bool -/
noncomputable def DataSynchronizationBarrier (domain : MBReqDomain) (types : MBReqTypes) (nXS : Bool) : SailM Unit := do
  (sail_barrier
    (Barrier_DSB
      { domain := domain
        types := types
        nXS := nXS }))


noncomputable def InstructionSynchronizationBarrier (_ : Unit) : SailM Unit := do
  (sail_barrier (Barrier_ISB ()))


noncomputable def SpeculationBarrier (_ : Unit) : SailM Unit := do
  (sail_barrier (Barrier_SB ()))


noncomputable def __ArmCertFpcrRead (value_name : (BitVec 64)) : SailM (BitVec 64) := do
  let kept ← (( do (undefined_bool_at (← occLabel 1000001) ()) ) : SailM Bool )
  (pure (if (kept : Bool)
    then value_name
    else
      (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange value_name 21 20 0b00#2) 18 16 0b000#3)))


/-- Type quantifiers: t : Int -/
noncomputable def AArch64_ImpDefSysRegRead (op0 : (BitVec 2)) (op1 : (BitVec 3)) (CRn : (BitVec 4)) (CRm : (BitVec 4)) (op2 : (BitVec 3)) (t : Int) : SailM Unit := do
  sailThrow ((Error_Undefined ()))


/-- Type quantifiers: t : Int -/
noncomputable def AArch64_ImpDefSysRegWrite (op0 : (BitVec 2)) (op1 : (BitVec 3)) (CRn : (BitVec 4)) (CRm : (BitVec 4)) (op2 : (BitVec 3)) (t : Int) : SailM Unit := do
  sailThrow ((Error_Undefined ()))


/-- Type quantifiers: s : Int -/
noncomputable def SPMCNTENCLR_EL0_set (s : Int) (value_name : (BitVec 64)) : Unit :=
  ()


/-- Type quantifiers: s : Int -/
noncomputable def SPMCNTENSET_EL0_set (s : Int) (value_name : (BitVec 64)) : Unit :=
  ()


/-- Type quantifiers: s : Int -/
noncomputable def SPMCR_EL0_set (s : Int) (value_name : (BitVec 64)) : Unit :=
  ()


/-- Type quantifiers: n : Int, s : Int -/
noncomputable def SPMEVCNTR_EL0_set (s : Int) (n : Int) (value_name : (BitVec 64)) : Unit :=
  ()


/-- Type quantifiers: n : Int, s : Int -/
noncomputable def SPMEVFILT2R_EL0_set (s : Int) (n : Int) (value_name : (BitVec 64)) : Unit :=
  ()


/-- Type quantifiers: n : Int, s : Int -/
noncomputable def SPMEVFILTR_EL0_set (s : Int) (n : Int) (value_name : (BitVec 64)) : Unit :=
  ()


/-- Type quantifiers: n : Int, s : Int -/
noncomputable def SPMEVTYPER_EL0_set (s : Int) (n : Int) (value_name : (BitVec 64)) : Unit :=
  ()


end ArmFull.Functions
