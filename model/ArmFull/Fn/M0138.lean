module public import Sail
public import ArmFull.Defs
public import ArmFull.SpecializationV1
public import ArmFull.AbstractReal
public import ArmFull.ArmExtrasFork
public import ArmFull.Fn.M0020
public import ArmFull.Fn.M0035
public import ArmFull.Fn.M0040
public import ArmFull.Fn.M0043
public import ArmFull.Fn.M0048
public import ArmFull.Fn.M0049
public import ArmFull.Fn.M0050
public import ArmFull.Fn.M0063
public import ArmFull.Fn.M0064
public import ArmFull.Fn.M0065
public import ArmFull.Fn.M0066
public import ArmFull.Fn.M0084
public import ArmFull.Fn.M0085
public import ArmFull.Fn.M0086 set_option backward.proofsInPublic true @[expose] public section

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

noncomputable def _set_GICR_CTLR_Type_DPG0 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_CTLR_Type_DPG0 r v)


noncomputable def _set_GICR_CTLR_Type_DPG1NS (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_CTLR_Type_DPG1NS r v)


noncomputable def _set_GICR_CTLR_Type_DPG1S (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_CTLR_Type_DPG1S r v)


noncomputable def _set_GICR_CTLR_Type_EnableLPIs (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_CTLR_Type_EnableLPIs r v)


noncomputable def _set_GICR_CTLR_Type_UWP (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_CTLR_Type_UWP r v)


noncomputable def _set_CNTFID0_Type_Frequency (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 32)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CNTFID0_Type_Frequency r v)


noncomputable def _set_GICD_TYPER_Type_CPUNumber (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 3)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICD_TYPER_Type_CPUNumber r v)


noncomputable def _set_GICD_TYPER_Type_DVIS (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICD_TYPER_Type_DVIS r v)


noncomputable def _set_GICD_TYPER_Type_ESPI (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICD_TYPER_Type_ESPI r v)


noncomputable def _set_GICD_TYPER_Type_ESPI_range (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 5)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICD_TYPER_Type_ESPI_range r v)


noncomputable def _set_GICD_TYPER_Type_ITLinesNumber (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 5)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICD_TYPER_Type_ITLinesNumber r v)


noncomputable def _set_GICD_TYPER_Type_LPIS (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICD_TYPER_Type_LPIS r v)


noncomputable def _set_GICD_TYPER_Type_MBIS (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICD_TYPER_Type_MBIS r v)


noncomputable def _set_GICD_TYPER_Type_No1N (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICD_TYPER_Type_No1N r v)


noncomputable def _set_GICD_TYPER_Type_SecurityExtn (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICD_TYPER_Type_SecurityExtn r v)


noncomputable def _set_GICD_TYPER_Type_num_LPIs (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 5)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICD_TYPER_Type_num_LPIs r v)


noncomputable def _set_CTICIDR0_Type_PRMBL_0 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 8)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CTICIDR0_Type_PRMBL_0 r v)


noncomputable def _set_AMCIDR0_Type_PRMBL_0 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 8)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_AMCIDR0_Type_PRMBL_0 r v)


noncomputable def _set_EDCIDR0_Type_PRMBL_0 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 8)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_EDCIDR0_Type_PRMBL_0 r v)


noncomputable def _set_PMCIDR0_Type_PRMBL_0 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 8)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCIDR0_Type_PRMBL_0 r v)


noncomputable def _set_CTIITCTRL_Type_IME (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CTIITCTRL_Type_IME r v)


noncomputable def _set_EDITCTRL_Type_IME (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_EDITCTRL_Type_IME r v)


noncomputable def _set_PMITCTRL_Type_IME (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMITCTRL_Type_IME r v)


noncomputable def _set_GITS_STATUSR_Type_Overflow (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GITS_STATUSR_Type_Overflow r v)


noncomputable def _set_GITS_STATUSR_Type_Syndrome (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GITS_STATUSR_Type_Syndrome r v)


noncomputable def _set_GICC_CTLR_Type_EOImodeS (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICC_CTLR_Type_EOImodeS r v)


noncomputable def _set_GICC_CTLR_Type_FIQBypDisGrp0 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICC_CTLR_Type_FIQBypDisGrp0 r v)


noncomputable def _set_GICC_CTLR_Type_FIQEn (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICC_CTLR_Type_FIQEn r v)


noncomputable def _set_GICV_CTLR_Type_FIQEn (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICV_CTLR_Type_FIQEn r v)


noncomputable def _set_GICC_CTLR_Type_IRQBypDisGrp0 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICC_CTLR_Type_IRQBypDisGrp0 r v)


noncomputable def _set_EDPIDR4_Type_DES_2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_EDPIDR4_Type_DES_2 r v)


noncomputable def _set_AMPIDR4_Type_DES_2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_AMPIDR4_Type_DES_2 r v)


noncomputable def _set_CTIPIDR4_Type_DES_2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CTIPIDR4_Type_DES_2 r v)


noncomputable def _set_PMPIDR4_Type_DES_2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMPIDR4_Type_DES_2 r v)


noncomputable def _set_CTICONTROL_Type_GLBEN (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CTICONTROL_Type_GLBEN r v)


noncomputable def _set_GICR_INMIR0_Type_nmi0 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi0 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi1 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi1 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi10 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi10 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi11 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi11 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi12 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi12 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi13 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi13 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi14 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi14 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi15 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi15 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi16 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi16 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi17 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi17 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi18 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi18 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi19 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi19 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi2 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi20 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi20 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi21 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi21 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi22 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi22 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi23 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi23 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi24 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi24 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi25 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi25 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi26 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi26 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi27 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi27 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi28 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi28 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi29 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi29 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi3 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi3 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi30 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi30 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi31 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi31 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi4 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi4 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi5 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi5 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi6 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi6 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi7 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi7 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi8 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi8 r v)


noncomputable def _set_GICR_INMIR0_Type_nmi9 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_INMIR0_Type_nmi9 r v)


noncomputable def _set_GICV_CTLR_Type_AckCtl (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICV_CTLR_Type_AckCtl r v)


noncomputable def _set_GICV_CTLR_Type_EnableGrp1 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICV_CTLR_Type_EnableGrp1 r v)


noncomputable def _set_EDDEVID1_Type_HSR (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_EDDEVID1_Type_HSR r v)


noncomputable def _set_EDPRCR_Type_COREPURQ (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_EDPRCR_Type_COREPURQ r v)


noncomputable def _set_EDPRCR_Type_CWRR (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_EDPRCR_Type_CWRR r v)


noncomputable def _set_GICR_VSGIPENDR_Type_Busy (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_VSGIPENDR_Type_Busy r v)


noncomputable def _set_GICR_SYNCR_Type_Busy (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_SYNCR_Type_Busy r v)


noncomputable def _set_GICR_VSGIPENDR_Type_Pending (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 16)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_VSGIPENDR_Type_Pending r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit0 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit0 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit1 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit1 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit10 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit10 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit11 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit11 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit12 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit12 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit13 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit13 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit14 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit14 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit15 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit15 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit16 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit16 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit17 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit17 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit18 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit18 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit19 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit19 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit2 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit20 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit20 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit21 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit21 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit22 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit22 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit23 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit23 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit24 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit24 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit25 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit25 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit26 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit26 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit27 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit27 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit28 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit28 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit29 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit29 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit3 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit3 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit30 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit30 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit31 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit31 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit4 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit4 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit5 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit5 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit6 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit6 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit7 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit7 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit8 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit8 r v)


noncomputable def _set_GICR_ISENABLER0_Type_Set_enable_bit9 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICR_ISENABLER0_Type_Set_enable_bit9 r v)


noncomputable def _set_CTICIDR2_Type_PRMBL_2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 8)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CTICIDR2_Type_PRMBL_2 r v)


noncomputable def _set_AMCIDR2_Type_PRMBL_2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 8)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_AMCIDR2_Type_PRMBL_2 r v)


noncomputable def _set_EDCIDR2_Type_PRMBL_2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 8)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_EDCIDR2_Type_PRMBL_2 r v)


noncomputable def _set_PMCIDR2_Type_PRMBL_2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 8)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_PMCIDR2_Type_PRMBL_2 r v)


noncomputable def _set_EDRCR_Type_CBRRQ (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_EDRCR_Type_CBRRQ r v)


noncomputable def _set_EDRCR_Type_CSE (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_EDRCR_Type_CSE r v)


noncomputable def _set_EDRCR_Type_CSPA (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_EDRCR_Type_CSPA r v)


noncomputable def _set_EDDEVID_Type_DebugPower (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_EDDEVID_Type_DebugPower r v)


noncomputable def _set_GICD_SGIR_Type_CPUTargetList (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 8)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICD_SGIR_Type_CPUTargetList r v)


noncomputable def _set_GICD_SGIR_Type_NSATT (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICD_SGIR_Type_NSATT r v)


noncomputable def _set_GICD_SGIR_Type_TargetListFilter (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 2)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICD_SGIR_Type_TargetListFilter r v)


noncomputable def _set_CNTID_Type_CNTSC (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 4)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CNTID_Type_CNTSC r v)


noncomputable def _set_GICH_HCR_Type_EOICount (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 5)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_GICH_HCR_Type_EOICount r v)


noncomputable def _set_CTIDEVID_Type_EXTMUXNUM (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 5)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CTIDEVID_Type_EXTMUXNUM r v)


noncomputable def _set_CTIDEVID_Type_INOUT (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 2)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CTIDEVID_Type_INOUT r v)


noncomputable def _set_CTIDEVID_Type_NUMCHAN (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 6)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CTIDEVID_Type_NUMCHAN r v)


noncomputable def _set_CTIDEVID_Type_NUMTRIG (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 6)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CTIDEVID_Type_NUMTRIG r v)


noncomputable def _set_CNTNSAR_Type_NS2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CNTNSAR_Type_NS2 r v)


noncomputable def _set_CNTNSAR_Type_NS3 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CNTNSAR_Type_NS3 r v)


noncomputable def _set_CNTNSAR_Type_NS4 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CNTNSAR_Type_NS4 r v)


noncomputable def _set_CNTNSAR_Type_NS5 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CNTNSAR_Type_NS5 r v)


noncomputable def _set_CNTNSAR_Type_NS6 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CNTNSAR_Type_NS6 r v)


noncomputable def _set_CNTNSAR_Type_NS7 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← (( do (reg_deref r_ref) ) : SailM (BitVec 32) )
  writeRegRef r_ref (_update_CNTNSAR_Type_NS7 r v)


noncomputable def __get_ID_AA64MMFR2_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : ID_AA64MMFR2_EL1_Type := value_name
  (Mk_ID_AA64MMFR2_EL1_Type
    (tmp &&& (Sail.BitVec.castWidth (m := 64) (Complement.complement
        (Sail.BitVec.zeroExtend 0xF00000000000#48 64)))))


noncomputable def __get_VTCR_EL2 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : VTCR_EL2_Type := value_name
  (Mk_VTCR_EL2_Type
    ((tmp &&& (Complement.complement 0xFFFFEC8001900000#64)) ||| (Sail.BitVec.castWidth (m := 64) (Sail.BitVec.zeroExtend
        0x80000000#32 64))))


noncomputable def __get_HDFGRTR_EL2 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : HDFGRTR_EL2_Type := value_name
  (Mk_HDFGRTR_EL2_Type
    (tmp &&& (Sail.BitVec.castWidth (m := 64) (Complement.complement
        (Sail.BitVec.zeroExtend 0x1FE04C000300100#60 64)))))


noncomputable def __get_ICV_NMIAR1_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : ICV_NMIAR1_EL1_Type := value_name
  (Mk_ICV_NMIAR1_EL1_Type (tmp &&& (Complement.complement 0xFFFFFFFFFF000000#64)))


noncomputable def __get_SPSR_abt (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : SPSR_abt_Type := value_name
  (Mk_SPSR_abt_Type (tmp &&& (Complement.complement 0xFFFFFFFF00000000#64)))


noncomputable def __get_ICH_LR_EL2 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : ICH_LR_EL2_Type := value_name
  (Mk_ICH_LR_EL2_Type
    (tmp &&& (Sail.BitVec.castWidth (m := 64) (Complement.complement
        (Sail.BitVec.zeroExtend 0x700E00000000000#60 64)))))


noncomputable def __get_MDCCINT_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : MDCCINT_EL1_Type := value_name
  (Mk_MDCCINT_EL1_Type (tmp &&& (Complement.complement 0xFFFFFFFF9FFFFFFF#64)))


noncomputable def __get_ICC_HPPIR1_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : ICC_HPPIR1_EL1_Type := value_name
  (Mk_ICC_HPPIR1_EL1_Type (tmp &&& (Complement.complement 0xFFFFFFFFFF000000#64)))


noncomputable def __get_TCR2_EL2 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : TCR2_EL2_Type := value_name
  (Mk_TCR2_EL2_Type (tmp &&& (Complement.complement 0xFFFFFFFFFFFF0000#64)))


noncomputable def __get_ESR_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : ESR_EL1_Type := value_name
  (Mk_ESR_EL1_Type (tmp &&& (Complement.complement 0xFFFFF88000000000#64)))


noncomputable def __get_ICV_BPR1_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : ICV_BPR1_EL1_Type := value_name
  (Mk_ICV_BPR1_EL1_Type (tmp &&& (Complement.complement 0xFFFFFFFFFFFFFFF8#64)))


noncomputable def __get_TCR_EL3 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : TCR_EL3_Type := value_name
  (Mk_TCR_EL3_Type
    ((tmp &&& (Complement.complement 0xFFFFF180000800C0#64)) ||| (Sail.BitVec.castWidth (m := 64) (Sail.BitVec.zeroExtend
        0x80800000#32 64))))


noncomputable def __get_PMECR_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : PMECR_EL1_Type := value_name
  (Mk_PMECR_EL1_Type (tmp &&& (Complement.complement 0xFFFFFFFFFFFFFFE0#64)))


noncomputable def __get_ICC_PMR_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : ICC_PMR_EL1_Type := value_name
  (Mk_ICC_PMR_EL1_Type (tmp &&& (Complement.complement 0xFFFFFFFFFFFFFF00#64)))


noncomputable def __get_RMR_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : RMR_EL1_Type := value_name
  (Mk_RMR_EL1_Type (tmp &&& (Complement.complement 0xFFFFFFFFFFFFFFFC#64)))


noncomputable def __get_PMICFILTR_EL0 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : PMICFILTR_EL0_Type := value_name
  (Mk_PMICFILTR_EL0_Type (tmp &&& (Complement.complement 0xFBFFFFFF020F0000#64)))


noncomputable def __get_ICC_HPPIR0_EL1 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : ICC_HPPIR0_EL1_Type := value_name
  (Mk_ICC_HPPIR0_EL1_Type (tmp &&& (Complement.complement 0xFFFFFFFFFF000000#64)))


noncomputable def __get_CNTHPS_CTL_EL2 (value_name : (BitVec 64)) : (BitVec 64) :=
  let tmp : CNTHPS_CTL_EL2_Type := value_name
  (Mk_CNTHPS_CTL_EL2_Type (tmp &&& (Complement.complement 0xFFFFFFFFFFFFFFF8#64)))


end ArmFull.Functions
