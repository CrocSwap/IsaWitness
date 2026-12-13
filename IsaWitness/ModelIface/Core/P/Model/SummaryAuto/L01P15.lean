module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

/-! SummaryAuto summaries: 58 functions at call-depth level 1, about 6 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-1 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.CNTP_CVAL_NS_write,
  ArmFull.Functions.DBGCLAIMSET_write,
  ArmFull.Functions.EDECCR_write,
  ArmFull.Functions.Elem_set,
  ArmFull.Functions.ICC_AP1R_S_set,
  ArmFull.Functions.ICC_BPR1_S_write,
  ArmFull.Functions.ICV_EOIR0_write,
  ArmFull.Functions.ID_DFR1_write,
  ArmFull.Functions.ID_ISAR3_write,
  ArmFull.Functions.SPESampleMemSet,
  ArmFull.Functions.VDISR_read,
  ArmFull.Functions.VTCR_write,
  ArmFull.Functions.undefined_FPConvOp,
  ArmFull.Functions.undefined_PGSe,
  ArmFull.Functions.AArch64_NextRandomTagBit,
  ArmFull.Functions.BFInfinity,
  ArmFull.Functions.ConsumptionOfSpeculativeDataBarrier,
  ArmFull.Functions.DBGOSDLR_read,
  ArmFull.Functions.EDSCR2_read,
  ArmFull.Functions.EncodeGPCSC,
  ArmFull.Functions.HDCR_read,
  ArmFull.Functions.ICC_IGRPEN0_read,
  ArmFull.Functions.ICH_LRC_read,
  ArmFull.Functions.ID_ISAR6_read,
  ArmFull.Functions.NMRR_NS_write,
  ArmFull.Functions.VBAR_NS_write,
  ArmFull.Functions.VTTBR_EL2_read,
  ArmFull.Functions.undefined_ICC_CTLR_EL1_Type,
  ArmFull.Functions.undefined_SecurityState,
  ArmFull.Functions.AMCGCR_read,
  ArmFull.Functions.DBGAUTHSTATUS_write,
  ArmFull.Functions.DSPSR_write,
  ArmFull.Functions.HAIFSR_write,
  ArmFull.Functions.HMAIR1_write,
  ArmFull.Functions.ICC_IGRPEN0_write,
  ArmFull.Functions.ICV_HPPIR1_write,
  ArmFull.Functions.ID_MMFR1_write,
  ArmFull.Functions.PMINTENSET_read,
  ArmFull.Functions.SPEStartCounter,
  ArmFull.Functions.__GIC_AcknowledgeInterrupt,
  ArmFull.Functions.__set_CNTP_CTL_S,
  ArmFull.Functions.C47PickBPNOTCTXCMP,
  ArmFull.Functions.CPYPostSizeChoice,
  ArmFull.Functions.DBGOSECCR_read,
  ArmFull.Functions.DataMemoryBarrier,
  ArmFull.Functions.HACTLR2_read,
  ArmFull.Functions.HCR_read,
  ArmFull.Functions.ICH_AP1R_EL2_SysRegRead_30ea39c810423a08,
  ArmFull.Functions.ICV_PMR_read,
  ArmFull.Functions.ID_MMFR2_read,
  ArmFull.Functions.MaxImplementedSVL,
  ArmFull.Functions.PMSWINC_write,
  ArmFull.Functions.TTBR0_EL2_read,
  ArmFull.Functions.asl_Int,
  ArmFull.Functions.undefined_CNTP_CVAL_Type,
  ArmFull.Functions.undefined_GPCF,
  ArmFull.Functions.undefined_IFSR_Type,
  ArmFull.Functions.undefined_SDFType
]
