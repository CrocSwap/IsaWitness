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
  ArmFull.Functions.AArch64_S1OutputMECID,
  ArmFull.Functions.C47PickS2RESMEMATTR,
  ArmFull.Functions.CLIDR_write,
  ArmFull.Functions.ConstrainUnpredictableBool,
  ArmFull.Functions.Extend,
  ArmFull.Functions.HMAIR0_write,
  ArmFull.Functions.ICC_CTLR_S_write,
  ArmFull.Functions.ICC_SGI0R_write,
  ArmFull.Functions.ICH_AP1R_EL2_SysRegRead_6e9c00e7ee655a1c,
  ArmFull.Functions.ID_MMFR0_write,
  ArmFull.Functions.IsEventRegisterSet,
  ArmFull.Functions.MIDR_write,
  ArmFull.Functions.SpeculationBarrier,
  ArmFull.Functions.TweakCellInvRot,
  ArmFull.Functions.report_tlbi,
  ArmFull.Functions.undefined_SRType,
  ArmFull.Functions.undefined_VBitOp,
  ArmFull.Functions.ACTLR_NS_read,
  ArmFull.Functions.AESInvMixColumns,
  ArmFull.Functions.CNTHP_CVAL_read,
  ArmFull.Functions.CTR_write,
  ArmFull.Functions.DBGBVR_read,
  ArmFull.Functions.DBGDSCRint_read,
  ArmFull.Functions.HAMAIR1_read,
  ArmFull.Functions.HMAIR1_read,
  ArmFull.Functions.ID_MMFR5_read,
  ArmFull.Functions.IFAR_NS_read,
  ArmFull.Functions.PMCEID0_write,
  ArmFull.Functions.execute_aarch64_instrs_integer_flags_xaflag,
  ArmFull.Functions.undefined_PRRR_Type,
  ArmFull.Functions.ACTLR_NS_write,
  ArmFull.Functions.AMCNTENCLR1_read,
  ArmFull.Functions.C47PickDEVICETAGSTORE,
  ArmFull.Functions.CCSIDR_write,
  ArmFull.Functions.Din_read,
  ArmFull.Functions.ERXSTATUS_write,
  ArmFull.Functions.FPInfinity,
  ArmFull.Functions.HAMAIR1_write,
  ArmFull.Functions.ICV_AP1R_set,
  ArmFull.Functions.ID_ISAR6_write,
  ArmFull.Functions.MVFR0_write,
  ArmFull.Functions.SPESampleExtendedLoadStore,
  ArmFull.Functions.SendEventLocal,
  ArmFull.Functions.TRFCR_write,
  ArmFull.Functions.ThisInstrLength,
  ArmFull.Functions.undefined_ICC_CTLR_Type,
  ArmFull.Functions.undefined_PSTATEField,
  ArmFull.Functions.AArch32_MAIRAttr,
  ArmFull.Functions.AMEVCNTR0_EL0_set,
  ArmFull.Functions.CLIDR_read,
  ArmFull.Functions.DBGDRAR_read,
  ArmFull.Functions.FPTwo,
  ArmFull.Functions.HMAIR0_read,
  ArmFull.Functions.ICH_VMCR_read,
  ArmFull.Functions.ICV_IGRPEN0_read,
  ArmFull.Functions.PMCEID3_write,
  ArmFull.Functions.SignedSatQ,
  ArmFull.Functions.__get_selected_SPMACCESSR_EL2_field
]
