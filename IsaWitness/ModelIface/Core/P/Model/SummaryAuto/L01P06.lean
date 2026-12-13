module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

/-! SummaryAuto summaries: 46 functions at call-depth level 1, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-1 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.ACTLR2_NS_write,
  ArmFull.Functions.C47PickNVNV1,
  ArmFull.Functions.DBGBXVR_set,
  ArmFull.Functions.ERRIDR_write,
  ArmFull.Functions.FPEXC_write,
  ArmFull.Functions.ICC_AP0R_set,
  ArmFull.Functions.ICH_EISR_write,
  ArmFull.Functions.ICV_IGRPEN0_write,
  ArmFull.Functions.IsEventRegisterSet,
  ArmFull.Functions.PMOVSSET_read,
  ArmFull.Functions.SP_read,
  ArmFull.Functions.VBAR_NS_read,
  ArmFull.Functions.undefined_CONTEXTIDR_Type,
  ArmFull.Functions.undefined_S2PIRType,
  ArmFull.Functions.BitExtract,
  ArmFull.Functions.CTR_write,
  ArmFull.Functions.ERXCTLR_read,
  ArmFull.Functions.HDCR_read,
  ArmFull.Functions.ICC_IGRPEN1_S_read,
  ArmFull.Functions.ICV_IGRPEN1_read,
  ArmFull.Functions.MAIR1_S_read,
  ArmFull.Functions.Poly32Mod2,
  ArmFull.Functions.ThisInstr,
  ArmFull.Functions.return_exception,
  ArmFull.Functions.undefined_PrivilegeLevel,
  ArmFull.Functions.AMUSERENR_write,
  ArmFull.Functions.CPACR_write,
  ArmFull.Functions.ERRSELR_write,
  ArmFull.Functions.HAMAIR1_write,
  ArmFull.Functions.ICC_IAR0_write,
  ArmFull.Functions.ICV_RPR_write,
  ArmFull.Functions.MPAM3_EL3_write,
  ArmFull.Functions.ROL,
  ArmFull.Functions.__set_BRBSRCINJ_EL1,
  ArmFull.Functions.undefined_InterruptReq,
  ArmFull.Functions.ACTLR2_NS_read,
  ArmFull.Functions.C47PickVMSR,
  ArmFull.Functions.DBGDRAR_read,
  ArmFull.Functions.ERXFR2_read,
  ArmFull.Functions.HDFAR_read,
  ArmFull.Functions.ICC_PMR_read,
  ArmFull.Functions.IsExternalAbort,
  ArmFull.Functions.PMOVS_write,
  ArmFull.Functions.UnsignedSatQ,
  ArmFull.Functions.undefined_CNTP_CVAL_Type,
  ArmFull.Functions.undefined_S2AccessControls
]
