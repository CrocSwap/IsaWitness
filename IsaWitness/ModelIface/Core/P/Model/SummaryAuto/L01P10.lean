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
  ArmFull.Functions.AMCNTENCLR0_read,
  ArmFull.Functions.CNTHCTL_write,
  ArmFull.Functions.DBGOSECCR_write,
  ArmFull.Functions.ERXMISC1_write,
  ArmFull.Functions.GetCurrentGCSPointer,
  ArmFull.Functions.ICC_CTLR_S_write,
  ArmFull.Functions.MPIDR_write,
  ArmFull.Functions.RShr,
  ArmFull.Functions.TPIDRURW_NS_write,
  ArmFull.Functions.ZT0_read,
  ArmFull.Functions.undefined_FPConvOp,
  ArmFull.Functions.undefined_TTBR0_Type,
  ArmFull.Functions.C47PickRESBPMASK,
  ArmFull.Functions.DBGCLAIMCLR_read,
  ArmFull.Functions.ERXMISC6_read,
  ArmFull.Functions.HSR_read,
  ArmFull.Functions.ICH_AP0R_EL2_SysRegRead_e9c19cba17805bc5,
  ArmFull.Functions.ID_ISAR6_read,
  ArmFull.Functions.PMCCFILTR_write,
  ArmFull.Functions.SPESampleAddOpOther__1,
  ArmFull.Functions.VPIDR_read,
  ArmFull.Functions.undefined_DFSR_Type,
  ArmFull.Functions.undefined_TGx,
  ArmFull.Functions.C47PickDEVICETAGSTORE,
  ArmFull.Functions.DBGAUTHSTATUS_write,
  ArmFull.Functions.ERXMISC2_write,
  ArmFull.Functions.HMAIR1_write,
  ArmFull.Functions.ICC_SGI1R_write,
  ArmFull.Functions.ID_ISAR4_write,
  ArmFull.Functions.PACSub1,
  ArmFull.Functions.SPEAddByteToRecord,
  ArmFull.Functions.execute_aarch32_instrs_UDF_Op_A_txt,
  ArmFull.Functions.undefined_PAR_Type,
  ArmFull.Functions.AMAIR1_NS_write,
  ArmFull.Functions.CNTHP_CTL_read,
  ArmFull.Functions.DBGPRCR_read,
  ArmFull.Functions.Elem_read,
  ArmFull.Functions.HTPIDR_read,
  ArmFull.Functions.ICH_AP1R_EL2_SysRegRead_30ea39c810423a08,
  ArmFull.Functions.ICV_AP0R_read,
  ArmFull.Functions.ID_ISAR5_read,
  ArmFull.Functions.PC_read,
  ArmFull.Functions.SPEBufferIsFull,
  ArmFull.Functions.V_read,
  ArmFull.Functions.undefined_ExtendType,
  ArmFull.Functions.undefined_TTBCR_Type
]
