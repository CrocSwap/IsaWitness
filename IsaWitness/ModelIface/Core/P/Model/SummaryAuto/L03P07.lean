module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18

/-! SummaryAuto summaries: 14 functions at call-depth level 3, about 8 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-3 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.A32ExpandImm_C,
  ArmFull.Functions.AArch32_GetVARange,
  ArmFull.Functions.AArch32_ITLBI_ASID,
  ArmFull.Functions.AArch32_TLBI_ALL,
  ArmFull.Functions.AArch64_ResetSpecialRegisters,
  ArmFull.Functions.AArch64_S2HasAlignmentFault,
  ArmFull.Functions.AArch64_TLBI_VAA,
  ArmFull.Functions.GPTLevel0Index,
  ArmFull.Functions.IFAR_S_write,
  ArmFull.Functions.RMR_write,
  ArmFull.Functions.S1ConstrainUnpredictableRESMAIR,
  ArmFull.Functions.decode_aarch32_instrs_SETPAN_A1enc_A_txt,
  ArmFull.Functions.decode_aarch32_instrs_SEVL_T1enc_A_txt,
  ArmFull.Functions.decode_aarch32_instrs_SEV_T2enc_A_txt
]
