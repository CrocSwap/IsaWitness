module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L07P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L09P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L11P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L11P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L11P05
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L07P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L09P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L11P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L11P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L11P05

/-! SummaryAuto summaries: 24 functions at call-depth level 12, about 8 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-12 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_GenerateDebugExceptions,
  ArmFull.Functions.AArch64_FaultSyndrome,
  ArmFull.Functions.AArch64_PhysicalSErrorSyndrome,
  ArmFull.Functions.AIFSR_write,
  ArmFull.Functions.AltPARTIDspace,
  ArmFull.Functions.CPSRWriteByInstr,
  ArmFull.Functions.DFSR_read,
  ArmFull.Functions.GCSPCREnabled,
  ArmFull.Functions.ICC_AP1R_EL1_set,
  ArmFull.Functions.ICC_BPR1_EL1_read,
  ArmFull.Functions.ICC_CTLR_EL1_read,
  ArmFull.Functions.ICC_IGRPEN1_EL1_write,
  ArmFull.Functions.IsFullA64Enabled,
  ArmFull.Functions.IsSMEEnabled,
  ArmFull.Functions.NMRR_write,
  ArmFull.Functions.PAR_write,
  ArmFull.Functions.PRRR_write,
  ArmFull.Functions.TPIDRPRW_read,
  ArmFull.Functions.TPIDRURO_read,
  ArmFull.Functions.TTBR1_write,
  ArmFull.Functions.VBAR_write,
  ArmFull.Functions.__set_CNTP_CTL,
  ArmFull.Functions.execute_aarch32_instrs_CPS_OpT_AS_txt,
  ArmFull.Functions.genMPAM
]
