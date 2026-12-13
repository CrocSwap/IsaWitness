module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03

/-! SummaryAuto summaries: 19 functions at call-depth level 6, about 3 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-6 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_S1TxSZFaults,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_017c244c296ed80f,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_c43b886db277fa04,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_e549f9ca48c70852,
  ArmFull.Functions.CreateFaultyAddressDescriptor,
  ArmFull.Functions.DBGDTR_EL0_write,
  ArmFull.Functions.ICInstNeedsTranslation,
  ArmFull.Functions.SETGOptionA,
  ArmFull.Functions.SPESetDataPhysicalAddress,
  ArmFull.Functions.SecureOnlyImplementation,
  ArmFull.Functions.__UNKNOWN_AddressDescriptor,
  ArmFull.Functions.__get_HSCTLR,
  ArmFull.Functions.__get_PMCR_EL0,
  ArmFull.Functions.__get_PMSEVFR_EL1,
  ArmFull.Functions.__set_HSCTLR,
  ArmFull.Functions.__set_PMSSCR_EL1,
  ArmFull.Functions.__set_SCTLR_S,
  ArmFull.Functions.decode_aarch32_instrs_CSDB_T1enc_A_txt,
  ArmFull.Functions.decode_aarch32_instrs_SETPAN_T1enc_A_txt
]
