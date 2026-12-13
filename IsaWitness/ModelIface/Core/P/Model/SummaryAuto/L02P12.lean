module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P02
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P02
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21

/-! SummaryAuto summaries: 34 functions at call-depth level 2, about 8 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-2 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_ExecutingERETInstr,
  ArmFull.Functions.GPTL0Size,
  ArmFull.Functions.HaveAESExt,
  ArmFull.Functions.HaveBF16Ext,
  ArmFull.Functions.HaveFeatLS64_V,
  ArmFull.Functions.HaveFeatRPRES,
  ArmFull.Functions.HavePACQARMA3Auth,
  ArmFull.Functions.HavePACQARMA5Auth,
  ArmFull.Functions.HaveSHA3Ext,
  ArmFull.Functions.HaveSVE2SHA3,
  ArmFull.Functions.Havev8p9Debug,
  ArmFull.Functions.ICH_AP0R_SysRegWrite32_0687237dd975d38e,
  ArmFull.Functions.S2CombineS1AttrHints,
  ArmFull.Functions.TweakShuffle,
  ArmFull.Functions.VBAR_read,
  ArmFull.Functions.__get_selected_PMEVCNTR,
  ArmFull.Functions.set_R,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_31c0cdbd9c1a5aa3,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_ad5b87d3125380af,
  ArmFull.Functions.ActionRequired,
  ArmFull.Functions.DBGDSCRext_write,
  ArmFull.Functions.FPExpA,
  ArmFull.Functions.Have16bitVMID,
  ArmFull.Functions.HaveAArch32,
  ArmFull.Functions.HaveAArch64,
  ArmFull.Functions.HaveFeatMEC,
  ArmFull.Functions.HaveFeatSCTLR2,
  ArmFull.Functions.HaveS2PIExt,
  ArmFull.Functions.HaveSME2,
  ArmFull.Functions.HaveSMEF64F64,
  ArmFull.Functions.ICH_AP1R_SysRegWrite32_4eff4ec729dbfa39,
  ArmFull.Functions.MaxImplementedVL,
  ArmFull.Functions.RemapRegsHaveResetValues,
  ArmFull.Functions.undefined_TLBContext
]
