module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19

/-! SummaryAuto summaries: 33 functions at call-depth level 2, about 8 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-2 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.CeilPow2,
  ArmFull.Functions.DecodeLDFAttr,
  ArmFull.Functions.DecodeSDFAttr,
  ArmFull.Functions.ELR_set,
  ArmFull.Functions.GetCurrentEXLOCKEN,
  ArmFull.Functions.Have56BitVAExt,
  ArmFull.Functions.HaveAArch32Int8MatMulExt,
  ArmFull.Functions.HaveFCADDExt,
  ArmFull.Functions.HaveFeatLS64,
  ArmFull.Functions.HaveFeatWFxT,
  ArmFull.Functions.HaveNVExt,
  ArmFull.Functions.HaveNoninvasiveDebugAuth,
  ArmFull.Functions.HavePAN3Ext,
  ArmFull.Functions.HaveSVE2BitPerm,
  ArmFull.Functions.HaveV82Debug,
  ArmFull.Functions.LookUpRIndex,
  ArmFull.Functions.VirtualIRQPending,
  ArmFull.Functions.undefined_GPCFRecord,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_48d575ae64c47181,
  ArmFull.Functions.C27bSelect,
  ArmFull.Functions.GetLoadStoreType,
  ArmFull.Functions.HaveEL,
  ArmFull.Functions.HaveFeatHBC,
  ArmFull.Functions.HaveFeatNMI,
  ArmFull.Functions.HavePMUv3p5,
  ArmFull.Functions.HaveSBExt,
  ArmFull.Functions.HaveSMEB16B16,
  ArmFull.Functions.ICH_AP0R_SysRegRead32_941887291ce9d9ce,
  ArmFull.Functions.MemCpyZeroSizeCheck,
  ArmFull.Functions.SHA256hash,
  ArmFull.Functions.UnsignedRSqrtEstimate,
  ArmFull.Functions.__UNKNOWN_VARange,
  ArmFull.Functions.execute_aarch32_instrs_CSDB_Op_A_txt
]
