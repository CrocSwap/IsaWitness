module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P02
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P02
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10

/-! SummaryAuto summaries: 23 functions at call-depth level 3, about 9 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-3 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_DTLBI_VA,
  ArmFull.Functions.AArch32_ITLBI_ASID,
  ArmFull.Functions.AArch32_ResetSpecialRegisters,
  ArmFull.Functions.AArch32_TLBI_IPAS2,
  ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg0,
  ArmFull.Functions.AArch64_S1IndirectBasePermissions,
  ArmFull.Functions.AArch64_S2SLTTEntryAddress,
  ArmFull.Functions.AArch64_TLBIP_VAA,
  ArmFull.Functions.AArch64_TLBI_VMALL,
  ArmFull.Functions.C27bReservedBP64,
  ArmFull.Functions.DefaultMPAMinfo,
  ArmFull.Functions.EncodePARAttrs,
  ArmFull.Functions.GPIIndex,
  ArmFull.Functions.IFAR_S_write,
  ArmFull.Functions.PhysMemTagRead,
  ArmFull.Functions.S2DecodeCacheability,
  ArmFull.Functions.Shift,
  ArmFull.Functions.WaitForInterrupt,
  ArmFull.Functions.__set_DBGDSCRext,
  ArmFull.Functions.decode_aarch32_instrs_DBG_T1enc_A_txt,
  ArmFull.Functions.decode_aarch32_instrs_SETPAN_A1enc_A_txt,
  ArmFull.Functions.decode_aarch32_instrs_TSB_A1enc_A_txt,
  ArmFull.Functions.undefined_AccessDescriptor
]
