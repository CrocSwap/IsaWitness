/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Shim
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Choice.Internal.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
@[expose] public section

/-! Arch private (D617, D818): the v10 names Arch cites for ModelFacts fields. The aliases
themselves live in `IsaWitness.Shim` (their one owner); here each v10 name is an `export`
alias of `IsaWitness.Shim.<v10 name>`, so no constant is declared and nothing can clash
with Core.P or Step. The simp attributes the v10 shims carried are set here, for Arch. -/

namespace IsaWitness.Std
export IsaWitness.Shim.IsaWitness.Std (ae_take agree_PC agree_b32 agree_b64 bind_ok feature_run
  halted_run occLabel_run pstate_get sail_ite_apply skipState_regs thisInstrAddr_run undef_pure
  usingAArch32_run)
end IsaWitness.Std
namespace IsaWitness.Std.BtiStep
export IsaWitness.Shim.IsaWitness.Std.BtiStep (bumpsState_regs bumps_calls bumps_choices
  bumps_writes calls_mono see_in writes_mono)
end IsaWitness.Std.BtiStep
namespace IsaWitness.Std.EodCases
export IsaWitness.Shim.IsaWitness.Std.EodCases (eodW_reads eod_bind)
end IsaWitness.Std.EodCases
namespace IsaWitness.Std.Forms.AddSubShift
export IsaWitness.Shim.IsaWitness.Std.Forms.AddSubShift (rd64_agree)
end IsaWitness.Std.Forms.AddSubShift
namespace IsaWitness.Std.Forms.Branch
export IsaWitness.Shim.IsaWitness.Std.Forms.Branch (hcrxPlan)
end IsaWitness.Std.Forms.Branch
namespace IsaWitness.Std.Forms.ScalarFP.ProgramEffects
export IsaWitness.Shim.IsaWitness.Std.Forms.ScalarFP.ProgramEffects (bump call choose done peek
  raise setRegs test)
end IsaWitness.Std.Forms.ScalarFP.ProgramEffects
namespace IsaWitness.Std.GprResult
export IsaWitness.Shim.IsaWitness.Std.GprResult (frames run)
end IsaWitness.Std.GprResult
namespace IsaWitness.Std.Kit.Closure.CS
export IsaWitness.Shim.IsaWitness.Std.Kit.Closure.CS (armTryCatchG assertG bindE csClosed
  csKeep_iff diteE diteG forInIntE forInIntG forInListE forInListG iteE iteG liftE mapE mapG
  memWriteG monadLiftE natFixG ndrecG pickG pureE rangeG realG runME runSME sailTryCatchG sqrtG
  throwE throwSME untilE untilG whileE whileG writeBytesG writeRegK)
end IsaWitness.Std.Kit.Closure.CS
namespace IsaWitness.Std.Kit.Closure.RL
export IsaWitness.Shim.IsaWitness.Std.Kit.Closure.RL (armTryCatchG assertG bindE diteE diteG
  forInIntE forInIntG forInListE forInListG iteE iteG liftE mapE mapG memWriteG monadLiftE
  natFixG ndrecG pickG pureE rangeG realG runME runSME sailTryCatchG sqrtG throwE throwSME untilE
  untilG whileE whileG writeBytesG)
end IsaWitness.Std.Kit.Closure.RL
namespace IsaWitness.Std.Kit.Closure.UserOnly
export IsaWitness.Shim.IsaWitness.Std.Kit.Closure.UserOnly (bindEarly liftEarly ofAlwaysOk
  ok_of_userOnly_of_noUser pureEarly readBytesBacked runUserSME throwEarly)
end IsaWitness.Std.Kit.Closure.UserOnly
namespace IsaWitness.Std.Kit.Closure.WKeep
export IsaWitness.Shim.IsaWitness.Std.Kit.Closure.WKeep (run_eq wClosed wKeep_iff writeRegW)
end IsaWitness.Std.Kit.Closure.WKeep
namespace IsaWitness.Std.Kit.Core.FuelLoops
export IsaWitness.Shim.IsaWitness.Std.Kit.Core.FuelLoops (until_eq)
end IsaWitness.Std.Kit.Core.FuelLoops
namespace IsaWitness.Std.Kit.Core.ObservationFrame
export IsaWitness.Shim.IsaWitness.Std.Kit.Core.ObservationFrame (preserves_of_eq)
end IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.LdstKit
export IsaWitness.Shim.IsaWitness.Std.LdstKit (accGPR0_agree accGPRProg_reads accSites_agree
  baseProg_run bind_dead bump_fx gpr_mem ldstReads_bti loadProg_fx loadProg_reads memReady_regs
  memSet1_ok_el0 memSet_ok_el0 nop_run rank_cases read_ok_el0 regime0Sites_agree sctlr0_agree
  sctlr1_run sctlrRead_run setX_fx skipState_append spCheckProg_run speTail_fx speTail_reads
  speTail_run storeDataProg_reads storeProg_fx storeProg_reads store_ok_el0 sysEq_of_agree
  toReadsList unknown_run wbTailSP_run wbTailX_run wbTail_fx wbTail_reads wbld_pair x_frames)
end IsaWitness.Std.LdstKit
namespace IsaWitness.Std.LdstKit.BigEnd
export IsaWitness.Shim.IsaWitness.Std.LdstKit.BigEnd (bigEndProg_reads bigEndProg_run
  bigEndState_regs bigEndian_run bigEndian_run')
end IsaWitness.Std.LdstKit.BigEnd
namespace IsaWitness.Std.LdstKit.StructureSize
export IsaWitness.Shim.IsaWitness.Std.LdstKit.StructureSize (valid)
end IsaWitness.Std.LdstKit.StructureSize
namespace IsaWitness.Std.LdstKit.VectorTransferSize
export IsaWitness.Shim.IsaWitness.Std.LdstKit.VectorTransferSize (width)
end IsaWitness.Std.LdstKit.VectorTransferSize
namespace IsaWitness.Std.Mem
export IsaWitness.Shim.IsaWitness.Std.Mem (accGPRProg_run adDraw_eq altSpace0_run bindME_ok
  createAccDescGPR_run default_run effEL_cases el2_run elUsing3_false genMpamCur_run
  isVirtual_run ite_apply_neg ite_apply_pos mapV_run mpam1_run mpam3_run mpamEnabled_run
  runME_bind_inr runME_bind_ok runME_lift_ok security0State_eq security0_ne_root
  securityStateAtEL0_run securityStateAtEL_run' skipState_append skipState_cons skipState_nil')
end IsaWitness.Std.Mem
namespace IsaWitness.Std.Memory
export IsaWitness.Shim.IsaWitness.Std.Memory (config_occ)
end IsaWitness.Std.Memory
namespace IsaWitness.Std.ModelGen
export IsaWitness.Shim.IsaWitness.Std.ModelGen (run_AccessDescriptor run_ExceptionRecord
  run_PASpace)
end IsaWitness.Std.ModelGen
namespace IsaWitness.Std.ProfOp
export IsaWitness.Shim.IsaWitness.Std.ProfOp (run_speOnIsb)
end IsaWitness.Std.ProfOp
namespace IsaWitness.Std.Prog
export IsaWitness.Shim.IsaWitness.Std.Prog (run_bump run_call run_choose run_done run_peek
  run_raise run_setRegs run_skip run_test)
end IsaWitness.Std.Prog
namespace IsaWitness.Std.RangeFold
export IsaWitness.Shim.IsaWitness.Std.RangeFold (mem_bounds mem_boundsFrom runIndexed)
end IsaWitness.Std.RangeFold
namespace IsaWitness.Std.RangeTransfer
export IsaWitness.Shim.IsaWitness.Std.RangeTransfer (model_run program_property)
end IsaWitness.Std.RangeTransfer
namespace IsaWitness.Std.Regime
export IsaWitness.Shim.IsaWitness.Std.Regime (bind_okS bit1_cases bit2_cases bump_regs
  el2Enabled_regs el2Enabled_run el2_ne el3_ne elIsInHost0_regs elIsInHost0_run elK_run
  elUsing_false elUsing_regs elUsing_run haveAArch32EL_false haveAArch32EL_run haveAArch64_run
  haveEL_run isSecureBelowEL3_regs isSecureBelowEL3_run isSecureEL2Enabled_regs
  isSecureEL2Enabled_run pure_apply s1Regime0_cases s1Regime0_regs s1Regime0_run secureOnly_run)
end IsaWitness.Std.Regime
namespace IsaWitness.Std.Regs
export IsaWitness.Shim.IsaWitness.Std.Regs (sp_read_el0 x_read16_total_spec x_read32_total_spec
  x_read64_total_spec x_read8_total_spec x_write32_total_spec x_write64_total_spec)
end IsaWitness.Std.Regs
namespace IsaWitness.Std.SimdAccess
export IsaWitness.Shim.IsaWitness.Std.SimdAccess (el2EnabledSites el2Query_run el3Priority_run
  el3TrapUndefined_run elUsingSites exceptionSyndrome_run haveEL2_eq haveEL3_eq isInHost_run
  lift_ok lift_read syndrome_regs)
end IsaWitness.Std.SimdAccess
namespace IsaWitness.Std.SimdLength
export IsaWitness.Shim.IsaWitness.Std.SimdLength (currentLength_run currentNSVL_run
  currentSVL_run implementedNonStreaming_run implementedStreaming_run intCastMin require_run
  roundedLength_valid)
end IsaWitness.Std.SimdLength
namespace IsaWitness.Std.SimdReg
export IsaWitness.Shim.IsaWitness.Std.SimdReg (vectorUpdate_eq)
end IsaWitness.Std.SimdReg
namespace IsaWitness.Std.SummaryPhase0.Gen
export IsaWitness.Shim.IsaWitness.Std.SummaryPhase0.Gen (armTryCatchG forInListE forInListG liftE
  natFixG runME sailTryCatchG sqrtG throwE untilG writeBytesG)
end IsaWitness.Std.SummaryPhase0.Gen
namespace IsaWitness.Std.SveAccess
export IsaWitness.Shim.IsaWitness.Std.SveAccess (enterTrap_run)
end IsaWitness.Std.SveAccess
namespace IsaWitness.Std.SysTable
export IsaWitness.Shim.IsaWitness.Std.SysTable (checkSystemAccess_off currentELTail_el0
  fpcrRead_gate fpcrWrite_gate fpsrRead_gate fpsrWrite_gate pmuMask_run rawRead_run rawWrite_run
  runLift)
end IsaWitness.Std.SysTable
namespace IsaWitness.Std.SysTable.Wrappers
export IsaWitness.Shim.IsaWitness.Std.SysTable.Wrappers (dczid_el0_read fpcr_read fpcr_write
  fpsr_read fpsr_write nzcv_read nzcv_write tpidr_el0_read tpidr_el0_write tpidrro_el0_read)
end IsaWitness.Std.SysTable.Wrappers
namespace IsaWitness.Std.UserView
export IsaWitness.Shim.IsaWitness.Std.UserView (execConfig_of_readCfg memReadP_readCfg
  readCfg_occ)
end IsaWitness.Std.UserView
namespace IsaWitness.Std.VectorEnable
export IsaWitness.Shim.IsaWitness.Std.VectorEnable (el0Mode_run isOriginalSVEEnabled_run)
end IsaWitness.Std.VectorEnable
namespace IsaWitness.Std.VectorHalves
export IsaWitness.Shim.IsaWitness.Std.VectorHalves (getWrite)
end IsaWitness.Std.VectorHalves
attribute [simp] IsaWitness.Shim.IsaWitness.Std.Mem.skipState_cons
attribute [simp] IsaWitness.Shim.IsaWitness.Std.Mem.skipState_nil'
attribute [simp] IsaWitness.Shim.IsaWitness.Std.Prog.run_bump
attribute [simp] IsaWitness.Shim.IsaWitness.Std.Prog.run_call
attribute [simp] IsaWitness.Shim.IsaWitness.Std.Prog.run_choose
attribute [simp] IsaWitness.Shim.IsaWitness.Std.Prog.run_done
attribute [simp] IsaWitness.Shim.IsaWitness.Std.Prog.run_peek
attribute [simp] IsaWitness.Shim.IsaWitness.Std.Prog.run_raise
attribute [simp] IsaWitness.Shim.IsaWitness.Std.Prog.run_setRegs
attribute [simp] IsaWitness.Shim.IsaWitness.Std.Prog.run_skip
attribute [simp] IsaWitness.Shim.IsaWitness.Std.Prog.run_test
