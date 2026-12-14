module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Core.P.Kit.EodCases
import IsaWitness.ModelIface.Core.P.Kit.FeatureProgram
import IsaWitness.ModelIface.Core.P.Model.BtiStep
public import IsaWitness.ModelIface.Core.P.Base.Draw
public import IsaWitness.ModelIface.Core.P.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.P.Base.Regs.SP
public import IsaWitness.ModelIface.Core.P.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.P.Kit.Branch.GcsPlan.Hcrx
public import IsaWitness.ModelIface.Core.P.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.P.Kit.Core.FuelLoops
public import IsaWitness.ModelIface.Core.P.Kit.Core.PreservesOn
public import IsaWitness.ModelIface.Core.P.Kit.Debug.Internal.IsbProfileRun
public import IsaWitness.ModelIface.Core.P.Kit.Debug.Internal.SysTablePmu
public import IsaWitness.ModelIface.Core.P.Kit.EodCases
public import IsaWitness.ModelIface.Core.P.Kit.GprResult
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.RangeTransfer
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDStructure
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.MpamASIMD
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.P.Kit.RangeFold
public import IsaWitness.ModelIface.Core.P.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.P.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.P.Kit.SimdLength
public import IsaWitness.ModelIface.Core.P.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.P.Kit.SimdReg
public import IsaWitness.ModelIface.Core.P.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.P.Kit.SveAccess.Trap
public import IsaWitness.ModelIface.Core.P.Kit.SysTableCore
public import IsaWitness.ModelIface.Core.P.Kit.SysTableCore.Restoring
public import IsaWitness.ModelIface.Core.P.Kit.SysTableFpGate
public import IsaWitness.ModelIface.Core.P.Kit.SysTableWrappers
public import IsaWitness.ModelIface.Core.P.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.P.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.P.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.P.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.P.Kit.VectorResult
public import IsaWitness.ModelIface.Core.P.Model.Agree
public import IsaWitness.ModelIface.Core.P.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.P.Model.BtiStep
public import IsaWitness.ModelIface.Core.P.Model.Closure.CS
public import IsaWitness.ModelIface.Core.P.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.P.Model.Closure.RL
public import IsaWitness.ModelIface.Core.P.Model.Closure.UserOnly.Contracts
public import IsaWitness.ModelIface.Core.P.Model.Closure.UserOnly.Generator
public import IsaWitness.ModelIface.Core.P.Model.Closure.UserOnly.Primitives
public import IsaWitness.ModelIface.Core.P.Model.Closure.UserOnly.Success
public import IsaWitness.ModelIface.Core.P.Model.Closure.WKeep
public import IsaWitness.ModelIface.Core.P.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Copy
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.P.Model.ModelGenRun.Part0
public import IsaWitness.ModelIface.Core.P.Model.ModelGenRun.Part1
public import IsaWitness.ModelIface.Core.P.Model.Regime
public import IsaWitness.ModelIface.Core.P.Model.Run
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Branch.GcsPlan.Hcrx
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Core.FuelLoops
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Core.PreservesOn
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Debug.Internal.IsbProfileRun
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Debug.Internal.SysTablePmu
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDStructure
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SveAccess.Trap
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore.Restoring
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableFpGate
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableWrappers
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.RL
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Contracts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Generator
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Primitives
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Success
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Copy
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.ModelGenRun.Part0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.ModelGenRun.Part1
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Summary.Gen
public section
/-!
# IsaWitness.ModelIface.Core.Export.ModelFacts

[X], D617; GENERATED by `tools/modeliface_model/gen_modelfacts.py`. Release uses these instances to
discharge the `ModelFacts.*` hypotheses of Arch and Step.
-/

instance : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts where
  undef_pure := @IsaWitness.Std.undef_pure

instance : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts where
  x_read16_total_spec := @IsaWitness.Std.Regs.x_read16_total_spec
  x_read32_total_spec := @IsaWitness.Std.Regs.x_read32_total_spec
  x_read64_total_spec := @IsaWitness.Std.Regs.x_read64_total_spec
  x_read8_total_spec := @IsaWitness.Std.Regs.x_read8_total_spec
  x_write32_total_spec := @IsaWitness.Std.Regs.x_write32_total_spec
  x_write64_total_spec := @IsaWitness.Std.Regs.x_write64_total_spec

instance : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts where
  sp_read_el0 := @IsaWitness.Std.Regs.sp_read_el0

instance : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts where
  sp_set_el0 := @IsaWitness.Std.Regs.sp_set_el0

instance : IsaWitness.ModelIface.ModelFacts.Kit.AddSubShift.Core.Lemmas.Facts where
  rd64_agree := @IsaWitness.Std.Forms.AddSubShift.rd64_agree
  readsList_bti := @IsaWitness.Std.Forms.AddSubShift.readsList_bti

instance : IsaWitness.ModelIface.ModelFacts.Kit.Branch.GcsPlan.Hcrx.Facts where
  hcrxPlan := @IsaWitness.Std.Forms.Branch.hcrxPlan

instance : IsaWitness.ModelIface.ModelFacts.Kit.BtiEffects.Facts where
  bumps_calls := @IsaWitness.Std.BtiStep.bumps_calls
  bumps_choices := @IsaWitness.Std.BtiStep.bumps_choices
  bumps_writes := @IsaWitness.Std.BtiStep.bumps_writes
  calls_mono := @IsaWitness.Std.BtiStep.calls_mono
  see_in := @IsaWitness.Std.BtiStep.see_in
  writes_mono := @IsaWitness.Std.BtiStep.writes_mono

instance : IsaWitness.ModelIface.ModelFacts.Kit.Core.FuelLoops.Facts where
  until_eq := @IsaWitness.Std.Kit.Core.FuelLoops.until_eq

instance : IsaWitness.ModelIface.ModelFacts.Kit.Core.PreservesOn.Facts where
  preserves_of_eq := @IsaWitness.Std.Kit.Core.ObservationFrame.preserves_of_eq

instance : IsaWitness.ModelIface.ModelFacts.Kit.Debug.Internal.IsbProfileRun.Facts where
  ProfOp_run_speOnIsb := @IsaWitness.Std.ProfOp.run_speOnIsb

instance : IsaWitness.ModelIface.ModelFacts.Kit.Debug.Internal.SysTablePmu.Facts where
  pmuAccessible := @IsaWitness.Std.SysTable.pmuAccessible
  pmuMask_run := @IsaWitness.Std.SysTable.pmuMask_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts where
  eodW_reads := @IsaWitness.Std.EodCases.eodW_reads
  eod_bind := @IsaWitness.Std.EodCases.eod_bind

instance : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts where
  frames := @IsaWitness.Std.GprResult.frames
  run := @IsaWitness.Std.GprResult.run
  write_agree := @IsaWitness.Std.GprResult.write_agree

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts where
  ae_spAlign := @IsaWitness.Std.LdstKit.ae_spAlign
  s1Regime0_run' := @IsaWitness.Std.LdstKit.s1Regime0_run'
  sctlr1_run := @IsaWitness.Std.LdstKit.sctlr1_run
  sctlrRead_run := @IsaWitness.Std.LdstKit.sctlrRead_run
  skipState_append := @IsaWitness.Std.LdstKit.skipState_append
  spCheckProg_run := @IsaWitness.Std.LdstKit.spCheckProg_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts where
  bigEndProg_reads := @IsaWitness.Std.LdstKit.BigEnd.bigEndProg_reads
  bigEndProg_run := @IsaWitness.Std.LdstKit.BigEnd.bigEndProg_run
  bigEndState_regs := @IsaWitness.Std.LdstKit.BigEnd.bigEndState_regs
  bigEndian_run := @IsaWitness.Std.LdstKit.BigEnd.bigEndian_run
  bigEndian_run' := @IsaWitness.Std.LdstKit.BigEnd.bigEndian_run'

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Effects.Facts where
  bump_fx := @IsaWitness.Std.LdstKit.bump_fx
  loadProg_fx := @IsaWitness.Std.LdstKit.loadProg_fx
  setX_fx := @IsaWitness.Std.LdstKit.setX_fx
  speTail_fx := @IsaWitness.Std.LdstKit.speTail_fx
  storeProg_fx := @IsaWitness.Std.LdstKit.storeProg_fx
  wbTail_fx := @IsaWitness.Std.LdstKit.wbTail_fx

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts where
  baseProg_run := @IsaWitness.Std.LdstKit.baseProg_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.PairFrames.Facts where
  memSet1_ok_el0 := @IsaWitness.Std.LdstKit.memSet1_ok_el0
  memSet_ok_el0 := @IsaWitness.Std.LdstKit.memSet_ok_el0

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts where
  model_run := @IsaWitness.Std.RangeTransfer.model_run
  program_property := @IsaWitness.Std.RangeTransfer.program_property

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Reads.Facts where
  accGPR0_agree := @IsaWitness.Std.LdstKit.accGPR0_agree
  accGPRProg_reads := @IsaWitness.Std.LdstKit.accGPRProg_reads
  accSites_agree := @IsaWitness.Std.LdstKit.accSites_agree
  gpr_mem := @IsaWitness.Std.LdstKit.gpr_mem
  ldstReads_bti := @IsaWitness.Std.LdstKit.ldstReads_bti
  regime0Sites_agree := @IsaWitness.Std.LdstKit.regime0Sites_agree
  sctlr0_agree := @IsaWitness.Std.LdstKit.sctlr0_agree
  speTail_reads := @IsaWitness.Std.LdstKit.speTail_reads
  sysEq_of_agree := @IsaWitness.Std.LdstKit.sysEq_of_agree
  toReadsList := @IsaWitness.Std.LdstKit.toReadsList

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Facts.Part0 where
  speSIMDFP_frames := @IsaWitness.Std.LdstKit.speSIMDFP_frames

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Facts.Part1 where
  width := @IsaWitness.Std.LdstKit.VectorTransferSize.width

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Add1.Facts where
  speSIMDFPTail_run := @IsaWitness.Std.LdstKit.speSIMDFPTail_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts where
  store_ok_el0 := @IsaWitness.Std.LdstKit.store_ok_el0

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructure.Facts where
  frozenStructure_eq := @IsaWitness.Std.LdstKit.frozenStructure_eq

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Facts where
  StructureSize_valid := @IsaWitness.Std.LdstKit.StructureSize.valid

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Add1.Facts where
  StructureSize_inBounds := @IsaWitness.Std.LdstKit.StructureSize.inBounds
  loadStructureLane_run := @IsaWitness.Std.LdstKit.loadStructureLane_run
  structureElemPut_model := @IsaWitness.Std.LdstKit.structureElemPut_model
  structureElemRead_model := @IsaWitness.Std.LdstKit.structureElemRead_model

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts where
  thenProg_run := @IsaWitness.Std.Prog.thenProg_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts where
  bind_dead := @IsaWitness.Std.LdstKit.bind_dead
  speTail_run := @IsaWitness.Std.LdstKit.speTail_run
  spe_frames := @IsaWitness.Std.LdstKit.spe_frames
  x_frames := @IsaWitness.Std.LdstKit.x_frames

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts where
  memReady_regs := @IsaWitness.Std.LdstKit.memReady_regs
  nop_run := @IsaWitness.Std.LdstKit.nop_run
  rank_cases := @IsaWitness.Std.LdstKit.rank_cases
  wbld_pair := @IsaWitness.Std.LdstKit.wbld_pair

instance : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts where
  loadProg_reads := @IsaWitness.Std.LdstKit.loadProg_reads
  read_ok_el0 := @IsaWitness.Std.LdstKit.read_ok_el0
  storeDataProg_reads := @IsaWitness.Std.LdstKit.storeDataProg_reads
  storeProg_reads := @IsaWitness.Std.LdstKit.storeProg_reads
  unknown_run := @IsaWitness.Std.LdstKit.unknown_run
  wbTailSP_run := @IsaWitness.Std.LdstKit.wbTailSP_run
  wbTailX_run := @IsaWitness.Std.LdstKit.wbTailX_run
  wbTail_reads := @IsaWitness.Std.LdstKit.wbTail_reads

instance : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts where
  accASIMDProg_run := @IsaWitness.Std.Mem.accASIMDProg_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Add1.Facts where
  createAccDescASIMD_run := @IsaWitness.Std.Mem.createAccDescASIMD_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts where
  accDescProg_run := @IsaWitness.Std.Mem.accDescProg_run
  createAccDescExLDST_run := @IsaWitness.Std.Mem.createAccDescExLDST_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts where
  accGPRProg_run := @IsaWitness.Std.Mem.accGPRProg_run
  adDraw_eq := @IsaWitness.Std.Mem.adDraw_eq
  createAccDescGPR_run := @IsaWitness.Std.Mem.createAccDescGPR_run
  genMpamCur_run := @IsaWitness.Std.Mem.genMpamCur_run
  securityStateAtEL_run' := @IsaWitness.Std.Mem.securityStateAtEL_run'

instance : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Atomic.Facts where
  atomicLd_run := @IsaWitness.Std.LdstKit.atomicLd_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Exclusive.Facts where
  exclStoreSingle_run := @IsaWitness.Std.LdstKit.exclStoreSingle_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.GcsPush.Facts where
  config_occ := @IsaWitness.Std.Memory.config_occ

instance : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts where
  memReady_decode := @IsaWitness.Std.MemStep.memReady_decode
  memReady_of := @IsaWitness.Std.MemStep.memReady_of

instance : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamASIMD.Facts where
  genMpamASIMD_run := @IsaWitness.Std.Mem.genMpamASIMD_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts where
  altSpace0_run := @IsaWitness.Std.Mem.altSpace0_run
  bindME_ok := @IsaWitness.Std.Mem.bindME_ok
  default_run := @IsaWitness.Std.Mem.default_run
  effEL_cases := @IsaWitness.Std.Mem.effEL_cases
  el2_run := @IsaWitness.Std.Mem.el2_run
  isVirtual_run := @IsaWitness.Std.Mem.isVirtual_run
  ite_apply_neg := @IsaWitness.Std.Mem.ite_apply_neg
  ite_apply_pos := @IsaWitness.Std.Mem.ite_apply_pos
  mapV_run := @IsaWitness.Std.Mem.mapV_run
  mpam1_run := @IsaWitness.Std.Mem.mpam1_run
  mpam3_run := @IsaWitness.Std.Mem.mpam3_run
  mpamEnabled_run := @IsaWitness.Std.Mem.mpamEnabled_run
  runME_bind_inr := @IsaWitness.Std.Mem.runME_bind_inr
  runME_bind_ok := @IsaWitness.Std.Mem.runME_bind_ok
  runME_lift_ok := @IsaWitness.Std.Mem.runME_lift_ok
  security0State_eq := @IsaWitness.Std.Mem.security0State_eq
  security0_ne_root := @IsaWitness.Std.Mem.security0_ne_root
  skipState_append := @IsaWitness.Std.Mem.skipState_append
  skipState_cons := @IsaWitness.Std.Mem.skipState_cons
  skipState_nil' := @IsaWitness.Std.Mem.skipState_nil'

instance : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts where
  elUsing3_false := @IsaWitness.Std.Mem.elUsing3_false
  securityStateAtEL0_run := @IsaWitness.Std.Mem.securityStateAtEL0_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts where
  mem_bounds := @IsaWitness.Std.RangeFold.mem_bounds
  mem_boundsFrom := @IsaWitness.Std.RangeFold.mem_boundsFrom
  runIndexed := @IsaWitness.Std.RangeFold.runIndexed

instance : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts where
  preparedConfig := @IsaWitness.Std.ReadyBtiStep.preparedConfig

instance : IsaWitness.ModelIface.ModelFacts.Kit.ScalarFP.EffectBounds.Facts where
  bump := @IsaWitness.Std.Forms.ScalarFP.ProgramEffects.bump
  call := @IsaWitness.Std.Forms.ScalarFP.ProgramEffects.call
  choose := @IsaWitness.Std.Forms.ScalarFP.ProgramEffects.choose
  done := @IsaWitness.Std.Forms.ScalarFP.ProgramEffects.done
  peek := @IsaWitness.Std.Forms.ScalarFP.ProgramEffects.peek
  raise := @IsaWitness.Std.Forms.ScalarFP.ProgramEffects.raise
  setRegs := @IsaWitness.Std.Forms.ScalarFP.ProgramEffects.setRegs
  test := @IsaWitness.Std.Forms.ScalarFP.ProgramEffects.test

instance : IsaWitness.ModelIface.ModelFacts.Kit.SimdLength.Facts where
  implementedNonStreaming_run := @IsaWitness.Std.SimdLength.implementedNonStreaming_run
  implementedStreaming_run := @IsaWitness.Std.SimdLength.implementedStreaming_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts where
  currentLength_run := @IsaWitness.Std.SimdLength.currentLength_run
  currentNSVL_run := @IsaWitness.Std.SimdLength.currentNSVL_run
  currentSVL_run := @IsaWitness.Std.SimdLength.currentSVL_run
  intCastMin := @IsaWitness.Std.SimdLength.intCastMin
  lengthSetup_run := @IsaWitness.Std.SimdLength.lengthSetup_run
  require_run := @IsaWitness.Std.SimdLength.require_run
  roundedLength_valid := @IsaWitness.Std.SimdLength.roundedLength_valid

instance : IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts where
  agree_Z := @IsaWitness.Std.SimdReg.agree_Z
  updateZ_frames := @IsaWitness.Std.SimdReg.updateZ_frames
  vectorUpdate_eq := @IsaWitness.Std.SimdReg.vectorUpdate_eq

instance : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Facts where
  agree_bInt := @IsaWitness.Std.SimdReg.agree_bInt

instance : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts where
  writeV_run := @IsaWitness.Std.SimdReg.writeV_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts where
  enterTrap_run := @IsaWitness.Std.SveAccess.enterTrap_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts where
  checkSystemAccess_off := @IsaWitness.Std.SysTable.checkSystemAccess_off
  currentELTail_el0 := @IsaWitness.Std.SysTable.currentELTail_el0
  enterLift := @IsaWitness.Std.SysTable.enterLift
  exceptPureBind := @IsaWitness.Std.SysTable.exceptPureBind
  rawRead_run := @IsaWitness.Std.SysTable.rawRead_run
  rawWrite_run := @IsaWitness.Std.SysTable.rawWrite_run
  runLift := @IsaWitness.Std.SysTable.runLift

instance : IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Restoring.Facts where
  rawWriteT_restoringXt := @IsaWitness.Std.SysTable.rawWriteT_restoringXt
  rawWrite_restoringXt := @IsaWitness.Std.SysTable.rawWrite_restoringXt

instance : IsaWitness.ModelIface.ModelFacts.Kit.SysTableFpGate.Facts where
  fpcrRead_gate := @IsaWitness.Std.SysTable.fpcrRead_gate
  fpcrWrite_gate := @IsaWitness.Std.SysTable.fpcrWrite_gate
  fpsrRead_gate := @IsaWitness.Std.SysTable.fpsrRead_gate
  fpsrWrite_gate := @IsaWitness.Std.SysTable.fpsrWrite_gate

instance : IsaWitness.ModelIface.ModelFacts.Kit.SysTableWrappers.Facts where
  dczid_el0_read := @IsaWitness.Std.SysTable.Wrappers.dczid_el0_read
  fpcr_read := @IsaWitness.Std.SysTable.Wrappers.fpcr_read
  fpcr_write := @IsaWitness.Std.SysTable.Wrappers.fpcr_write
  fpsr_read := @IsaWitness.Std.SysTable.Wrappers.fpsr_read
  fpsr_write := @IsaWitness.Std.SysTable.Wrappers.fpsr_write
  nzcv_read := @IsaWitness.Std.SysTable.Wrappers.nzcv_read
  nzcv_write := @IsaWitness.Std.SysTable.Wrappers.nzcv_write
  tpidr_el0_read := @IsaWitness.Std.SysTable.Wrappers.tpidr_el0_read
  tpidr_el0_write := @IsaWitness.Std.SysTable.Wrappers.tpidr_el0_write
  tpidrro_el0_read := @IsaWitness.Std.SysTable.Wrappers.tpidrro_el0_read

instance : IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0 where
  memReadP_readCfg := @IsaWitness.Std.UserView.memReadP_readCfg
  readCfg_occ := @IsaWitness.Std.UserView.readCfg_occ

instance : IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1 where
  execConfig_of_readCfg := @IsaWitness.Std.UserView.execConfig_of_readCfg

instance : IsaWitness.ModelIface.ModelFacts.Kit.VectorEnable.Facts where
  el0Mode_run := @IsaWitness.Std.VectorEnable.el0Mode_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.VectorEnableModel.Facts where
  askEnabled_run := @IsaWitness.Std.VectorEnable.askEnabled_run
  isOriginalSVEEnabled_run := @IsaWitness.Std.VectorEnable.isOriginalSVEEnabled_run

instance : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts where
  getWrite := @IsaWitness.Std.VectorHalves.getWrite

instance : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts where
  result_run := @IsaWitness.Std.VectorResult.result_run

instance : IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts where
  agree_PC := @IsaWitness.Std.agree_PC
  agree_b32 := @IsaWitness.Std.agree_b32
  agree_b64 := @IsaWitness.Std.agree_b64
  agree_bBool := @IsaWitness.Std.agree_bBool
  agree_gpr := @IsaWitness.Std.agree_gpr

instance : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts where
  ae_bte := @IsaWitness.Std.ae_bte
  ae_take := @IsaWitness.Std.ae_take

instance : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts where
  bumpsState_regs := @IsaWitness.Std.BtiStep.bumpsState_regs
  ready_see := @IsaWitness.Std.BtiStep.ready_see
  run_bumps := @IsaWitness.Std.BtiStep.run_bumps
  see_frames := @IsaWitness.Std.BtiStep.see_frames

universe u_mf1 in
instance : IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.{u_mf1} where
  armTryCatchG := @IsaWitness.Std.Kit.Closure.CS.armTryCatchG
  assertG := @IsaWitness.Std.Kit.Closure.CS.assertG
  bindE := @IsaWitness.Std.Kit.Closure.CS.bindE
  diteE := @IsaWitness.Std.Kit.Closure.CS.diteE
  diteG := @IsaWitness.Std.Kit.Closure.CS.diteG
  forInIntE := @IsaWitness.Std.Kit.Closure.CS.forInIntE
  forInIntG := @IsaWitness.Std.Kit.Closure.CS.forInIntG
  forInListE := @IsaWitness.Std.Kit.Closure.CS.forInListE
  forInListG := @IsaWitness.Std.Kit.Closure.CS.forInListG
  iteE := @IsaWitness.Std.Kit.Closure.CS.iteE
  iteG := @IsaWitness.Std.Kit.Closure.CS.iteG
  liftE := @IsaWitness.Std.Kit.Closure.CS.liftE
  mapE := @IsaWitness.Std.Kit.Closure.CS.mapE
  mapG := @IsaWitness.Std.Kit.Closure.CS.mapG
  memWriteG := @IsaWitness.Std.Kit.Closure.CS.memWriteG
  monadLiftE := @IsaWitness.Std.Kit.Closure.CS.monadLiftE
  natFixG := @IsaWitness.Std.Kit.Closure.CS.natFixG
  ndrecG := @IsaWitness.Std.Kit.Closure.CS.ndrecG
  pickG := @IsaWitness.Std.Kit.Closure.CS.pickG
  pureE := @IsaWitness.Std.Kit.Closure.CS.pureE
  rangeG := @IsaWitness.Std.Kit.Closure.CS.rangeG
  realG := @IsaWitness.Std.Kit.Closure.CS.realG
  runME := @IsaWitness.Std.Kit.Closure.CS.runME
  runSME := @IsaWitness.Std.Kit.Closure.CS.runSME
  sailTryCatchG := @IsaWitness.Std.Kit.Closure.CS.sailTryCatchG
  sqrtG := @IsaWitness.Std.Kit.Closure.CS.sqrtG
  throwE := @IsaWitness.Std.Kit.Closure.CS.throwE
  throwSME := @IsaWitness.Std.Kit.Closure.CS.throwSME
  untilE := @IsaWitness.Std.Kit.Closure.CS.untilE
  untilG := @IsaWitness.Std.Kit.Closure.CS.untilG
  whileE := @IsaWitness.Std.Kit.Closure.CS.whileE
  whileG := @IsaWitness.Std.Kit.Closure.CS.whileG
  writeBytesG := @IsaWitness.Std.Kit.Closure.CS.writeBytesG

instance : IsaWitness.ModelIface.ModelFacts.Model.Closure.CSKeep.Facts where
  csClosed := @IsaWitness.Std.Kit.Closure.CS.csClosed
  csKeep_iff := @IsaWitness.Std.Kit.Closure.CS.csKeep_iff
  writeRegK := @IsaWitness.Std.Kit.Closure.CS.writeRegK

universe u_mf1 in
instance : IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.{u_mf1} where
  armTryCatchG := @IsaWitness.Std.Kit.Closure.RL.armTryCatchG
  assertG := @IsaWitness.Std.Kit.Closure.RL.assertG
  bindE := @IsaWitness.Std.Kit.Closure.RL.bindE
  diteE := @IsaWitness.Std.Kit.Closure.RL.diteE
  diteG := @IsaWitness.Std.Kit.Closure.RL.diteG
  forInIntE := @IsaWitness.Std.Kit.Closure.RL.forInIntE
  forInIntG := @IsaWitness.Std.Kit.Closure.RL.forInIntG
  forInListE := @IsaWitness.Std.Kit.Closure.RL.forInListE
  forInListG := @IsaWitness.Std.Kit.Closure.RL.forInListG
  iteE := @IsaWitness.Std.Kit.Closure.RL.iteE
  iteG := @IsaWitness.Std.Kit.Closure.RL.iteG
  liftE := @IsaWitness.Std.Kit.Closure.RL.liftE
  mapE := @IsaWitness.Std.Kit.Closure.RL.mapE
  mapG := @IsaWitness.Std.Kit.Closure.RL.mapG
  memWriteG := @IsaWitness.Std.Kit.Closure.RL.memWriteG
  monadLiftE := @IsaWitness.Std.Kit.Closure.RL.monadLiftE
  natFixG := @IsaWitness.Std.Kit.Closure.RL.natFixG
  ndrecG := @IsaWitness.Std.Kit.Closure.RL.ndrecG
  pickG := @IsaWitness.Std.Kit.Closure.RL.pickG
  pureE := @IsaWitness.Std.Kit.Closure.RL.pureE
  rangeG := @IsaWitness.Std.Kit.Closure.RL.rangeG
  realG := @IsaWitness.Std.Kit.Closure.RL.realG
  runME := @IsaWitness.Std.Kit.Closure.RL.runME
  runSME := @IsaWitness.Std.Kit.Closure.RL.runSME
  sailTryCatchG := @IsaWitness.Std.Kit.Closure.RL.sailTryCatchG
  sqrtG := @IsaWitness.Std.Kit.Closure.RL.sqrtG
  throwE := @IsaWitness.Std.Kit.Closure.RL.throwE
  throwSME := @IsaWitness.Std.Kit.Closure.RL.throwSME
  untilE := @IsaWitness.Std.Kit.Closure.RL.untilE
  untilG := @IsaWitness.Std.Kit.Closure.RL.untilG
  whileE := @IsaWitness.Std.Kit.Closure.RL.whileE
  whileG := @IsaWitness.Std.Kit.Closure.RL.whileG
  writeBytesG := @IsaWitness.Std.Kit.Closure.RL.writeBytesG

instance : IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Contracts.Facts where
  ofAlwaysOk := @IsaWitness.Std.Kit.Closure.UserOnly.ofAlwaysOk
  runs_iff := @IsaWitness.Std.Kit.Closure.UserOnly.runs_iff
  userOnly_iff := @IsaWitness.Std.Kit.Closure.UserOnly.userOnly_iff

instance : IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Generator.Facts where
  bindEarly := @IsaWitness.Std.Kit.Closure.UserOnly.bindEarly
  liftEarly := @IsaWitness.Std.Kit.Closure.UserOnly.liftEarly
  pureEarly := @IsaWitness.Std.Kit.Closure.UserOnly.pureEarly
  runUserSME := @IsaWitness.Std.Kit.Closure.UserOnly.runUserSME
  throwEarly := @IsaWitness.Std.Kit.Closure.UserOnly.throwEarly

instance : IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Primitives.Facts where
  bindUser := @IsaWitness.Std.Kit.Closure.UserOnly.bindUser
  iteUser := @IsaWitness.Std.Kit.Closure.UserOnly.iteUser
  pureUser := @IsaWitness.Std.Kit.Closure.UserOnly.pureUser
  readBytesBacked := @IsaWitness.Std.Kit.Closure.UserOnly.readBytesBacked
  readUser := @IsaWitness.Std.Kit.Closure.UserOnly.readUser
  writeUser := @IsaWitness.Std.Kit.Closure.UserOnly.writeUser

instance : IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Success.Facts where
  ok_of_userOnly_of_noUser := @IsaWitness.Std.Kit.Closure.UserOnly.ok_of_userOnly_of_noUser

instance : IsaWitness.ModelIface.ModelFacts.Model.Closure.WKeep.Facts where
  of_eq := @IsaWitness.Std.Kit.Closure.WKeep.of_eq
  run_eq := @IsaWitness.Std.Kit.Closure.WKeep.run_eq
  wClosed := @IsaWitness.Std.Kit.Closure.WKeep.wClosed
  wKeep_iff := @IsaWitness.Std.Kit.Closure.WKeep.wKeep_iff
  writeRegW := @IsaWitness.Std.Kit.Closure.WKeep.writeRegW

instance : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts where
  bind_ok := @IsaWitness.Std.bind_ok
  btc_run := @IsaWitness.Std.btc_run
  bteAt_run := @IsaWitness.Std.bteAt_run
  eod_off := @IsaWitness.Std.eod_off
  eod_on_btc := @IsaWitness.Std.eod_on_btc
  feature_run := @IsaWitness.Std.feature_run
  halted_run := @IsaWitness.Std.halted_run
  pstate_get := @IsaWitness.Std.pstate_get
  sail_ite_apply := @IsaWitness.Std.sail_ite_apply
  thisInstrAddr_run := @IsaWitness.Std.thisInstrAddr_run
  usingAArch32_run := @IsaWitness.Std.usingAArch32_run

instance : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Copy.Facts where
  Loc_copy_frame := @IsaWitness.Std.Loc.copy_frame

instance : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Shared.Facts where
  rset_self := @IsaWitness.Std.rset_self

instance : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts where
  ModelGen_run_PASpace := @IsaWitness.Std.ModelGen.run_PASpace

instance : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts where
  ModelGen_run_AccessDescriptor := @IsaWitness.Std.ModelGen.run_AccessDescriptor
  ModelGen_run_ExceptionRecord := @IsaWitness.Std.ModelGen.run_ExceptionRecord

instance : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts where
  bind_okS := @IsaWitness.Std.Regime.bind_okS
  bit1_cases := @IsaWitness.Std.Regime.bit1_cases
  bit2_cases := @IsaWitness.Std.Regime.bit2_cases
  branchAddr0_regs := @IsaWitness.Std.Regime.branchAddr0_regs
  bump_regs := @IsaWitness.Std.Regime.bump_regs
  effTbi0_regs := @IsaWitness.Std.Regime.effTbi0_regs
  effTbi0_run := @IsaWitness.Std.Regime.effTbi0_run
  effTbiOk_of := @IsaWitness.Std.Regime.effTbiOk_of
  el2Enabled_regs := @IsaWitness.Std.Regime.el2Enabled_regs
  el2Enabled_run := @IsaWitness.Std.Regime.el2Enabled_run
  el2_ne := @IsaWitness.Std.Regime.el2_ne
  el3_ne := @IsaWitness.Std.Regime.el3_ne
  elIsInHost0_regs := @IsaWitness.Std.Regime.elIsInHost0_regs
  elIsInHost0_run := @IsaWitness.Std.Regime.elIsInHost0_run
  elK_regs := @IsaWitness.Std.Regime.elK_regs
  elK_run := @IsaWitness.Std.Regime.elK_run
  elUsing_false := @IsaWitness.Std.Regime.elUsing_false
  elUsing_regs := @IsaWitness.Std.Regime.elUsing_regs
  elUsing_run := @IsaWitness.Std.Regime.elUsing_run
  haveAArch32EL_false := @IsaWitness.Std.Regime.haveAArch32EL_false
  haveAArch32EL_run := @IsaWitness.Std.Regime.haveAArch32EL_run
  haveAArch64_run := @IsaWitness.Std.Regime.haveAArch64_run
  haveEL_run := @IsaWitness.Std.Regime.haveEL_run
  isSecureBelowEL3_regs := @IsaWitness.Std.Regime.isSecureBelowEL3_regs
  isSecureBelowEL3_run := @IsaWitness.Std.Regime.isSecureBelowEL3_run
  isSecureEL2Enabled_regs := @IsaWitness.Std.Regime.isSecureEL2Enabled_regs
  isSecureEL2Enabled_run := @IsaWitness.Std.Regime.isSecureEL2Enabled_run
  pure_apply := @IsaWitness.Std.Regime.pure_apply
  s1Regime0_cases := @IsaWitness.Std.Regime.s1Regime0_cases
  s1Regime0_ne := @IsaWitness.Std.Regime.s1Regime0_ne
  s1Regime0_regs := @IsaWitness.Std.Regime.s1Regime0_regs
  s1Regime0_run := @IsaWitness.Std.Regime.s1Regime0_run
  secureOnly_run := @IsaWitness.Std.Regime.secureOnly_run
  unknownBool_run := @IsaWitness.Std.Regime.unknownBool_run

instance : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0 where
  occLabel_run := @IsaWitness.Std.occLabel_run
  skipState_regs := @IsaWitness.Std.skipState_regs

instance : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1 where
  run_bump := @IsaWitness.Std.Prog.run_bump
  run_call := @IsaWitness.Std.Prog.run_call
  run_choose := @IsaWitness.Std.Prog.run_choose
  run_done := @IsaWitness.Std.Prog.run_done
  run_peek := @IsaWitness.Std.Prog.run_peek
  run_raise := @IsaWitness.Std.Prog.run_raise
  run_setRegs := @IsaWitness.Std.Prog.run_setRegs
  run_skip := @IsaWitness.Std.Prog.run_skip
  run_test := @IsaWitness.Std.Prog.run_test

instance : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts where
  agree_features := @IsaWitness.Std.SimdAccess.agree_features
  agree_pstateField := @IsaWitness.Std.SimdAccess.agree_pstateField
  askEL2_run := @IsaWitness.Std.SimdAccess.askEL2_run
  askHost_run := @IsaWitness.Std.SimdAccess.askHost_run
  checkAdvSimd_run := @IsaWitness.Std.SimdAccess.checkAdvSimd_run
  checkFPEnabled_regs := @IsaWitness.Std.SimdAccess.checkFPEnabled_regs
  checkFpen_run := @IsaWitness.Std.SimdAccess.checkFpen_run
  el2EnabledSites := @IsaWitness.Std.SimdAccess.el2EnabledSites
  el2Query_run := @IsaWitness.Std.SimdAccess.el2Query_run
  el3Priority_run := @IsaWitness.Std.SimdAccess.el3Priority_run
  el3TrapUndefined_run := @IsaWitness.Std.SimdAccess.el3TrapUndefined_run
  elUsingSites := @IsaWitness.Std.SimdAccess.elUsingSites
  exceptionSyndrome_run := @IsaWitness.Std.SimdAccess.exceptionSyndrome_run
  fpTrap_result := @IsaWitness.Std.SimdAccess.fpTrap_result
  haveEL2_eq := @IsaWitness.Std.SimdAccess.haveEL2_eq
  haveEL3_eq := @IsaWitness.Std.SimdAccess.haveEL3_eq
  isInHost_run := @IsaWitness.Std.SimdAccess.isInHost_run
  lift_ok := @IsaWitness.Std.SimdAccess.lift_ok
  lift_read := @IsaWitness.Std.SimdAccess.lift_read
  syndrome_regs := @IsaWitness.Std.SimdAccess.syndrome_regs

universe u_mf1 in
instance : IsaWitness.ModelIface.ModelFacts.Model.Summary.Gen.Facts.{u_mf1} where
  armTryCatchG := @IsaWitness.Std.SummaryPhase0.Gen.armTryCatchG
  forInListE := @IsaWitness.Std.SummaryPhase0.Gen.forInListE
  forInListG := @IsaWitness.Std.SummaryPhase0.Gen.forInListG
  liftE := @IsaWitness.Std.SummaryPhase0.Gen.liftE
  natFixG := @IsaWitness.Std.SummaryPhase0.Gen.natFixG
  runME := @IsaWitness.Std.SummaryPhase0.Gen.runME
  sailTryCatchG := @IsaWitness.Std.SummaryPhase0.Gen.sailTryCatchG
  sqrtG := @IsaWitness.Std.SummaryPhase0.Gen.sqrtG
  throwE := @IsaWitness.Std.SummaryPhase0.Gen.throwE
  untilG := @IsaWitness.Std.SummaryPhase0.Gen.untilG
  writeBytesG := @IsaWitness.Std.SummaryPhase0.Gen.writeBytesG

instance : IsaWitness.ModelIface.ModelFacts.ForArch where
  Base_Draw := inferInstance
  Base_Regs_GPR := inferInstance
  Base_Regs_SP := inferInstance
  Kit_AddSubShift_Core_Lemmas := inferInstance
  Kit_Branch_GcsPlan_Hcrx := inferInstance
  Kit_BtiEffects := inferInstance
  Kit_Core_FuelLoops := inferInstance
  Kit_Core_PreservesOn := inferInstance
  Kit_Debug_Internal_IsbProfileRun := inferInstance
  Kit_Debug_Internal_SysTablePmu := inferInstance
  Kit_EodCases := inferInstance
  Kit_GprResult := inferInstance
  Kit_LoadStore_Align := inferInstance
  Kit_LoadStore_BigEndian := inferInstance
  Kit_LoadStore_Effects := inferInstance
  Kit_LoadStore_Ordered := inferInstance
  Kit_LoadStore_PairFrames := inferInstance
  Kit_LoadStore_RangeTransfer := inferInstance
  Kit_LoadStore_Reads := inferInstance
  Kit_LoadStore_SIMDFP_Facts_Part1 := inferInstance
  Kit_LoadStore_SIMDFPPairFrames := inferInstance
  Kit_LoadStore_SIMDStructureLane := inferInstance
  Kit_LoadStore_Single := inferInstance
  Kit_LoadStore_WbDecode := inferInstance
  Kit_LoadStore_Writeback := inferInstance
  Kit_Memory_Internal_AccDescEL0 := inferInstance
  Kit_Memory_Internal_GcsPush := inferInstance
  Kit_Memory_Internal_MpamEL0 := inferInstance
  Kit_Memory_Internal_Security := inferInstance
  Kit_RangeFold := inferInstance
  Kit_ScalarFP_EffectBounds := inferInstance
  Kit_SimdLength := inferInstance
  Kit_SimdLengthQuery := inferInstance
  Kit_SimdReg := inferInstance
  Kit_SveAccess_Trap := inferInstance
  Kit_SysTableCore := inferInstance
  Kit_SysTableFpGate := inferInstance
  Kit_SysTableWrappers := inferInstance
  Kit_UserView_ReadOk_Facts_Part0 := inferInstance
  Kit_UserView_ReadOk_Facts_Part1 := inferInstance
  Kit_VectorEnable := inferInstance
  Kit_VectorEnableModel := inferInstance
  Kit_VectorHalves := inferInstance
  Model_Agree := inferInstance
  Model_AlwaysErr := inferInstance
  Model_BtiStep := inferInstance
  Model_Closure_CS_u0 := inferInstance
  Model_Closure_CS_u1 := inferInstance
  Model_Closure_CSKeep := inferInstance
  Model_Closure_RL_u0 := inferInstance
  Model_Closure_RL_u1 := inferInstance
  Model_Closure_UserOnly_Contracts := inferInstance
  Model_Closure_UserOnly_Generator := inferInstance
  Model_Closure_UserOnly_Primitives := inferInstance
  Model_Closure_UserOnly_Success := inferInstance
  Model_Closure_WKeep := inferInstance
  Model_EndOfDecode := inferInstance
  Model_ModelGenRun_Part0 := inferInstance
  Model_ModelGenRun_Part1 := inferInstance
  Model_Regime := inferInstance
  Model_Run_Facts_Part0 := inferInstance
  Model_Run_Facts_Part1 := inferInstance
  Model_SimdAccess := inferInstance
  Model_Summary_Gen_u0 := inferInstance
  Model_Summary_Gen_u1 := inferInstance
  Model_BtiStep_SpecProofs := inferInstance
  Kit_EodCases_SpecProofs := inferInstance
  Kit_FeatureProgram_WrapProofs := inferInstance

instance : IsaWitness.ModelIface.ModelFacts.ForStep where
  Kit_AddSubShift_Core_Lemmas := inferInstance
  Kit_BtiEffects := inferInstance
  Kit_Debug_Internal_IsbProfileRun := inferInstance
  Kit_Debug_Internal_SysTablePmu := inferInstance
  Kit_EodCases := inferInstance
  Kit_GprResult := inferInstance
  Kit_LoadStore_Align := inferInstance
  Kit_LoadStore_Reads := inferInstance
  Kit_LoadStore_SIMDFP_Facts_Part0 := inferInstance
  Kit_LoadStore_SIMDStructure := inferInstance
  Kit_LoadStore_Sequence := inferInstance
  Kit_LoadStore_Single := inferInstance
  Kit_LoadStore_WbDecode := inferInstance
  Kit_Memory_Internal_AccDescASIMD := inferInstance
  Kit_Memory_Internal_AccDescAtomicEL0 := inferInstance
  Kit_Memory_Internal_AccDescEL0 := inferInstance
  Kit_Memory_Internal_Atomic := inferInstance
  Kit_Memory_Internal_Exclusive := inferInstance
  Kit_Memory_Internal_MemStep := inferInstance
  Kit_Memory_Internal_MpamEL0 := inferInstance
  Kit_Memory_Internal_Security := inferInstance
  Kit_RangeFold := inferInstance
  Kit_ReadyBtiStep := inferInstance
  Kit_SimdLengthQuery := inferInstance
  Kit_SimdReg := inferInstance
  Kit_SimdVectorStore := inferInstance
  Kit_SysTableCore := inferInstance
  Kit_SysTableCore_Restoring := inferInstance
  Kit_VectorEnableModel := inferInstance
  Kit_VectorResult := inferInstance
  Model_Agree := inferInstance
  Model_AlwaysErr := inferInstance
  Model_BtiStep := inferInstance
  Model_Closure_CS_u0 := inferInstance
  Model_Closure_CS_u1 := inferInstance
  Model_Closure_RL_u0 := inferInstance
  Model_Closure_RL_u1 := inferInstance
  Model_Closure_UserOnly_Contracts := inferInstance
  Model_Closure_UserOnly_Primitives := inferInstance
  Model_Closure_WKeep := inferInstance
  Model_EndOfDecode := inferInstance
  Model_LocFrame_Copy := inferInstance
  Model_LocFrame_Shared := inferInstance
  Model_Regime := inferInstance
  Model_Run_Facts_Part0 := inferInstance
  Model_Run_Facts_Part1 := inferInstance
  Model_SimdAccess := inferInstance

instance : IsaWitness.ModelIface.ModelFacts.ForStep.Add1 where
  Base_Regs_SP_Add1 := inferInstance
  Kit_LoadStore_SIMDFP_Add1 := inferInstance
  Kit_LoadStore_SIMDStructureLane_Add1 := inferInstance
  Kit_Memory_Internal_AccDescASIMD_Add1 := inferInstance
  Kit_Memory_Internal_MpamASIMD := inferInstance
  Kit_SimdVectorStore_Add1 := inferInstance
