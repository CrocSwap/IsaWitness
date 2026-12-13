module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SveAccess.Trap
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableFpGate
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableWrappers
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.ModelGenRun.Part0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.ModelGenRun.Part1
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Summary.Gen
@[expose] public section
/-!
# IsaWitness.ModelIface.ModelFacts.ForArch ([F], D617; GENERATED by gen_modelfacts.py)

Every ModelFacts class that Arch cites, bundled: `variable
[IsaWitness.ModelIface.ModelFacts.ForArch]` brings them all into scope.
-/

class IsaWitness.ModelIface.ModelFacts.ForArch : Prop where
  Base_Draw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts
  Base_Regs_GPR : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
  Base_Regs_SP : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
  Kit_AddSubShift_Core_Lemmas : IsaWitness.ModelIface.ModelFacts.Kit.AddSubShift.Core.Lemmas.Facts
  Kit_Branch_GcsPlan_Hcrx : IsaWitness.ModelIface.ModelFacts.Kit.Branch.GcsPlan.Hcrx.Facts
  Kit_BtiEffects : IsaWitness.ModelIface.ModelFacts.Kit.BtiEffects.Facts
  Kit_Core_FuelLoops : IsaWitness.ModelIface.ModelFacts.Kit.Core.FuelLoops.Facts
  Kit_Core_PreservesOn : IsaWitness.ModelIface.ModelFacts.Kit.Core.PreservesOn.Facts
  Kit_Debug_Internal_IsbProfileRun :
      IsaWitness.ModelIface.ModelFacts.Kit.Debug.Internal.IsbProfileRun.Facts
  Kit_Debug_Internal_SysTablePmu :
      IsaWitness.ModelIface.ModelFacts.Kit.Debug.Internal.SysTablePmu.Facts
  Kit_EodCases : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
  Kit_GprResult : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts
  Kit_LoadStore_Align : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
  Kit_LoadStore_BigEndian : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts
  Kit_LoadStore_Effects : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Effects.Facts
  Kit_LoadStore_Ordered : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts
  Kit_LoadStore_PairFrames : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.PairFrames.Facts
  Kit_LoadStore_RangeTransfer : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts
  Kit_LoadStore_Reads : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Reads.Facts
  Kit_LoadStore_SIMDFP_Facts_Part1 :
      IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Facts.Part1
  Kit_LoadStore_SIMDFPPairFrames :
      IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts
  Kit_LoadStore_SIMDStructureLane :
      IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Facts
  Kit_LoadStore_Single : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
  Kit_LoadStore_WbDecode : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
  Kit_LoadStore_Writeback : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts
  Kit_Memory_Internal_AccDescEL0 :
      IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts
  Kit_Memory_Internal_GcsPush : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.GcsPush.Facts
  Kit_Memory_Internal_MpamEL0 : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MpamEL0.Facts
  Kit_Memory_Internal_Security : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts
  Kit_RangeFold : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts
  Kit_ScalarFP_EffectBounds : IsaWitness.ModelIface.ModelFacts.Kit.ScalarFP.EffectBounds.Facts
  Kit_SimdLength : IsaWitness.ModelIface.ModelFacts.Kit.SimdLength.Facts
  Kit_SimdLengthQuery : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts
  Kit_SimdReg : IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts
  Kit_SveAccess_Trap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts
  Kit_SysTableCore : IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts
  Kit_SysTableFpGate : IsaWitness.ModelIface.ModelFacts.Kit.SysTableFpGate.Facts
  Kit_SysTableWrappers : IsaWitness.ModelIface.ModelFacts.Kit.SysTableWrappers.Facts
  Kit_UserView_ReadOk_Facts_Part0 : IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0
  Kit_UserView_ReadOk_Facts_Part1 : IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1
  Kit_VectorEnable : IsaWitness.ModelIface.ModelFacts.Kit.VectorEnable.Facts
  Kit_VectorEnableModel : IsaWitness.ModelIface.ModelFacts.Kit.VectorEnableModel.Facts
  Kit_VectorHalves : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts
  Model_Agree : IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts
  Model_AlwaysErr : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts
  Model_BtiStep : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
  Model_Closure_CS_u0 : IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.{0}
  Model_Closure_CS_u1 : IsaWitness.ModelIface.ModelFacts.Model.Closure.CS.Facts.{1}
  Model_Closure_CSKeep : IsaWitness.ModelIface.ModelFacts.Model.Closure.CSKeep.Facts
  Model_Closure_RL_u0 : IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.{0}
  Model_Closure_RL_u1 : IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.{1}
  Model_Closure_UserOnly_Contracts :
      IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Contracts.Facts
  Model_Closure_UserOnly_Generator :
      IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Generator.Facts
  Model_Closure_UserOnly_Primitives :
      IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Primitives.Facts
  Model_Closure_UserOnly_Success :
      IsaWitness.ModelIface.ModelFacts.Model.Closure.UserOnly.Success.Facts
  Model_Closure_WKeep : IsaWitness.ModelIface.ModelFacts.Model.Closure.WKeep.Facts
  Model_EndOfDecode : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
  Model_ModelGenRun_Part0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts
  Model_ModelGenRun_Part1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts
  Model_Regime : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
  Model_Run_Facts_Part0 : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
  Model_Run_Facts_Part1 : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
  Model_SimdAccess : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
  Model_Summary_Gen_u0 : IsaWitness.ModelIface.ModelFacts.Model.Summary.Gen.Facts.{0}
  Model_Summary_Gen_u1 : IsaWitness.ModelIface.ModelFacts.Model.Summary.Gen.Facts.{1}
  Model_BtiStep_SpecProofs : IsaWitness.Std.BtiStep.SpecProofs
  Kit_EodCases_SpecProofs : IsaWitness.Std.EodCases.SpecProofs
  Kit_FeatureProgram_WrapProofs : IsaWitness.Std.FeatureProgram.WrapProofs

attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Base_Draw
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Base_Regs_GPR
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Base_Regs_SP
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_AddSubShift_Core_Lemmas
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_Branch_GcsPlan_Hcrx
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_BtiEffects
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_Core_FuelLoops
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_Core_PreservesOn
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_Debug_Internal_IsbProfileRun
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_Debug_Internal_SysTablePmu
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_EodCases
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_GprResult
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_LoadStore_Align
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_LoadStore_BigEndian
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_LoadStore_Effects
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_LoadStore_Ordered
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_LoadStore_PairFrames
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_LoadStore_RangeTransfer
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_LoadStore_Reads
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_LoadStore_SIMDFP_Facts_Part1
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_LoadStore_SIMDFPPairFrames
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_LoadStore_SIMDStructureLane
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_LoadStore_Single
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_LoadStore_WbDecode
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_LoadStore_Writeback
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_Memory_Internal_AccDescEL0
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_Memory_Internal_GcsPush
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_Memory_Internal_MpamEL0
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_Memory_Internal_Security
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_RangeFold
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_ScalarFP_EffectBounds
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_SimdLength
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_SimdLengthQuery
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_SimdReg
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_SveAccess_Trap
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_SysTableCore
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_SysTableFpGate
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_SysTableWrappers
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_UserView_ReadOk_Facts_Part0
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_UserView_ReadOk_Facts_Part1
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_VectorEnable
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_VectorEnableModel
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_VectorHalves
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Agree
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_AlwaysErr
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_BtiStep
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Closure_CS_u0
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Closure_CS_u1
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Closure_CSKeep
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Closure_RL_u0
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Closure_RL_u1
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Closure_UserOnly_Contracts
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Closure_UserOnly_Generator
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Closure_UserOnly_Primitives
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Closure_UserOnly_Success
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Closure_WKeep
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_EndOfDecode
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_ModelGenRun_Part0
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_ModelGenRun_Part1
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Regime
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Run_Facts_Part0
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Run_Facts_Part1
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_SimdAccess
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Summary_Gen_u0
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_Summary_Gen_u1
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Model_BtiStep_SpecProofs
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_EodCases_SpecProofs
attribute [instance] IsaWitness.ModelIface.ModelFacts.ForArch.Kit_FeatureProgram_WrapProofs
