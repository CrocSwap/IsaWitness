/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CycleKeepsUserDefs
public import IsaWitness.Release.Export.CycleKeepsUserSplitPLDefs
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.CfgLocs
public import IsaWitness.Release.Export.FormInventory

@[expose] public noncomputable section
open IsaWitness.Release.Export.CycleKeepsUser

open IsaWitness.Release.Export.CycleKeepsUserSplitPL

namespace IsaWitness.Release.Export.S3RebuildCfg
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Release.Export.CycleKeepsUserSplitPL

set_option autoImplicit false

/-- The `S3HypG` configuration fields that `rLocs` determines (with `CPTR_EL3` for `esm`). -/
structure CfgCarry (s : State) : Prop where
  syncCfg : CycleSynchronousEntryConfig s.regs
  intCfg : CycleInterruptEntryConfig s.regs
  nonSecure : NonSecureCycle s.regs
  gcsEnRes0 : featureAt s.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get s.regs) = 0#1
  ls64Dep : featureAt s.regs .FEAT_LS64_V = true ∨ featureAt s.regs .FEAT_LS64_ACCDATA = true →
    featureAt s.regs .FEAT_LS64 = true
  noMteStoreOnly : featureAt s.regs .FEAT_MTE_STORE_ONLY = false
  mte4PAuth2 : featureAt s.regs .FEAT_MTE4 = true → featureAt s.regs .FEAT_PAuth2 = true
  pien : featureAt s.regs .FEAT_S1PIE = false → featureAt s.regs .FEAT_S1POE = false →
    _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get s.regs) = 0#1
  esm : featureAt s.regs .FEAT_SME = false →
    _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get s.regs) = 0#1
  pmuUserOff : PerfUserAccessOff s
  lse2 : featureAt s.regs .FEAT_LSE2 = true
  noMTE2 : featureAt s.regs .FEAT_MTE2 = false

section Main
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
end Main

end IsaWitness.Release.Export.S3RebuildCfg
