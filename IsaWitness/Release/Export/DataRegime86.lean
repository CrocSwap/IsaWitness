/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.SveV1.V.Walk
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Straddle

public section
open ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Release.Export
set_option autoImplicit false
attribute [local instance] SveV1.stepSupplier

theorem little86 (s : State) (el : s.regs.PSTATE.EL = 0#2) (rw : s.regs.PSTATE.nRW = 0#1)
    (aa : featureAt s.regs .FEAT_AA64EL0 = true) (above : Regime.noAArch32Above s.regs)
    (nv : featureAt s.regs .FEAT_NV2 = false) (le : LdstKit.BigEnd.bigEnd0 s.regs = false)
    (k : AccessType) : Translate.runVal (BigEndian k) s = some false :=
  (SveV1.endianAtUser k s el rw aa above nv).trans (congrArg some le)

theorem range86 (s : State) (a b : BitVec 64) (same : b.getLsbD 55 = a.getLsbD 55) :
    Translate.cfgAt s b = Translate.cfgAt s a :=
  ModelIface.Arch.S3Straddle.Facts.cfgAt_sameVARange (hMF := inferInstance) s a b same

theorem cfgEdit86 (s t : State) (regs : t.regs = s.regs) (a : BitVec 64) :
    Translate.cfgAt t a = Translate.cfgAt s a :=
  ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
    (hMF := inferInstance) s t a regs

end IsaWitness.Release.Export
end
