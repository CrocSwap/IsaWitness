/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.SveV1.V
public import IsaWitness.ModelIface.Step.Export.SveV1.V.Walk
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.C2
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.NoUserFrames

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model Cycle Cycle.Proof UserView
set_option autoImplicit false
attribute [local instance] stepSupplier

theorem sveWalkFrame {s u : State} {see : Int}
    (hb : DataMemoryBacked s) (h : Mem.Store.MemPremises s) (i : ExecInvW [] s s)
    (hr : u.regs = Register.SEE.set see s.regs) (hm : u.mem = s.mem) (phase : CycleExecReady u) :
    DataMemoryBacked u ∧ Mem.Store.MemPremises u ∧ ExecInvW [] u u :=
  walkFrame IsaWitness.Export.C2.cfgAtControlLocal hb h i hr hm phase

theorem sveFetchFrame {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : FetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) :
    CycleExecReady sX ∧ DataMemoryBacked sX ∧ Mem.Store.MemPremises sX ∧ ExecInvW [] sX sX :=
  fetchFrame IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    endianAtUser H reach mem

end IsaWitness.Std.SveV1
