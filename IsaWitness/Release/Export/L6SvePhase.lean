/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.V.Fetch

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000

theorem reachedPhase {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w) :
    CycleExecReady x ∧ CycleSynchronousEntryConfig x.regs := by
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase, _, _, frame⟩ := sveFetchFrame H reach mem
  exact ⟨phase, frame.1.1.2.1.1⟩

end IsaWitness.Std.SveV1
