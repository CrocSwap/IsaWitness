/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
public import IsaWitness.Arch.Interface.Exception.Drive

/-! # User L2 (A24) Preserve memory and tags across handoff and actual exception entry. -/

open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.ModelIface.Model
namespace IsaWitness.Release.Export.UserEntry
set_option autoImplicit false

public theorem entryMemQuiet [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    {s entry t : State} (same : Drive.Same s entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry)
    {e : exception} (run : AArch64_TakeException el rec ret off entry = .error (.User e) t) :
    t.mem = s.mem ∧ t.tags = s.tags := by
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, tags⟩ :=
    ((@IsaWitness.ModelIface.Arch.ArchFacts.Open.Exception.Internal.EntryIesbObserved.Facts.takeException_observed hMF inferInstance el rec ret off entry ctx quiet).2 e t run).2
  exact ⟨mem.trans same.2.1, tags.trans same.2.2.1⟩

end IsaWitness.Release.Export.UserEntry
