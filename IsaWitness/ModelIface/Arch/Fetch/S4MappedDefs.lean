/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.ModelIface.Arch.Fetch.S4FramesDefs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- NEW fact (SPRINT-90, D819, cycle-design; no v10 source: the v10 S4 card had no `htags` or
`hchoice`): a successful EL0 fetch leaves allocation tags and the oracle choice state as they were.
The fetch writes neither: oracle draws are functions of the choice state and the occurrence label
(the translation part is `TranslateEquiv`'s `choiceState` clause), and the only memory write is the
descriptor update. -/
class _root_.IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped.Facts
    [IsaWitness.ModelIface.ModelFacts.ForArch] :
    Prop where
  fetch_tagsChoice : ∀ (s : State) (w : BitVec 32) (t : State), FetchScopeNS s →
    (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) t →
    t.tags = s.tags ∧ t.choiceState = s.choiceState


end IsaWitness.Std.Cycle.Proof
