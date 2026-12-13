/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import ArmFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.Arch.Interface.Translate.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Translate.Defs.L2.Loop` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate

variable {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
def FrameUpd (ee : Bool) (s t : State) (evs : List Event) (u : Option LeafUpdate) : Prop :=
  t.regs = s.regs ∧ t.mem = applyUpdate ee s.mem u ∧ t.events.toList = s.events.toList ++ evs ∧
    t.choiceState = s.choiceState ∧ t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput ∧
        t.tags = s.tags

end IsaWitness.Std.Translate.Proof
