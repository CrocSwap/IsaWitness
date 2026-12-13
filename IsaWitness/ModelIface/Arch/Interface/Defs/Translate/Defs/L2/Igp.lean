/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import ArmFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Translate.Defs.L2.Igp` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option Elab.async false
open IsaWitness.Std.Translate
/-- `s` after the `InGuardedPage` write of `g`. -/
def igp (g : Bool) (s : State) : State := { s with regs := Register.InGuardedPage.set g s.regs }

/-- `t` with the leaf `d`'s guarded-page bit written, for an instruction fetch; `t` for a data
  access. -/
def regsAt (acc : AccessDescriptor) (d : BitVec 64) (t : State) : State :=
  if (acc.acctype == AccessType.AccessType_IFETCH) = true then igp (d.getLsbD 50) t else t

end IsaWitness.Std.Translate.Proof
