/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Memory.Defs.GcsPush` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Memory
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def callConfig (s : State) :=
  (s.regs.PSTATE.EL, s.regs.PSTATE.nRW, s.regs.FeatureImpl,
    Register.__max_implemented_sveveclen.get s.regs, Register.__max_implemented_smeveclen.get
        s.regs)

end IsaWitness.Std.Memory
