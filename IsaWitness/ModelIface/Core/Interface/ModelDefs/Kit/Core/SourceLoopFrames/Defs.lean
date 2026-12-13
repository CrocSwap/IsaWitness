/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull.SpecializationV1
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Core.SourceLoopFrames.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Kit.Core.SourceLoopFrames
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open ObservationFrame
abbrev State := SequentialState Regs oracleChoiceSource

end IsaWitness.Std.Kit.Core.SourceLoopFrames
