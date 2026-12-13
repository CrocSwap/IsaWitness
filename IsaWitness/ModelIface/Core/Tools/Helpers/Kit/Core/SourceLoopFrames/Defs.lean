/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
-- CORE: Symbolic fuel induction preserves a state projection through the actual
-- generic Sail until combinator, including early-return and fuel-error results.
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import ArmFull.SpecializationV1

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace IsaWitness.Std.Kit.Core.SourceLoopFrames
open ObservationFrame

end IsaWitness.Std.Kit.Core.SourceLoopFrames
