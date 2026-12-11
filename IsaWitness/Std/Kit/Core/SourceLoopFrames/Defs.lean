/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- CORE: Symbolic fuel induction preserves a state projection through the actual
-- generic Sail until combinator, including early-return and fuel-error results.
public import IsaWitness.Std.Kit.Core.ObservationFrame
public import ArmFull.SpecializationV1

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace IsaWitness.Std.Kit.Core.SourceLoopFrames
open ObservationFrame
abbrev State := SequentialState Regs oracleChoiceSource

end IsaWitness.Std.Kit.Core.SourceLoopFrames
