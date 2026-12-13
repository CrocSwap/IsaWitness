/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
-- CORE: Generic preservation for successful state-monad returns, and explicit
-- impossibility of successful return. Error states are never silently framed.
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames

@[expose] public noncomputable section
namespace IsaWitness.Std.Kit.Core.SuccessFrame
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
end IsaWitness.Std.Kit.Core.SuccessFrame
