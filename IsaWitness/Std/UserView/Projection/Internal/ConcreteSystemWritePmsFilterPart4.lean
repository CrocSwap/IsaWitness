/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemWritePmsSource
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemWriteTactics

namespace IsaWitness.Std.UserView.ConcreteSystemWrite
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

theorem eventFilterPart4_agreement (r : BitVec 64) (tail : BitVec 64 → SailM Unit)
    (next : ∀ x, InScope (tail x)) : InScope (eventFilterPart4 r tail) := by
  rw [eventFilterPart4_eq]
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
