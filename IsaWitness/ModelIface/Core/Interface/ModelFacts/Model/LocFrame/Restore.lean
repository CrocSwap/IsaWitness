/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore

[F] (D1716, additive): single-location agreement is reflexive and transitive, and a restore
equation over a footprint disjoint from a location gives agreement on it. Restated from
`Core.P.Model.Summary.Laws.Core` for the instruction-cycle frame (`Cycle.Proof.InstrFrame`);
the instance is `Core.Export.InstrFrameFacts`.
-/

namespace IsaWitness.Std
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option autoImplicit false in
/-- Location agreement from restore equations, for the instruction-cycle frame. -/
class _root_.IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts : Prop where
  agree_refl : ∀ {l : Loc} {r : Regs}, Agree [l] r r
  agree_trans : ∀ {l : Loc} {a b c : Regs}, Agree [l] a b → Agree [l] b c → Agree [l] a c
  agree_of_restore : ∀ {fp : Footprint} {a b : Regs}, Footprint.restore fp a b = a →
    ∀ {l : Loc}, (∀ w ∈ fp, w.overlaps l = false) → Agree [l] a b
end IsaWitness.Std
