/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Alg

[F] (D1634, additive): single-location agreement is symmetric and transitive, and a framed
register update keeps every location outside its footprint. Restated from
`Core.Tools.Helpers.Model.UserView.LocAlg` and `Core.P.Model.Summary.Laws.Core` for the two-run
rules of `Forms.TwoRun`; the instance is `Core.Export.TwoRunFacts`.
-/

namespace IsaWitness.Std
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option autoImplicit false in
/-- Location-agreement algebra for the two-run rules. -/
class _root_.IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts : Prop where
  agree_symm : ∀ {l : Loc} {a b : Regs}, Agree [l] a b → Agree [l] b a
  agree_trans : ∀ {l : Loc} {a b c : Regs}, Agree [l] a b → Agree [l] b c → Agree [l] a c
  agree_of_frames : ∀ {fp : List Loc} {g : Regs → Regs}, Footprint.Frames fp g → ∀ {l : Loc},
    (∀ w ∈ fp, w.overlaps l = false) → ∀ r : Regs, Agree [l] r (g r)
end IsaWitness.Std
