/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5B.ErrorCallsDefs

@[expose] public noncomputable section

/-! # L6 Lane L5B (`M3`): `AccessErrorCalls` — `ErrorCalls` for barrier/query/trap calls -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.L6.L5B
set_option autoImplicit false

def accessCallKinds : List CallKind :=
  [.barrier, .barrierExt, .query, .fpAccessTrap, .systemAccessTrap]

/-- Build `ErrorCalls` for `accessCallKinds` from per-family handlers. -/
theorem accessErrorCalls {Q : ∀ {α : Type}, State → Call α → Prop} {E : State → Prop}
    {W : Footprint} {r : State} {term : ∀ {α : Type}, Call α → Prop}
    (hBar : ErrorCalls @Q E W [.barrier, .barrierExt] r @term)
    (hQry : ErrorCalls @Q E W [.query] r @term)
    (hTrap : ErrorCalls @Q E W [.fpAccessTrap, .systemAccessTrap] r @term) :
    ErrorCalls @Q E W accessCallKinds r @term := by
  intro α a u hm hi hq
  simp only [accessCallKinds, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hk | hk | hk | hk | hk
  · exact hBar a u (by simp [hk]) hi hq
  · exact hBar a u (by simp [hk]) hi hq
  · exact hQry a u (by simp [hk]) hi hq
  · exact hTrap a u (by simp [hk]) hi hq
  · exact hTrap a u (by simp [hk]) hi hq

end IsaWitness.Cycle.Proof.L6.L5B
