/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.ErrorQuiet

/-!
# User Lane L2 (M9 ErrorCallRoutes): `ReturnsOfNil` (D1043, v10 `Cycle.Proof.ReturnsOfNil`)

A draw-safe `Prog` with no calls and no raises always returns (`Prog.returns_of_nil`).
-/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.ModelIface.Model IsaWitness.Std

namespace IsaWitness.Cycle.Proof.User.Effects
set_option autoImplicit false

theorem Prog.returns_of_nil {p : Prog} (hc : p.Calls []) (hr : p.Raises [])
    (safe : p.DrawsSafe) : Prog.Returns p := by
  intro s
  induction p generalizing s with
  | done => exact ⟨s, rfl⟩
  | setRegs g fp k ih =>
    cases hc with | setRegs c =>
      cases hr with | setRegs r =>
        exact ih c r safe _
  | bump site k ih =>
    cases hc with | bump c =>
      cases hr with | bump r =>
        exact ih c r safe _
  | skip sites k ih =>
    cases hc with | skip c =>
      cases hr with | skip r =>
        rw [run_skip_l2]
        exact ih c r safe _
  | peek f k ih =>
    cases hc with | peek c =>
      cases hr with | peek r =>
        exact ih _ (c _) (r _) (safe _) _
  | choose site u k ih =>
    cases hc with | choose c =>
      cases hr with | choose r =>
        simp only [Prog.DrawsSafe] at safe
        obtain ⟨v, hv⟩ := undef_pure_l2 u safe.1 (nextLabel site s) (bumpState site s)
        change ∃ t, EStateM.bind (u.run (nextLabel site s)) (fun v => (k v).run)
          (bumpState site s) = .ok () t
        rw [EStateM.bind, hv]
        exact ih v (c v) (r v) (safe.2 v) _
  | test pred t e it ie =>
    cases hc with | test ct ce =>
      cases hr with | test rt re =>
        simp only [Prog.DrawsSafe] at safe
        rw [run_test_l2]
        split
        · exact it ct rt safe.1 _
        · exact ie ce re safe.2 _
  | call c k ih => cases hc with | call bad _ => cases bad s
  | raise e => cases hr with | raise bad => cases bad s

end IsaWitness.Cycle.Proof.User.Effects
