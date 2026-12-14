/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L2.ErrorQuiet
public import IsaWitness.ModelIface.Core.P.Model.Run
public import IsaWitness.ModelIface.Core.P.Base.Draw

/-!
# L6 Lane L2 (M9 ErrorCallRoutes): `ReturnsOfNil` (D1043, v10 `Cycle.Proof.ReturnsOfNil`)

A draw-safe `Prog` with no calls and no raises always returns (`Prog.returns_of_nil`).
-/

@[expose] public noncomputable section

open Sail ArmFull IsaWitness.Std

namespace IsaWitness.Cycle.Proof.L6.L2
set_option autoImplicit false

theorem Prog.returns_of_nil {p : Prog} (hc : p.Calls []) (hr : p.Raises [])
    (safe : p.DrawsSafe) : Prog.Returns p := by
  intro s
  induction p generalizing s with
  | done => exact ⟨s, rfl⟩
  | setRegs g fp k ih =>
    cases hc with | setRegs c =>
      cases hr with | setRegs r =>
        rw [Prog.run_setRegs]
        exact ih c r safe _
  | bump site k ih =>
    cases hc with | bump c =>
      cases hr with | bump r =>
        rw [Prog.run_bump]
        exact ih c r safe _
  | skip sites k ih =>
    cases hc with | skip c =>
      cases hr with | skip r =>
        rw [Prog.run_skip]
        exact ih c r safe _
  | peek f k ih =>
    cases hc with | peek c =>
      cases hr with | peek r =>
        rw [Prog.run_peek]
        exact ih _ (c _) (r _) (safe _) _
  | choose site u k ih =>
    cases hc with | choose c =>
      cases hr with | choose r =>
        simp only [Prog.DrawsSafe] at safe
        obtain ⟨v, hv⟩ := undef_pure u safe.1 (nextLabel site s) (bumpState site s)
        rw [Prog.run_choose, hv]
        exact ih v (c v) (r v) (safe.2 v) _
  | test pred t e it ie =>
    cases hc with | test ct ce =>
      cases hr with | test rt re =>
        simp only [Prog.DrawsSafe] at safe
        rw [Prog.run_test]
        split
        · exact it ct rt safe.1 _
        · exact ie ce re safe.2 _
  | call c k ih => cases hc with | call bad _ => cases bad s
  | raise e => cases hr with | raise bad => cases bad s

end IsaWitness.Cycle.Proof.L6.L2
