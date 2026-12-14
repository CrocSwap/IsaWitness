/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L2.ErrorQuiet

/-!
# L6 Lane L2 (M9 ErrorCallRoutes): `ReturnsOfNil` (D1043, v10 `Cycle.Proof.ReturnsOfNil`)

A draw-safe `Prog` with no calls and no raises always returns (`Prog.returns_of_nil`).
-/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.ModelIface.Model IsaWitness.Std

namespace IsaWitness.Cycle.Proof.L6.L2
set_option autoImplicit false

private theorem undef_pure_ron {α : Type} (u : Undef α) (hu : u.Safe)
    (l : ChoiceLabel) (s : State) : ∃ v, u.run l s = .ok v s := by
  cases u with
  | bits _ => exact ⟨_, rfl⟩
  | bool => exact ⟨_, rfl⟩
  | int => exact ⟨_, rfl⟩
  | nat => exact ⟨_, rfl⟩
  | range lo hi =>
    change lo ≤ hi at hu
    simp only [Undef.run, PreSail.undefined_range_at, hu, ↓reduceIte, bind, EStateM.bind, pure,
      EStateM.pure, PreSail.chooseAt]
    exact ⟨_, rfl⟩
  | real => exact ⟨_, rfl⟩
  | model _ => exact hu l s

private theorem run_skip_ron (ks : Regs → List Nat) (k : Prog) (s : State) :
    (Prog.skip ks k).run s = k.run (skipState (ks s.regs) s) := by
  change (EStateM.bind (skipSites (ks s.regs)) (fun _ => k.run) s) = _
  suffices ∀ (sites : List Nat) (u : State),
      EStateM.bind (skipSites sites) (fun _ => k.run) u = k.run (skipState sites u) from
    this (ks s.regs) s
  intro sites
  induction sites with
  | nil => intro u; rfl
  | cons n ns ih => intro u; exact ih (bumpState n u)

private theorem run_test_ron (c : State → Bool) (t e : Prog) (s : State) :
    (Prog.test c t e).run s = if c s then t.run s else e.run s := by
  simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases c s <;> rfl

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
        rw [run_skip_ron]
        exact ih c r safe _
  | peek f k ih =>
    cases hc with | peek c =>
      cases hr with | peek r =>
        exact ih _ (c _) (r _) (safe _) _
  | choose site u k ih =>
    cases hc with | choose c =>
      cases hr with | choose r =>
        simp only [Prog.DrawsSafe] at safe
        obtain ⟨v, hv⟩ := undef_pure_ron u safe.1 (nextLabel site s) (bumpState site s)
        change ∃ t, EStateM.bind (u.run (nextLabel site s)) (fun v => (k v).run)
          (bumpState site s) = .ok () t
        rw [EStateM.bind, hv]
        exact ih v (c v) (r v) (safe.2 v) _
  | test pred t e it ie =>
    cases hc with | test ct ce =>
      cases hr with | test rt re =>
        simp only [Prog.DrawsSafe] at safe
        rw [run_test_ron]
        split
        · exact it ct rt safe.1 _
        · exact ie ce re safe.2 _
  | call c k ih => cases hc with | call bad _ => cases bad s
  | raise e => cases hr with | raise bad => cases bad s

end IsaWitness.Cycle.Proof.L6.L2
