/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.Run
public import IsaWitness.Std.Base.Draw
public import IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

/-!
# Programs that only fail by taking an exception (burn-5, pipeline A40 SvcCycleLift)

`prog_takenOnly`: a program that raises nothing itself (`Raises []`), whose draws are safe, whose writes keep an
invariant `Is`, and whose calls (from `Is`) end normally in `Is` or fail only with `Error_ExceptionTaken`, fails
only with `Error_ExceptionTaken`.
-/

open Sail ArmFull

namespace IsaWitness.Std
set_option autoImplicit false

public section

private theorem skipState_mem_tags (ks : List Nat) (s : State) :
    (skipState ks s).mem = s.mem ∧ (skipState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

theorem prog_takenOnly {Is : State → Prop} {ws : List Loc} {cs : List CallKind}
    (hSet : ∀ (g : State → Regs → Regs) (fp : Footprint), (∀ l ∈ fp, l ∈ ws) → (∀ s, fp.Frames (g s)) →
      ∀ s, Is s → Is { s with regs := g s s.regs })
    (hSame : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Is s → Is t)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s →
      (∀ v t, (c.run : SailM α) s = .ok v t → Is t) ∧
      ∀ e t, (c.run : SailM α) s = .error e t → e = .User (.Error_ExceptionTaken ())) :
    ∀ (p : Prog), p.Writes ws → p.Calls cs → p.Raises [] → p.DrawsSafe →
      ∀ s, Is s → ∀ e t, p.run s = .error e t → e = .User (.Error_ExceptionTaken ()) := by
  intro p
  induction p with
  | done => intro _ _ _ _ s _ e t h; simp at h
  | setRegs g fp fr k ih =>
    intro hW hC hR hD s hs e t h
    cases hW with | setRegs hfp hW' =>
    cases hC with | setRegs hC' =>
    cases hR with | setRegs hR' =>
    rw [Prog.run_setRegs] at h
    exact ih hW' hC' hR' hD _ (hSet g fp hfp fr s hs) e t h
  | bump site k ih =>
    intro hW hC hR hD s hs e t h
    cases hW with | bump hW' =>
    cases hC with | bump hC' =>
    cases hR with | bump hR' =>
    rw [Prog.run_bump] at h
    exact ih hW' hC' hR' hD _ (hSame s (bumpState site s) rfl rfl rfl hs) e t h
  | skip ks k ih =>
    intro hW hC hR hD s hs e t h
    cases hW with | skip hW' =>
    cases hC with | skip hC' =>
    cases hR with | skip hR' =>
    rw [Prog.run_skip] at h
    have hmt := skipState_mem_tags (ks s.regs) s
    exact ih hW' hC' hR' hD _ (hSame s _ (skipState_regs _ s) hmt.1 hmt.2 hs) e t h
  | peek f k ih =>
    intro hW hC hR hD s hs e t h
    cases hW with | peek hW' =>
    cases hC with | peek hC' =>
    cases hR with | peek hR' =>
    rw [Prog.run_peek] at h
    exact ih _ (hW' _) (hC' _) (hR' _) (hD _) s hs e t h
  | choose site u k ih =>
    intro hW hC hR hD s hs e t h
    cases hW with | choose hW' =>
    cases hC with | choose hC' =>
    cases hR with | choose hR' =>
    simp only [Prog.DrawsSafe] at hD
    obtain ⟨v0, hv0⟩ := undef_pure u hD.1 (nextLabel site s) (bumpState site s)
    rw [Prog.run_choose, hv0] at h
    exact ih v0 (hW' v0) (hC' v0) (hR' v0) (hD.2 v0) _ (hSame s (bumpState site s) rfl rfl rfl hs) e t h
  | test c tp ep iht ihe =>
    intro hW hC hR hD s hs e t h
    cases hW with | test hWt hWe =>
    cases hC with | test hCt hCe =>
    cases hR with | test hRt hRe =>
    simp only [Prog.DrawsSafe] at hD
    rw [Prog.run_test] at h
    split at h
    · exact iht hWt hCt hRt hD.1 s hs e t h
    · exact ihe hWe hCe hRe hD.2 s hs e t h
  | call c k ih =>
    intro hW hC hR hD s hs e t h
    cases hW with | call hW' =>
    cases hC with | call hk hC' =>
    cases hR with | call hR' =>
    rw [Prog.run_call] at h
    have hc := hCall (c s) s (hk s) hs
    rcases hrun : ((c s).run : SailM _) s with ⟨v, s'⟩ | ⟨e', s'⟩ <;> rw [hrun] at h
    · exact ih v (hW' v) (hC' v) (hR' v) (hD v) s' (hc.1 v s' hrun) e t h
    · cases h
      exact hc.2 _ _ hrun
  | raise ex =>
    intro _ _ hR _ s _ e t h
    cases hR with | raise hr => exact absurd (hr s) (List.not_mem_nil)

end

end IsaWitness.Std
