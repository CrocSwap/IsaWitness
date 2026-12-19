/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.RunOk.Defs
public import IsaWitness.Forms.TwoRun.Quiet

/-!
# `Forms.TwoRun.RunOk`: quiet programs without a reachable raise succeed (D1634)

`QuietOk I p`: `Quiet` with no reachable `raise`. From any state satisfying `I` (preserved by the
program's register writes), such a program runs to `.ok`. Used for the step non-vacuity witness.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

theorem skipSites_ok : ∀ (ks : List Nat) (s : State),
    ∃ t, (skipSites ks : SailM Unit) s = .ok () t ∧ t.regs = s.regs
  | [], s => ⟨s, rfl, rfl⟩
  | k :: ks, s => by
    obtain ⟨t, e, hr⟩ := skipSites_ok ks
      { s with choiceOcc := s.choiceOcc.insert k (s.choiceOcc.getD k 0 + 1) }
    exact ⟨t, e, hr⟩

theorem run_ok {I : Regs → Prop} {W : List Loc}
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ W) →
      ∀ r, I r → I (g r)) :
    ∀ {p : Prog}, QuietOk I p → p.FramesOK → p.Writes W → ∀ s : State, I s.regs →
      ∃ t, (p.run : SailM Unit) s = .ok () t := by
  intro p hq
  induction hq with
  | done => intro _ _ s _; exact ⟨s, rfl⟩
  | @setRegs g fp k _ ih =>
    intro hf hw s hs
    cases hf with | setRegs fr hk =>
    cases hw with | setRegs hsub hk' =>
    exact ih hk hk' { s with regs := g s s.regs } (hinv _ _ (fr s) hsub _ hs)
  | @bump site k _ ih =>
    intro hf hw s hs
    cases hf with | bump hk =>
    cases hw with | bump hk' =>
    exact ih hk hk' { s with choiceOcc := s.choiceOcc.insert site (s.choiceOcc.getD site 0 + 1) }
      hs
  | @skip ks k _ ih =>
    intro hf hw s hs
    cases hf with | skip hk =>
    cases hw with | skip hk' =>
    obtain ⟨t, e, hr⟩ := skipSites_ok (ks s.regs) s
    obtain ⟨u, eu⟩ := ih hk hk' t (hr ▸ hs)
    refine ⟨u, ?_⟩
    show EStateM.bind (skipSites (ks s.regs)) (fun _ => k.run) s = _
    simp only [EStateM.bind, e, eu]
  | @peek α f k _ ih =>
    intro hf hw s hs
    cases hf with | peek hk =>
    cases hw with | peek hk' =>
    exact ih (f s.regs) (hk _) (hk' _) s hs
  | @test c t e _ _ iht ihe =>
    intro hf hw s hs
    cases hf with | test hft hfe =>
    cases hw with | test hwt hwe =>
    show ∃ u, (if c s then t.run else e.run) s = _
    cases c s
    · exact ihe hfe hwe s hs
    · exact iht hft hwt s hs
  | @testF c t e hc _ ihe =>
    intro hf hw s hs
    cases hf with | test hft hfe =>
    cases hw with | test hwt hwe =>
    show ∃ u, (if c s then t.run else e.run) s = _
    rw [hc s hs]
    exact ihe hfe hwe s hs
  | @testT c t e hc _ iht =>
    intro hf hw s hs
    cases hf with | test hft hfe =>
    cases hw with | test hwt hwe =>
    show ∃ u, (if c s then t.run else e.run) s = _
    rw [hc s hs]
    exact iht hft hwt s hs

end IsaWitness.Forms.TwoRun
