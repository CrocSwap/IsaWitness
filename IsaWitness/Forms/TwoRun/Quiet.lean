/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.PublicForm

/-!
# `Forms.TwoRun.Quiet`: public-read programs with no reachable call or draw (D1634)

`Quiet I p`: every model call and value draw of `p` sits under a test that the invariant `I`
decides against it. For such a program with a public read set, two runs from low-equivalent states
are related with no premise on calls or draws (`pair_quiet`). With `BrInv` (BTYPE clear, SPE and
BRBE not implemented) this covers the direct branches: their profiling calls, the not-taken SPE
draw and the BTI exception are all unreachable.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

/-- The reachable part of the program, under the invariant `I`, makes no call and no draw. -/
inductive Quiet (I : Regs → Prop) : Prog → Prop where
  | done : Quiet I .done
  | setRegs {g fp k} : Quiet I k → Quiet I (.setRegs g fp k)
  | bump {site k} : Quiet I k → Quiet I (.bump site k)
  | skip {ks k} : Quiet I k → Quiet I (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, Quiet I (k v)) → Quiet I (.peek f k)
  | test {c t e} : Quiet I t → Quiet I e → Quiet I (.test c t e)
  /-- The invariant decides the test false: only the else branch is reached. -/
  | testF {c t e} : (∀ s : State, I s.regs → c s = false) → Quiet I e → Quiet I (.test c t e)
  /-- The invariant decides the test true: only the then branch is reached. -/
  | testT {c t e} : (∀ s : State, I s.regs → c s = true) → Quiet I t → Quiet I (.test c t e)
  | raise {e} : Quiet I (.raise e)

variable [A : Facts] {er : Event → Event}

theorem pair_quiet {L : Lab} {R W : List Loc}
    (hR : ∀ l ∈ R, l ∈ L.pub)
    (hclosed : ∀ l ∈ L.pub, ∀ w ∈ W, w.overlaps l = true → w = l)
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ W) →
      ∀ r, L.inv r → L.inv (g r)) :
    ∀ {p : Prog}, p.Reads R → p.FramesOK → p.Writes W → Quiet L.inv p →
      ProgPair er L L L p p := by
  have ag : ∀ {s s' : State}, Low L s s' → Agree R s.regs s'.regs :=
    fun h l hl => h.regs l (hR l hl)
  intro p hr
  induction hr with
  | done => intro _ _ _; exact pair_done (Lab.Le.refl _)
  | @setRegs g fp k hg _ ih =>
    intro hf hw hq
    cases hf with | setRegs fr hk =>
    cases hw with | setRegs hsub hk' =>
    cases hq with | setRegs hk'' =>
    refine pair_setRegs (low_setRegs_pub fr fr
      (fun s s' h => hg s s' s.regs s'.regs (ag h) (ag h)) (fun l hl => ?_) (fun _ h => h)
      (fun s h => hinv _ _ (fr s) hsub _ h) (fun s h => hinv _ _ (fr s) hsub _ h))
      (ih hk hk' hk'')
    by_cases ho : ∃ w ∈ fp, w.overlaps l = true
    · obtain ⟨w, hw, hov⟩ := ho
      left
      rw [← hclosed l hl w (hsub w hw) hov]
      exact hw
    · right
      refine ⟨hl, fun w hw => ?_⟩
      cases h : w.overlaps l
      · rfl
      · exact absurd ⟨w, hw, h⟩ ho
  | bump _ ih =>
    intro hf hw hq
    cases hf with | bump hk =>
    cases hw with | bump hk' =>
    cases hq with | bump hk'' =>
    exact pair_bump (ih hk hk' hk'')
  | skip hks _ ih =>
    intro hf hw hq
    cases hf with | skip hk =>
    cases hw with | skip hk' =>
    cases hq with | skip hk'' =>
    exact pair_skip (fun s s' h => hks _ _ (ag h)) (ih hk hk' hk'')
  | peek hfv _ ih =>
    intro hf hw hq
    cases hf with | peek hk =>
    cases hw with | peek hk' =>
    cases hq with | peek hk'' =>
    exact pair_peek (V := Eq) (fun s s' h => hfv _ _ (ag h))
      (fun a b hab => by subst hab; exact ih a (hk a) (hk' a) (hk'' a))
  | choose _ _ => intro _ _ hq; cases hq
  | @test c t e hcv _ _ iht ihe =>
    intro hf hw hq
    cases hf with | test hft hfe =>
    cases hw with | test hwt hwe =>
    cases hq with
    | test hqt hqe =>
      exact pair_test (fun s s' h => hcv s s' (ag h)) (iht hft hwt hqt) (ihe hfe hwe hqe)
    | testF hc hqe => exact pair_test_false hc hc (ihe hfe hwe hqe)
    | testT hc hqt =>
      intro s s' h
      show PairAt er L L _ (if c s then t.run else e.run) (if c s' then t.run else e.run) s s'
      rw [hc s h.inv, hc s' h.inv']
      exact iht hft hwt hqt s s' h
  | call _ _ => intro _ _ hq; cases hq
  | raise hev =>
    intro _ _ _
    exact pair_raise (fun s s' h => hev s s' (ag h)) (Lab.Le.refl _)

end IsaWitness.Forms.TwoRun
