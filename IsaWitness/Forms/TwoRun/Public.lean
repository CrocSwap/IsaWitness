/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.Low

/-!
# `Forms.TwoRun.Public`: two-run rule for programs whose reads are public (D1634)

When every location a program reads (its `Prog.Reads` set) is public, two runs from low-equivalent
states make the same decisions, compute the same values and make the same calls; the label is kept
(`pair_public`). This is the rule for control-flow instructions (branches, returns), whose target
and condition must be public for constant time. The model calls the program makes and its value
draws enter as named two-run premises (`CallsPair`, `UndefPair`). `W` covers the program's register
updates; no public location may partially overlap it (`hclosed`).
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

variable [A : Facts] {er : Event → Event}

theorem pair_public {L : Lab} {R W : List Loc} {cs : List CallKind}
    (hR : ∀ l ∈ R, l ∈ L.pub)
    (hclosed : ∀ l ∈ L.pub, ∀ w ∈ W, w.overlaps l = true → w = l)
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ W) →
      ∀ r, L.inv r → L.inv (g r))
    (hcall : CallsPair er cs L) (hundef : UndefPair er L) :
    ∀ {p : Prog}, p.Reads R → p.FramesOK → p.Writes W → p.Calls cs →
      ProgPair er L L L p p := by
  have ag : ∀ {s s' : State}, Low L s s' → Agree R s.regs s'.regs :=
    fun h l hl => h.regs l (hR l hl)
  intro p hr
  induction hr with
  | done => intro _ _ _; exact pair_done (Lab.Le.refl _)
  | @setRegs g fp k hg _ ih =>
    intro hf hw hc
    cases hf with | setRegs fr hk =>
    cases hw with | setRegs hsub hk' =>
    cases hc with | setRegs hk'' =>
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
    intro hf hw hc
    cases hf with | bump hk =>
    cases hw with | bump hk' =>
    cases hc with | bump hk'' =>
    exact pair_bump (ih hk hk' hk'')
  | skip hks _ ih =>
    intro hf hw hc
    cases hf with | skip hk =>
    cases hw with | skip hk' =>
    cases hc with | skip hk'' =>
    exact pair_skip (fun s s' h => hks _ _ (ag h)) (ih hk hk' hk'')
  | peek hfv _ ih =>
    intro hf hw hc
    cases hf with | peek hk =>
    cases hw with | peek hk' =>
    cases hc with | peek hk'' =>
    exact pair_peek (V := Eq) (fun s s' h => hfv _ _ (ag h))
      (fun a b hab => by subst hab; exact ih a (hk a) (hk' a) (hk'' a))
  | choose _ ih =>
    intro hf hw hc
    cases hf with | choose hk =>
    cases hw with | choose hk' =>
    cases hc with | choose hk'' =>
    exact pair_choose (fun l s s' h => hundef _ l s s' h)
      (fun v => ih v (hk v) (hk' v) (hk'' v))
  | test hcv _ _ iht ihe =>
    intro hf hw hc
    cases hf with | test hft hfe =>
    cases hw with | test hwt hwe =>
    cases hc with | test hct hce =>
    exact pair_test (fun s s' h => hcv s s' (ag h)) (iht hft hwt hct) (ihe hfe hwe hce)
  | @call α c k hcv _ ih =>
    intro hf hw hc
    cases hf with | call hk =>
    cases hw with | call hk' =>
    cases hc with | call hkind hk'' =>
    refine pair_call (V := Eq) (fun s s' h => ?_)
      (fun a b hab => by subst hab; exact ih a (hk a) (hk' a) (hk'' a))
    rw [← hcv s s' (ag h)]
    exact hcall (c s) (hkind s) s s' h
  | raise hev =>
    intro _ _ _
    exact pair_raise (fun s s' h => hev s s' (ag h)) (Lab.Le.refl _)

end IsaWitness.Forms.TwoRun
