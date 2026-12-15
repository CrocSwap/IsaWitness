/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.Low
public import IsaWitness.Forms.Common.Data2

/-!
# `Forms.TwoRun.BtiStep`: two-run rule for the `BtiStep` case builder (D1634)

The 490 `ExecSpec` forms share the case list `BtiStep.cases`: the decode prefix (`SEE` set to a
constant, the decode draws) and, with FEAT_BTI, a branch-target check before the execute. One
lemma lifts a two-run fact for the execute `E.prog x` to every case. The check takes its fault
branch only when a branch-target fault is pending; the label's invariant rules it out (`NoBti`),
the normal-retirement scope of the class rules.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

/-- No branch-target fault is pending on these registers. -/
@[expose] def NoBti (r : Regs) : Prop := ∀ s : State, s.regs = r → btiFault s = false

variable [A : Facts] {er : Event → Event}

/-- A framed update whose footprint misses the BTI check's reads keeps `NoBti`. -/
theorem noBti_frames {fp : Footprint} {g : Regs → Regs} (fr : fp.Frames g)
    (hd : ∀ w ∈ fp, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false) {r : Regs} (h : NoBti r) :
    NoBti (g r) := by
  intro s hs
  have hag : Agree BtiStep.btiReads s.regs r := by
    intro l hl
    rw [hs]
    exact A.agree_symm (A.agree_of_frames fr (fun w hw => hd w hw l hl) r) l
      (List.mem_singleton_self l)
  rw [BtiStep.btiFault_agree (ls := BtiStep.btiReads) (fun _ h => h) s { s with regs := r } hag]
  exact h _ rfl

omit A in
theorem see_misses_bti : ∀ w ∈ BtiStep.seeFootprint, ∀ l ∈ BtiStep.btiReads,
    w.overlaps l = false := by
  decide

omit A in
theorem pair_bumps {L Le L' : Lab} (ks : List Nat) {p q : Prog}
    (hp : ProgPair er L Le L' p q) :
    ProgPair er L Le L' (BtiStep.bumps ks p) (BtiStep.bumps ks q) := by
  induction ks with
  | nil => exact hp
  | cons k ks ih => exact pair_bump ih

/-- The decode prefix keeps the label: `SEE` receives a constant. -/
theorem pair_decodePrefix {L Le L' : Lab} {see : Int} {ks : List Nat} {p q : Prog}
    (hsee : ∀ l ∈ L.pub, l ∈ BtiStep.seeFootprint ∨
      (l ∈ L.pub ∧ ∀ w ∈ BtiStep.seeFootprint, w.overlaps l = false))
    (hinv : ∀ r, L.inv r → L.inv (Register.SEE.set see r))
    (hp : ProgPair er L Le L' p q) :
    ProgPair er L Le L' (BtiStep.decodePrefix see ks p) (BtiStep.decodePrefix see ks q) :=
  pair_setRegs
    (low_setRegs_pub (fun _ => BtiStep.see_frames see) (fun _ => BtiStep.see_frames see)
      (fun s s' _ => BtiStep.see_agree see s.regs s'.regs) hsee (fun _ h => h)
      (fun _ h => hinv _ h) (fun _ h => hinv _ h))
    (pair_bumps ks hp)

/-- Every `BtiStep` case of an execute with a two-run fact has the two-run fact. -/
theorem pair_btiCases {F : Type} (E : BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    {L Le L' : Lab}
    (hsee : ∀ l ∈ L.pub, l ∈ BtiStep.seeFootprint ∨
      (l ∈ L.pub ∧ ∀ w ∈ BtiStep.seeFootprint, w.overlaps l = false))
    (hinv : ∀ r, L.inv r → L.inv (Register.SEE.set see r))
    (hbti : ∀ r, L.inv r → NoBti r) (x : F)
    (hE : ProgPair er L Le L' (E.prog x) (E.prog x)) :
    ∀ c ∈ BtiStep.cases E see ks, ∀ (real : Type) [SailReal real],
      ProgPair er L Le L' (c.prog real x) (c.prog real x) := by
  intro c hc real _
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact pair_decodePrefix hsee hinv hE
  · exact pair_decodePrefix hsee hinv
      (pair_test_false (fun s h => hbti _ h s rfl) (fun s h => hbti _ h s rfl) hE)

end IsaWitness.Forms.TwoRun
