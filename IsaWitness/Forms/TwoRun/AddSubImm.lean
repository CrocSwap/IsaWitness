/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.BtiStep
public import IsaWitness.Forms.AddSubImm.Data

/-!
# `Forms.TwoRun.AddSubImm`: two-run rules for ADD/ADDS/SUB/SUBS (immediate) (D1634)

For every operand and field value. The execute has no control flow and no events, so the two
runs agree on their observation whatever the operands hold. The written footprint (`Rd` or
`SP`, and `NZCV` for the flag-setting forms) leaves the public set (`pair_addSubImm`), or stays
public when every read is public (`pair_addSubImm_pub`).
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms.AddSubImm
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

variable [A : Facts] {er : Event → Event}

/-- Taint rule: secret operands make the written footprint secret. -/
theorem pair_addSubImm (S op : Bool) (x : Fields) {L Le : Lab}
    (hinv : ∀ r, L.inv r → L.inv (writeResult S op x r)) :
    ProgPair er L Le (L.drop (resultFootprint S x)) (execProg S op x) (execProg S op x) :=
  pair_bump <| pair_bump <| pair_bump <| pair_setRegs
    (low_setRegs (fun _ => result_frames S op x) (fun _ => result_frames S op x)
      (drop_sub (fun _ h => h)) (fun _ h => h) (fun _ h => hinv _ h) (fun _ h => hinv _ h))
    (pair_done (Lab.Le.refl _))

/-- Public rule: with every read public, the label is kept. -/
theorem pair_addSubImm_pub (S op : Bool) (x : Fields) {L Le : Lab}
    (hr : ∀ l ∈ readsList, l ∈ L.pub)
    (hpub : ∀ l ∈ L.pub, l ∈ resultFootprint S x ∨
      (l ∈ L.pub ∧ ∀ w ∈ resultFootprint S x, w.overlaps l = false))
    (hinv : ∀ r, L.inv r → L.inv (writeResult S op x r)) :
    ProgPair er L Le L (execProg S op x) (execProg S op x) :=
  pair_bump <| pair_bump <| pair_bump <| pair_setRegs
    (low_setRegs_pub (fun _ => result_frames S op x) (fun _ => result_frames S op x)
      (fun _ _ h => write_agree S op x (fun l hl => h.regs l (hr l hl))) hpub (fun _ h => h)
      (fun _ h => hinv _ h) (fun _ h => hinv _ h))
    (pair_done (Lab.Le.refl _))

omit A in
theorem resultFootprint_misses_bti (S : Bool) (x : Fields) :
    ∀ w ∈ resultFootprint S x, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false := by
  intro w hw l hl
  simp only [BtiStep.btiReads, List.mem_cons, List.not_mem_nil, or_false] at hl
  unfold resultFootprint dstFootprint at hw
  cases S <;> by_cases hd : x.Rd.toNat < 31 <;>
    simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
      List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    (try rcases hw with rfl | rfl) <;> (try subst hw) <;>
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The class rule over the form's cases, under the no-pending-BTI-fault invariant. -/
theorem pair_addSubImm_cases (S op : Bool) (see : Int) (ks : List Nat) {L Le : Lab}
    (hsee : ∀ l ∈ L.pub, l ∈ BtiStep.seeFootprint ∨
      (l ∈ L.pub ∧ ∀ w ∈ BtiStep.seeFootprint, w.overlaps l = false))
    (hinvSee : ∀ r, L.inv r → L.inv (Register.SEE.set see r))
    (hbti : ∀ r, L.inv r → NoBti r)
    (hinv : ∀ x r, L.inv r → L.inv (writeResult S op x r)) (x : Fields) :
    ∀ c ∈ BtiStep.cases (execSpec S op) see ks, ∀ (real : Type) [SailReal real],
      ProgPair er L Le (L.drop (resultFootprint S x)) (c.prog real x) (c.prog real x) :=
  pair_btiCases (execSpec S op) see ks
    (L := L) (L' := L.drop (resultFootprint S x)) hsee hinvSee hbti x
    (pair_addSubImm S op x (hinv x))

end IsaWitness.Forms.TwoRun
