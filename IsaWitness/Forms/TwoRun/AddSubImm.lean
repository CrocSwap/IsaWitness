/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.BtiStep
public import IsaWitness.Forms.AddSubImm.Table0
public import IsaWitness.Forms.TwoRun.Decode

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

omit A in
theorem resultFootprint_misses_pc (S : Bool) (x : Fields) :
    ∀ w ∈ resultFootprint S x, w.overlaps (Loc.field ._PC) = false := by
  intro w hw
  unfold resultFootprint dstFootprint at hw
  cases S <;> by_cases hd : x.Rd.toNat < 31 <;>
    simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
      List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    (try rcases hw with rfl | rfl) <;> (try subst hw) <;> rfl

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

namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms.AddSubImm
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)

variable [A : Facts] {er : Event → Event}

/-- The label of the ALU class rules: public locations `pub`, public bytes `pubMem`, invariant: no
pending branch-target fault. -/
@[expose] def aluLab (pub : List Loc) (pubMem : Nat → Prop) : Lab :=
  { pub := pub, pubMem := pubMem, inv := NoBti }

/-- The class rule over the case list, every side condition discharged: from `aluLab pub` to
`aluLab pub` minus the written footprint. -/
theorem addSubImm_cases_pair (S op : Bool) (see : Int) (ks : List Nat) (pub : List Loc)
    (pubMem : Nat → Prop) {Le : Lab} (x : Fields) :
    ∀ c ∈ BtiStep.cases (execSpec S op) see ks, ∀ (real : Type) [SailReal real],
      ProgPair er (aluLab pub pubMem) Le ((aluLab pub pubMem).drop (resultFootprint S x))
        (c.prog real x) (c.prog real x) :=
  pair_addSubImm_cases S op see ks
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames see) see_misses_bti h)
    (fun _ h => h)
    (fun x _ h => noBti_frames (result_frames S op x) (resultFootprint_misses_bti S x) h) x

omit A in
/-- The program counter stays public across the rule. -/
theorem addSubImm_pc_pub {pub : List Loc} {pubMem : Nat → Prop} (S : Bool) (x : Fields)
    (hpc : Loc.field ._PC ∈ pub) :
    Loc.field ._PC ∈ ((aluLab pub pubMem).drop (resultFootprint S x)).pub := by
  simp only [Lab.drop, aluLab, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  exact ⟨hpc, resultFootprint_misses_pc S x⟩

variable {Le : Lab} {pub : List Loc} {pubMem : Nat → Prop}
  (hf : Loc.field .FeatureImpl ∈ pub) (real : Type) [SailReal real] (x : Fields) (pc : Int)
  {s s' : State} (hs : Low (aluLab pub pubMem) s s')
include hf hs

theorem add_decode_pair (hstep : Add.data.Step) (hu : UserReady Add.form s)
    (hu' : UserReady Add.form s') :
    PairAt er Le ((aluLab pub pubMem).drop (resultFootprint false x)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Add.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Add.encode x)) s s' :=
  decode_pair Add.data rfl hstep (fun s hu => BtiStep.covers _ _ _ _ s hu)
    (btiCases_ctx _ _ _ hf) real x
    (fun c hc => addSubImm_cases_pair false false _ _ pub pubMem x c hc real) pc hu hu' hs

theorem adds_decode_pair (hstep : Adds.data.Step) (hu : UserReady Adds.form s)
    (hu' : UserReady Adds.form s') :
    PairAt er Le ((aluLab pub pubMem).drop (resultFootprint true x)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Adds.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Adds.encode x)) s s' :=
  decode_pair Adds.data rfl hstep (fun s hu => BtiStep.covers _ _ _ _ s hu)
    (btiCases_ctx _ _ _ hf) real x
    (fun c hc => addSubImm_cases_pair true false _ _ pub pubMem x c hc real) pc hu hu' hs

theorem sub_decode_pair (hstep : Sub.data.Step) (hu : UserReady Sub.form s)
    (hu' : UserReady Sub.form s') :
    PairAt er Le ((aluLab pub pubMem).drop (resultFootprint false x)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Sub.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Sub.encode x)) s s' :=
  decode_pair Sub.data rfl hstep (fun s hu => BtiStep.covers _ _ _ _ s hu)
    (btiCases_ctx _ _ _ hf) real x
    (fun c hc => addSubImm_cases_pair false true _ _ pub pubMem x c hc real) pc hu hu' hs

theorem subs_decode_pair (hstep : Subs.data.Step) (hu : UserReady Subs.form s)
    (hu' : UserReady Subs.form s') :
    PairAt er Le ((aluLab pub pubMem).drop (resultFootprint true x)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Subs.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Subs.encode x)) s s' :=
  decode_pair Subs.data rfl hstep (fun s hu => BtiStep.covers _ _ _ _ s hu)
    (btiCases_ctx _ _ _ hf) real x
    (fun c hc => addSubImm_cases_pair true true _ _ pub pubMem x c hc real) pc hu hu' hs
end IsaWitness.Forms.TwoRun
