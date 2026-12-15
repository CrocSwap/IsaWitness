/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.AddSubImm
public import IsaWitness.Forms.TwoRun.BranchQuiet

/-!
# `Forms.TwoRun.AddSubImmBr`: ADD/SUB (immediate) under the branch invariant (D1634)

The ALU class rule over the label `brLab` (invariant `BrInv`), so that ALU and branch steps share
one invariant and chain in either order. `BrInv` is preserved: the result footprint and the decode
latch miss `PSTATE.BTYPE` and `FeatureImpl`.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms.AddSubImm
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

theorem resultFootprint_misses_br (S : Bool) (x : Fields) :
    ∀ w ∈ resultFootprint S x,
      w.overlaps (.pstate .BTYPE) = false ∧ w.overlaps (.field .FeatureImpl) = false := by
  intro w hw
  unfold resultFootprint dstFootprint at hw
  cases S <;> by_cases hd : x.Rd.toNat < 31 <;>
    simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
      List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    (try rcases hw with rfl | rfl) <;> (try subst hw) <;> exact ⟨rfl, rfl⟩

variable [A : Facts] {er : Event → Event}

theorem addSubImm_br_pair (S op : Bool) (see : Int) (ks : List Nat) (pub : List Loc)
    (pubMem : Nat → Prop) {Le : Lab} (x : Fields) :
    ∀ c ∈ BtiStep.cases (execSpec S op) see ks, ∀ (real : Type) [SailReal real],
      ProgPair er (brLab pub pubMem) Le ((brLab pub pubMem).drop (resultFootprint S x))
        (c.prog real x) (c.prog real x) :=
  pair_addSubImm_cases S op see ks
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => brInv_frames (BtiStep.see_frames see) (by decide) (by decide) h)
    (fun _ h => brInv_noBti h)
    (fun x _ h => brInv_frames (result_frames S op x)
      (fun w hw => (resultFootprint_misses_br S x w hw).1)
      (fun w hw => (resultFootprint_misses_br S x w hw).2) h) x

omit A in
theorem addSubImm_pc_pubBr {pub : List Loc} {pubMem : Nat → Prop} (S : Bool) (x : Fields)
    (hpc : Loc.field ._PC ∈ pub) :
    Loc.field ._PC ∈ ((brLab pub pubMem).drop (resultFootprint S x)).pub := by
  simp only [Lab.drop, brLab, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  exact ⟨hpc, resultFootprint_misses_pc S x⟩

variable {Le : Lab} {pub : List Loc} {pubMem : Nat → Prop}
  (hf : Loc.field .FeatureImpl ∈ pub) (real : Type) [SailReal real] (x : Fields) (pc : Int)
  {s s' : State} (hs : Low (brLab pub pubMem) s s')
include hf hs

theorem add_decode_pairBr (hstep : Add.data.Step) (hu : UserReady Add.form s)
    (hu' : UserReady Add.form s') :
    PairAt er Le ((brLab pub pubMem).drop (resultFootprint false x)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Add.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Add.encode x)) s s' :=
  decode_pair Add.data rfl hstep (fun s hu => BtiStep.covers _ _ _ _ s hu)
    (btiCases_ctx _ _ _ hf) real x
    (fun c hc => addSubImm_br_pair false false _ _ pub pubMem x c hc real) pc hu hu' hs

theorem adds_decode_pairBr (hstep : Adds.data.Step) (hu : UserReady Adds.form s)
    (hu' : UserReady Adds.form s') :
    PairAt er Le ((brLab pub pubMem).drop (resultFootprint true x)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Adds.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Adds.encode x)) s s' :=
  decode_pair Adds.data rfl hstep (fun s hu => BtiStep.covers _ _ _ _ s hu)
    (btiCases_ctx _ _ _ hf) real x
    (fun c hc => addSubImm_br_pair true false _ _ pub pubMem x c hc real) pc hu hu' hs

theorem sub_decode_pairBr (hstep : Sub.data.Step) (hu : UserReady Sub.form s)
    (hu' : UserReady Sub.form s') :
    PairAt er Le ((brLab pub pubMem).drop (resultFootprint false x)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Sub.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Sub.encode x)) s s' :=
  decode_pair Sub.data rfl hstep (fun s hu => BtiStep.covers _ _ _ _ s hu)
    (btiCases_ctx _ _ _ hf) real x
    (fun c hc => addSubImm_br_pair false true _ _ pub pubMem x c hc real) pc hu hu' hs

theorem subs_decode_pairBr (hstep : Subs.data.Step) (hu : UserReady Subs.form s)
    (hu' : UserReady Subs.form s') :
    PairAt er Le ((brLab pub pubMem).drop (resultFootprint true x)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Subs.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Subs.encode x)) s s' :=
  decode_pair Subs.data rfl hstep (fun s hu => BtiStep.covers _ _ _ _ s hu)
    (btiCases_ctx _ _ _ hf) real x
    (fun c hc => addSubImm_br_pair true true _ _ pub pubMem x c hc real) pc hu hu' hs

end IsaWitness.Forms.TwoRun
