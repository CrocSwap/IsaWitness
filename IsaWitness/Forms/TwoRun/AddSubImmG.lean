/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.AddSubImmBr
public import IsaWitness.Forms.TwoRun.BranchGcs

/-!
# `Forms.TwoRun.AddSubImmG`: ADD/SUB (immediate) under `GcsInv` (D1634)

The ALU class rule over `gcsLab` (invariant `GcsInv`), the invariant of all eight branch rules in
`Release.Export.TwoRunBranchGcs`, so ALU and branch steps chain in any order.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms.AddSubImm
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

/-- The label with invariant `GcsInv`. -/
@[expose] def gcsLab (pub : List Loc) (pubMem : Nat → Prop) : Lab := {pub, pubMem, inv := GcsInv}

variable [A : Facts] {er : Event → Event}

theorem addSubImm_gcs_pair (S op : Bool) (see : Int) (ks : List Nat) (pub : List Loc)
    (pubMem : Nat → Prop) {Le : Lab} (x : Fields) :
    ∀ c ∈ BtiStep.cases (execSpec S op) see ks, ∀ (real : Type) [SailReal real],
      ProgPair er (gcsLab pub pubMem) Le ((gcsLab pub pubMem).drop (resultFootprint S x))
        (c.prog real x) (c.prog real x) :=
  pair_addSubImm_cases (L := gcsLab pub pubMem) S op see ks
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => gcsInv_frames (BtiStep.see_frames see) (by decide) (by decide) h)
    (fun _ h => brInv_noBti h.1)
    (fun x _ h => gcsInv_frames (result_frames S op x)
      (fun w hw => (resultFootprint_misses_br S x w hw).1)
      (fun w hw => (resultFootprint_misses_br S x w hw).2) h) x

omit A in
theorem addSubImm_pc_pubG {pub : List Loc} {pubMem : Nat → Prop} (S : Bool) (x : Fields)
    (hpc : Loc.field ._PC ∈ pub) :
    Loc.field ._PC ∈ ((gcsLab pub pubMem).drop (resultFootprint S x)).pub := by
  simp only [Lab.drop, gcsLab, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  exact ⟨hpc, resultFootprint_misses_pc S x⟩

variable {Le : Lab} {pub : List Loc} {pubMem : Nat → Prop}
  (hf : Loc.field .FeatureImpl ∈ pub) (real : Type) [SailReal real] (x : Fields) (pc : Int)
  {s s' : State} (hs : Low (gcsLab pub pubMem) s s')
include hf hs

theorem add_decode_pairG (hstep : Add.data.Step) (hu : UserReady Add.form s)
    (hu' : UserReady Add.form s') :
    PairAt er Le ((gcsLab pub pubMem).drop (resultFootprint false x)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Add.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Add.encode x)) s s' :=
  decode_pair Add.data rfl hstep (fun s hu => BtiStep.covers _ _ _ _ s hu)
    (btiCases_ctx _ _ _ hf) real x
    (fun c hc => addSubImm_gcs_pair false false _ _ pub pubMem x c hc real) pc hu hu' hs

theorem adds_decode_pairG (hstep : Adds.data.Step) (hu : UserReady Adds.form s)
    (hu' : UserReady Adds.form s') :
    PairAt er Le ((gcsLab pub pubMem).drop (resultFootprint true x)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Adds.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Adds.encode x)) s s' :=
  decode_pair Adds.data rfl hstep (fun s hu => BtiStep.covers _ _ _ _ s hu)
    (btiCases_ctx _ _ _ hf) real x
    (fun c hc => addSubImm_gcs_pair true false _ _ pub pubMem x c hc real) pc hu hu' hs

theorem sub_decode_pairG (hstep : Sub.data.Step) (hu : UserReady Sub.form s)
    (hu' : UserReady Sub.form s') :
    PairAt er Le ((gcsLab pub pubMem).drop (resultFootprint false x)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Sub.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Sub.encode x)) s s' :=
  decode_pair Sub.data rfl hstep (fun s hu => BtiStep.covers _ _ _ _ s hu)
    (btiCases_ctx _ _ _ hf) real x
    (fun c hc => addSubImm_gcs_pair false true _ _ pub pubMem x c hc real) pc hu hu' hs

theorem subs_decode_pairG (hstep : Subs.data.Step) (hu : UserReady Subs.form s)
    (hu' : UserReady Subs.form s') :
    PairAt er Le ((gcsLab pub pubMem).drop (resultFootprint true x)) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Subs.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Subs.encode x)) s s' :=
  decode_pair Subs.data rfl hstep (fun s hu => BtiStep.covers _ _ _ _ s hu)
    (btiCases_ctx _ _ _ hf) real x
    (fun c hc => addSubImm_gcs_pair true true _ _ pub pubMem x c hc real) pc hu hu' hs

end IsaWitness.Forms.TwoRun
