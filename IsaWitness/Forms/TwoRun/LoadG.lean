/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.Load
public import IsaWitness.Forms.TwoRun.AddSubImmG

/-!
# `Forms.TwoRun.LoadG`: the unsigned-offset GPR loads under `GcsInv` (D1634)

`loadU_decode_pairG`: `loadU_decode_pair` over `gcsLab` (invariant `GcsInv`), so load steps chain
with the branch and ALU steps under one invariant. The premises are those of `loadU_decode_pair`
(`MemReadPair`, the stack-alignment exception, `UndefPair`), at `gcsLab`.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface LdstKit Regime BtiStep Mem Forms.AddSubShift
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

variable [A : Facts] {er : Event → Event}

/-- `loadU_decode_pair` with invariant `GcsInv` (shared with the branch and ALU rules). -/
theorem loadU_decode_pairG {f : Form} (d : FormData f) (hl : d.lawful = false) (hstep : d.Step)
    (E : BtiStep.ExecSpec d.Fields) (see : Int) (ks : List Nat)
    (hc : d.cases = BtiStep.cases E see ks) (Rn Rt : d.Fields → BitVec 5)
    (hE : ∀ x, ∃ a b c o, E.prog x = loadUProg a b c (Rn x) (Rt x) o)
    {pub : List Loc} {pubMem : Nat → Prop} (hf : Loc.field .FeatureImpl ∈ pub)
    (hsys : ∀ l ∈ sysReads, l ∈ pub)
    (hread : MemReadPair er (gcsLab pub pubMem))
    (hexc : PairM er (gcsLab pub pubMem) (gcsLab pub pubMem) (gcsLab pub pubMem) Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : UndefPair er (gcsLab pub pubMem))
    (real : Type) [SailReal real] (x : d.Fields)
    (hRn : ∀ hn : (Rn x).toNat < 31, Loc.gpr ⟨(Rn x).toNat, hn⟩ ∈ pub)
    (pc : Int) {s s' : State} (hu : UserReady f s) (hu' : UserReady f s')
    (hs : Low (gcsLab pub pubMem) s s') :
    PairAt er (gcsLab pub pubMem) ((gcsLab pub pubMem).drop (xFp (Rt x))) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  refine decode_pair d hl hstep (fun s hu => hc ▸ BtiStep.covers f E see ks s hu)
    (hc ▸ btiCases_ctx E see ks hf) real x ?_ pc hu hu' hs
  rw [hc]
  intro c hcm
  refine pair_btiCases (er := er) (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := (gcsLab pub pubMem).drop (xFp (Rt x))) E see ks
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => gcsInv_frames (BtiStep.see_frames see) (by decide) (by decide) h)
    (fun _ h => brInv_noBti h.1) x ?_
    c hcm real
  obtain ⟨a, b, c, o, e⟩ := hE x
  rw [e]
  exact pair_loadU a b c (Rn x) (Rt x) o hsys (rd64_low hRn)
    (fun v _ h => gcsInv_frames (x_frames _ v) (xFp_misses (fun i e => by cases e))
      (xFp_misses (fun i e => by cases e)) h)
    (fun _ h => gcsInv_frames spe_frames (by decide) (by decide) h)
    hread hexc hundef

omit A in
/-- The program counter stays public across a GPR load (`GcsInv` label). -/
theorem pc_pub_xFpG {pub : List Loc} {pubMem : Nat → Prop} (hpc : Loc.field ._PC ∈ pub)
    (Rt : BitVec 5) : Loc.field ._PC ∈ ((gcsLab pub pubMem).drop (xFp Rt)).pub := by
  simp only [Lab.drop, gcsLab, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  exact ⟨hpc, xFp_misses (fun i e => by cases e)⟩

end IsaWitness.Forms.TwoRun
