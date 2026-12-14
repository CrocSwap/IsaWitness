/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Forms.Table.SeeCleanData
public import IsaWitness.Forms.Table.CensusData

/-!
# Full 785-form pure `FormData` census checks for `census_enc_v2` (D1009)

Extends `Forms.Table.CensusData` (774 `Export.data` forms) to all 785 forms in `fullData`
(`Export.data` + `missingSysData`), plus the universal `censusLocs` disjointness and
`WriteFpOKDedup` (`censusDedup`) lemmas needed to assemble `CensusFpOK` for all 785 forms.
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Table.CensusFullData
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception
open IsaWitness.Forms.Table.CensusData
open IsaWitness.Forms.Table.SeeCleanData

private theorem allForms_mem (f : Form) : f ∈ allForms := by
  have hlt : f.ctorIdx < 786 := by cases f <;> decide
  have hmap : allForms.map Form.ctorIdx = List.range 786 := by decide +kernel
  have h : f.ctorIdx ∈ allForms.map Form.ctorIdx := hmap ▸ List.mem_range.2 hlt
  obtain ⟨g, hg, heq⟩ := List.mem_map.1 h
  have : g = f := by
    have h1 := Form.ofNat_ctorIdx g
    have h2 := Form.ofNat_ctorIdx f
    rw [heq] at h1
    exact h1.symm.trans h2
  exact this ▸ hg

private theorem pairwise_of_pairwiseB {α : Type} {r : α → α → Bool} {xs : List α}
    (h : pairwiseB r xs = true) : xs.Pairwise (fun a b => r a b = true) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.2 ⟨h.1, ih h.2⟩

private noncomputable def checkMissing11 (f : Form) : Bool :=
  match missingSysData f with
  | none => true
  | some d =>
    d.raiseKinds.all (fun k => decide (k ∈ ptKinds)) &&
    d.calls.all (fun k => !decide (k ∈ ls64Kinds) || decide (f ∈ ls64Forms)) &&
    (callWrites d.calls).all (fun l => decide (l ∈ censusCallLocs)) &&
    pairwiseB disjNeB (censusWritesFpData d)

private theorem checkMissing11_all : allForms.all checkMissing11 = true := by
  decide +kernel

private def censusLocOk (l : Loc) : Bool :=
  execFrameLocs.all (fun k => LocAlg.overlap k l == false) &&
  kmcLocs.all (fun k => LocAlg.overlap k l == false) &&
  ArchFacts.translationControlLocs.all (fun k => LocAlg.overlap k l == false) &&
  (LocAlg.overlap (.field .ShouldAdvanceIT) l == false) &&
  (S3Narrow.branchReads ++ readyEqLocs).all (fun k => LocAlg.overlap k l == false)

private theorem censusLocs_ok_all : censusLocs.all censusLocOk = true := by
  decide +kernel

private def censusU : Footprint := censusLocs ++ CycleAmbient.tail ++ [.bInt .SEE]

private theorem censusU_bool : ∀ el : BitVec 2, el = 1#2 ∨ el = 2#2 →
    (S3CensusFpCore.entryFp el).Pairwise
      (fun a b => LocAlg.overlap a b = false ∧ LocAlg.overlap b a = false) ∧
    (S3CensusFpCore.entryFp el).Nodup ∧
    ∀ b ∈ censusU, b ∈ S3CensusFpCore.entryFp el ∨
      ∀ a ∈ S3CensusFpCore.entryFp el,
        (LocAlg.overlap a b = false ∧ LocAlg.overlap b a = false) := by
  intro el hel
  rcases hel with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

public section

theorem fullData_raiseKinds_partTaken (f : Form) (d : FormData f) (hd : fullData f = some d) :
    ∀ k ∈ d.raiseKinds, k ∈ ptKinds := by
  unfold fullData at hd
  split at hd
  · cases hd; exact raiseKinds_partTaken f d ‹_›
  · have h := List.all_eq_true.1 checkMissing11_all f (allForms_mem f)
    unfold checkMissing11 at h
    rw [hd] at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1

theorem fullData_ls64_calls_ok (f : Form) (d : FormData f) (hd : fullData f = some d) :
    ∀ k ∈ ls64Kinds, k ∈ d.calls → f ∈ ls64Forms := by
  unfold fullData at hd
  split at hd
  · cases hd; exact ls64_calls_ok f d ‹_›
  · have h := List.all_eq_true.1 checkMissing11_all f (allForms_mem f)
    unfold checkMissing11 at h
    rw [hd] at h
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at h
    intro k hk hmem
    exact (h.1.1.2 k hmem).resolve_left (fun hn => hn hk)

theorem fullData_callWrites_censusLocs (f : Form) (d : FormData f) (hd : fullData f = some d) :
    ∀ l ∈ callWrites d.calls, l ∈ censusCallLocs := by
  unfold fullData at hd
  split at hd
  · cases hd; exact callWrites_censusLocs f d ‹_›
  · have h := List.all_eq_true.1 checkMissing11_all f (allForms_mem f)
    unfold checkMissing11 at h
    rw [hd] at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.2

theorem fullData_censusWritesFp_disj_nodup (f : Form) (d : FormData f) (hd : fullData f = some d) :
    (censusWritesFpData d).Pairwise Exception.Disj ∧ (censusWritesFpData d).Nodup := by
  unfold fullData at hd
  split at hd
  · cases hd; exact censusWritesFp_disj_nodup f d ‹_›
  · have h := List.all_eq_true.1 checkMissing11_all f (allForms_mem f)
    unfold checkMissing11 at h
    rw [hd] at h
    simp only [Bool.and_eq_true] at h
    have hp := pairwise_of_pairwiseB h.2
    refine ⟨hp.imp (fun {_ _} hab => ?_), hp.imp (fun {_ _} hab => ?_)⟩
    · simp only [disjNeB, Bool.and_eq_true, beq_iff_eq] at hab; exact ⟨hab.1.2, hab.2⟩
    · simp only [disjNeB, Bool.and_eq_true, bne_iff_ne] at hab; exact hab.1.1

theorem censusDedup {f : Form} {w : FormWitness f}
    (h2 : ∀ l ∈ callWrites w.effects.calls, l ∈ censusCallLocs)
    (hd : (censusWritesFp w).Pairwise Exception.Disj) (hn : (censusWritesFp w).Nodup) :
    S3CensusFpCore.WriteFpOKDedup (censusWritesFp w) := by
  have hW : ∀ b ∈ censusWritesFp w, b ∈ censusU := by
    intro b hb
    simp only [censusWritesFp, censusWritesNC, List.mem_insert_iff, List.mem_append,
      censusWrites, List.mem_filter, decide_eq_true_eq] at hb
    have hc : b ∈ censusLocs ++ CycleAmbient.tail → b ∈ censusU :=
      fun h => List.mem_append_left _ h
    rcases hb with rfl | ⟨⟨_, h⟩, _⟩ | h
    · exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    · exact hc (List.mem_append_left _ h)
    · rcases List.mem_append.1 (show b ∈ s3DataLocs ++ CycleAmbient.tail from h2 b h) with h1 | h1
      · exact hc (List.mem_append_left _
          (show b ∈ s3DataLocs ++ branchLocs from List.mem_append_left _ h1))
      · exact hc (List.mem_append_right _ h1)
  intro el hel
  obtain ⟨he, hen, hx⟩ := censusU_bool el hel
  have he' : (S3CensusFpCore.entryFp el).Pairwise Exception.Disj := he.imp (fun {_ _} hab => hab)
  have hmem : ∀ b ∈ S3CensusFpCore.dedupFp el (censusWritesFp w),
      b ∈ censusU ∧ b ∉ S3CensusFpCore.entryFp el := by
    intro b hb
    simp only [S3CensusFpCore.dedupFp, List.mem_filter, decide_eq_true_eq] at hb
    exact ⟨hW b hb.1, hb.2⟩
  refine ⟨List.pairwise_append.2 ⟨he', hd.filter _,
      fun a ha b hb => ((hx b (hmem b hb).1).resolve_left (hmem b hb).2) a ha⟩,
    List.nodup_append.2 ⟨hen, hn.filter _, ?_⟩⟩
  intro a ha b hb hab
  subst hab
  exact (hmem a hb).2 ha

theorem mem_censusWritesFp_of_mem {f : Form} {w : FormWitness f} {l : Loc}
    (hw : l ∈ w.effects.writes) (hc : l ∈ censusLocs) : l ∈ censusWritesFp w := by
  unfold censusWritesFp censusWritesNC censusWrites
  simp only [List.mem_insert_iff, List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases hcall : l ∈ callWrites w.effects.calls
  · exact .inr (.inr hcall)
  · exact .inr (.inl ⟨⟨hw, hc⟩, hcall⟩)

theorem censusLocs_disj (l : Loc) (hl : l ∈ censusLocs) :
    (∀ k ∈ execFrameLocs, LocAlg.overlap k l = false) ∧
    (∀ k ∈ kmcLocs, LocAlg.overlap k l = false) ∧
    (∀ k ∈ ArchFacts.translationControlLocs, LocAlg.overlap k l = false) ∧
    LocAlg.overlap (.field .ShouldAdvanceIT) l = false ∧
    (∀ k ∈ S3Narrow.branchReads ++ readyEqLocs, LocAlg.overlap k l = false) := by
  have h := List.all_eq_true.1 censusLocs_ok_all l hl
  unfold censusLocOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem progSetsSat_of_writes_and {W1 W2 : Footprint} {p : Prog}
    (h1 : p.Writes W1) (h2 : p.Writes W2) :
    ProgSetsSat (fun _ fp => ∀ l ∈ fp, l ∈ W1 ∧ l ∈ W2) p := by
  induction h1 with
  | done => exact .done
  | setRegs hfp1 _ ih =>
    cases h2 with | setRegs hfp2 hk2 => exact .setRegs (fun l hl => ⟨hfp1 l hl, hfp2 l hl⟩) (ih hk2)
  | bump _ ih => cases h2 with | bump hk2 => exact .bump (ih hk2)
  | skip _ ih => cases h2 with | skip hk2 => exact .skip (ih hk2)
  | peek _ ih => cases h2 with | peek hk2 => exact .peek (fun v => ih v (hk2 v))
  | choose _ ih => cases h2 with | choose hk2 => exact .choose (fun v => ih v (hk2 v))
  | test _ _ iht ihe => cases h2 with | test ht2 he2 => exact .test (iht ht2) (ihe he2)
  | call _ ih => cases h2 with | call hk2 => exact .call (fun v => ih v (hk2 v))
  | raise => exact .raise

theorem progSetsSat_imp {P Q : (State → Regs → Regs) → Footprint → Prop}
    (h : ∀ g fp, P g fp → Q g fp) {p : Prog} (hp : ProgSetsSat P p) : ProgSetsSat Q p := by
  induction hp with
  | done => exact .done
  | setRegs hp _ ih => exact .setRegs (h _ _ hp) ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

theorem progSetsSat_and {P Q : (State → Regs → Regs) → Footprint → Prop} {p : Prog}
    (hp : ProgSetsSat P p) (hq : ProgSetsSat Q p) :
    ProgSetsSat (fun g fp => P g fp ∧ Q g fp) p := by
  induction hp with
  | done => exact .done
  | setRegs hp _ ih => cases hq with | setRegs hq hk => exact .setRegs ⟨hp, hq⟩ (ih hk)
  | bump _ ih => cases hq with | bump hk => exact .bump (ih hk)
  | skip _ ih => cases hq with | skip hk => exact .skip (ih hk)
  | peek _ ih => cases hq with | peek hk => exact .peek (fun v => ih v (hk v))
  | choose _ ih => cases hq with | choose hk => exact .choose (fun v => ih v (hk v))
  | test _ _ iht ihe => cases hq with | test ht he => exact .test (iht ht) (ihe he)
  | call _ ih => cases hq with | call hk => exact .call (fun v => ih v (hk v))
  | raise => exact .raise

/-- Data-only form program (`p.Writes s3DataLocs`) satisfies `CensusSet (censusWritesFp w)`. -/
theorem censusSets_of_s3DataLocs {f : Form} {w : FormWitness f} {p : Prog}
    (h1 : p.Writes w.effects.writes) (h2 : p.Writes s3DataLocs) :
    ProgSetsSat (CensusSet (censusWritesFp w)) p :=
  progSetsSat_imp
    (fun _ _ hfp =>
      ⟨fun l hl => mem_censusWritesFp_of_mem (hfp l hl).1 (List.mem_append_left _ (hfp l hl).2),
       .inl (fun l hl => (hfp l hl).2)⟩)
    (progSetsSat_of_writes_and h1 h2)

/-- Branch form program (`p.Writes censusLocs` + `BttNotReset` preservation) satisfies
`CensusSet (censusWritesFp w)`. -/
theorem censusSets_of_branch {f : Form} {w : FormWitness f} {p : Prog}
    (h1 : p.Writes w.effects.writes) (h2 : p.Writes censusLocs)
    (hBtt : ProgSetsSat (fun g _ => ∀ s r, BttNotReset r → BttNotReset (g s r)) p) :
    ProgSetsSat (CensusSet (censusWritesFp w)) p :=
  progSetsSat_imp
    (fun _ _ ⟨hfp, hb⟩ =>
      ⟨fun l hl => mem_censusWritesFp_of_mem (hfp l hl).1 (hfp l hl).2,
       .inr ⟨⟨fun k hk l hl => (censusLocs_disj l (hfp l hl).2).2.2.2.2 k hk, hb⟩,
         fun k hk l hl => (censusLocs_disj l (hfp l hl).2).1 k hk,
         fun k hk l hl => (censusLocs_disj l (hfp l hl).2).2.1 k hk,
         fun k hk l hl => (censusLocs_disj l (hfp l hl).2).2.2.1 k hk,
         fun l hl => (censusLocs_disj l (hfp l hl).2).2.2.2.1⟩⟩)
    (progSetsSat_and (progSetsSat_of_writes_and h1 h2) hBtt)

end

end IsaWitness.Forms.Table.CensusFullData
