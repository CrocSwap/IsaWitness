/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Table.CensusDataDefs
import IsaWitness.Forms.Table.CensusDataFp0
import IsaWitness.Forms.Table.CensusDataFp1
import IsaWitness.Forms.Table.CensusDataFp2
import IsaWitness.Forms.Table.CensusDataFp3

/-!
# Pure data census checks over `Forms.Export.data` (D879)

Assembles the 4 parallel slices `CensusDataFp0..3` plus `checkRkLsCall_all` to prove all four
pure data premises of `S3V2.CensusFp.census_enc_v2_of_instance` for all 774 forms in
`Forms.Export.data`.
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Table.CensusData
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception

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

private noncomputable def checkRkLsCall (f : Form) : Bool :=
  match Export.data f with
  | none => true
  | some d =>
    d.raiseKinds.all (fun k => decide (k ∈ ptKinds)) &&
    d.calls.all (fun k => !decide (k ∈ ls64Kinds) || decide (f ∈ ls64Forms)) &&
    (callWrites d.calls).all (fun l => decide (l ∈ censusCallLocs))

private theorem checkRkLsCall_all : allForms.all checkRkLsCall = true := by
  decide +kernel

private theorem checkFp_all : allForms.all checkFp = true := by
  have hlen : allForms.length ≤ 800 := by decide +kernel
  refine List.all_eq_true.2 fun f hf => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have hmem : allForms[i] ∈ (allForms.drop (200 * (i / 200))).take 200 := by
    rw [List.mem_take_iff_getElem]
    refine ⟨i % 200, ?_, ?_⟩
    · simp only [List.length_drop]; omega
    · simp only [List.getElem_drop]
      congr 1; omega
  have hall : ((allForms.drop (200 * (i / 200))).take 200).all checkFp = true := by
    match hq : i / 200 with
    | 0 => exact checkFp_slice0
    | 1 => exact checkFp_slice1
    | 2 => exact checkFp_slice2
    | 3 => exact checkFp_slice3
    | n + 4 => omega
  exact List.all_eq_true.1 hall _ hmem

public section

theorem raiseKinds_partTaken (f : Form) (d : FormData f) (hd : Export.data f = some d) :
    ∀ k ∈ d.raiseKinds, k ∈ ptKinds := by
  have h := List.all_eq_true.1 checkRkLsCall_all f (allForms_mem f)
  unfold checkRkLsCall at h
  rw [hd] at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem ls64_calls_ok (f : Form) (d : FormData f) (hd : Export.data f = some d) :
    ∀ k ∈ ls64Kinds, k ∈ d.calls → f ∈ ls64Forms := by
  have h := List.all_eq_true.1 checkRkLsCall_all f (allForms_mem f)
  unfold checkRkLsCall at h
  rw [hd] at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h
  intro k hk hmem
  exact (h.1.2 k hmem).resolve_left (fun hn => hn hk)

theorem callWrites_censusLocs (f : Form) (d : FormData f) (hd : Export.data f = some d) :
    ∀ l ∈ callWrites d.calls, l ∈ censusCallLocs := by
  have h := List.all_eq_true.1 checkRkLsCall_all f (allForms_mem f)
  unfold checkRkLsCall at h
  rw [hd] at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem censusWritesFp_disj_nodup (f : Form) (d : FormData f) (hd : Export.data f = some d) :
    (censusWritesFpData d).Pairwise Exception.Disj ∧ (censusWritesFpData d).Nodup := by
  have h := List.all_eq_true.1 checkFp_all f (allForms_mem f)
  unfold checkFp at h
  rw [hd] at h
  have hp := pairwise_of_pairwiseB h
  refine ⟨?_, ?_⟩
  · refine hp.imp (fun {_ _} hab => ?_)
    simp only [disjNeB, Bool.and_eq_true, beq_iff_eq] at hab
    exact ⟨hab.1.2, hab.2⟩
  · refine hp.imp (fun {_ _} hab => ?_)
    simp only [disjNeB, Bool.and_eq_true, bne_iff_ne] at hab
    exact hab.1.1

end

end IsaWitness.Forms.Table.CensusData
