/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Boundary
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Proof.AllForms

@[expose] public noncomputable section

/-! # User Lane L1: `SvcClassify` (D1040, v10 `Cycle.SvcClassify`) -/

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Cycle.Proof.AllForms

namespace IsaWitness.Cycle.Proof.User
set_option autoImplicit false
set_option maxRecDepth 8192

theorem svc_disjoint_all :
    allForms.all (fun f =>
      decide (f = Form.svc_aarch64_instrs_system_exceptions_runtime_svc) ||
      formsDisjoint Form.svc_aarch64_instrs_system_exceptions_runtime_svc f) = true := by
  decide

theorem matchesForm_svc_of_word {w : BitVec 32} (h : IsSvcWord w = true) :
    matchesForm Form.svc_aarch64_instrs_system_exceptions_runtime_svc w = true := by
  unfold IsSvcWord at h
  simp only [matchesForm]
  have hm : Form.svc_aarch64_instrs_system_exceptions_runtime_svc.mask = 0xffe0001f#32 := by decide
  have hv : Form.svc_aarch64_instrs_system_exceptions_runtime_svc.value = 0xd4000001#32 := by decide
  have hr : Form.svc_aarch64_instrs_system_exceptions_runtime_svc.reserved = [] := by decide
  rw [hm, hv, hr, h]
  rfl

private theorem find_unique {p : Form → Bool} {l : List Form} {x : Form}
    (hx : x ∈ l) (hp : p x = true)
    (hu : ∀ y ∈ l, p y = true → y = x) : l.find? p = some x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hy : p y = true
    · rw [List.find?_cons_of_pos hy, hu y List.mem_cons_self hy]
    · rw [List.find?_cons_of_neg hy]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd hp hy
      · exact ih hx' (fun z hz hpz => hu z (List.mem_cons_of_mem _ hz) hpz)

theorem classifyForm_svc {w : BitVec 32} (h : IsSvcWord w = true) :
    classifyForm w = some Form.svc_aarch64_instrs_system_exceptions_runtime_svc := by
  have hmatch := matchesForm_svc_of_word h
  have hall := List.all_eq_true.mp svc_disjoint_all
  unfold classifyForm
  refine find_unique (by decide) hmatch (fun f hf hmf => ?_)
  have hd := hall f hf
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
  rcases hd with e | hd
  · exact e
  · exact absurd ⟨hmatch, hmf⟩ (formsDisjoint_sound hd w)

theorem classify_form {inv : InventoryWitnesses} {w : BitVec 32} {d : DecodedForm inv}
    (hd : classify inv w = some d) : classifyForm w = some d.form := by
  unfold classify at hd
  split at hd
  · simp at hd
  · rename_i f hf
    split at hd
    · simp at hd
    · split at hd
      · cases hd; exact hf
      · simp at hd

theorem classifyAbove_form {inv : InventoryWitnesses} {w : BitVec 32} {see : Int}
    {d : DecodedForm inv} (hd : classifyAbove inv see w = some d) :
    classifyFormAbove see w = some d.form := by
  unfold classifyAbove at hd
  split at hd
  · simp at hd
  · rename_i f hf
    split at hd
    · simp at hd
    · split at hd
      · cases hd; exact hf
      · simp at hd

theorem classifyFormAbove_svc {see : Int} {w : BitVec 32} (hsvc : IsSvcWord w = true)
    {f : Form} (hf : classifyFormAbove see w = some f) :
    f = Form.svc_aarch64_instrs_system_exceptions_runtime_svc := by
  unfold classifyFormAbove at hf
  have hp := List.find?_some hf
  have hm := List.mem_of_find?_eq_some hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  have hd := List.all_eq_true.mp svc_disjoint_all f hm
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
  rcases hd with e | hd
  · exact e
  · exact absurd ⟨matchesForm_svc_of_word hsvc, hp.2⟩ (formsDisjoint_sound hd w)

end IsaWitness.Cycle.Proof.User
