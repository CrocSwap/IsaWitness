/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.AllForms
public import IsaWitness.Std.Cycle.Defs.Defs
public import IsaWitness.Std.Base.Inventory.Enum.Defs
public import IsaWitness.Std.Forms.System.Svc.Defs
public import IsaWitness.Std.Arch.Exception.Defs.SvcDecode
import all IsaWitness.Std.Cycle.AllForms.Defs

/-!
# An SVC word classifies as the SVC form (pipeline A40 SvcCycleLift, burn-5)

`svc_disjoint_all`: the SVC form is disjoint from every other form of the inventory (`formsDisjoint`).
`matchesForm_svc_of_word`: an SVC word (`SvcDecode.IsSvcWord`) matches the SVC form.
`classifyForm_svc`: an SVC word classifies as the SVC form.
-/

namespace IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 8192

public section

theorem svc_disjoint_all :
    allForms.all (fun f => decide (f = Forms.System.Svc.form) || formsDisjoint Forms.System.Svc.form f) = true := by
  decide

theorem matchesForm_svc_of_word {w : BitVec 32} (h : Exception.SvcDecode.IsSvcWord w = true) :
    matchesForm Forms.System.Svc.form w = true := by
  unfold Exception.SvcDecode.IsSvcWord at h
  simp only [matchesForm]
  have hm : Forms.System.Svc.form.mask = 0xffe0001f#32 := by decide
  have hv : Forms.System.Svc.form.value = 0xd4000001#32 := by decide
  have hr : Forms.System.Svc.form.reserved = [] := by decide
  rw [hm, hv, hr, h]
  rfl

private theorem find_unique {p : Form → Bool} {l : List Form} {x : Form} (hx : x ∈ l) (hp : p x = true)
    (hu : ∀ y ∈ l, p y = true → y = x) : l.find? p = some x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hy : p y = true
    · rw [List.find?_cons_of_pos hy, hu y (List.mem_cons_self) hy]
    · rw [List.find?_cons_of_neg hy]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd hp hy
      · exact ih hx' (fun z hz hpz => hu z (List.mem_cons_of_mem _ hz) hpz)

theorem classifyForm_svc {w : BitVec 32} (h : Exception.SvcDecode.IsSvcWord w = true) :
    classifyForm w = some Forms.System.Svc.form := by
  have hmatch := matchesForm_svc_of_word h
  have hall := List.all_eq_true.mp svc_disjoint_all
  unfold classifyForm
  refine find_unique (by decide) hmatch (fun f hf hmf => ?_)
  have hd := hall f hf
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
  rcases hd with e | hd
  · exact e
  · exact absurd ⟨hmatch, hmf⟩ (formsDisjoint_sound hd w)

end

end IsaWitness.Std.Cycle
