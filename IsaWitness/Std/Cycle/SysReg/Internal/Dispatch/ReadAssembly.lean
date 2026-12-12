/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.AutoGenNI

/-!
# DISPRES W2 read assembly (D338)

The read wrapper `AArch64_SysRegRead` from W2's per-case lemmas (`Dispatch/Wrap/wrapRead_*`, recipe of surge-stageb
de5fb1fc0f), each stated with the dispatcher narrowed to the instance encoding (`ReadAG`):
* `crnK_opV` for `crn ∈ readCrns`, `op0 ∈ {2, 3}`: `(hk : crn = K) (hv : op0 = V)`;
* `rest`: `crn ∉ readCrns` (no `op0` premise);
* `op0other`: `op0 ≠ 2`, `op0 ≠ 3`.
`ReadCases W sX` bundles them as named inputs; `wrapRead_of_cases` is the case split. Instantiating the fields with
the merged case lemmas closes the read side; any case still open stays a named field.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

/-- The dispatcher at the instance encoding, as every W2 case lemma takes it. -/
abbrev ReadAG (W : Footprint) (sX : State) (op0 op1 crn crm op2 t : Int) : Prop :=
  ∀ el : BitVec 2, GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0)
    (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t)

/-- The read wrapper at one encoding. -/
abbrev ReadOK (W : Footprint) (sX : State) (op0 op1 crn crm op2 t : Int) : Prop :=
  GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t)

/-- The `CRn` values W2 splits off (the rest are one lemma). -/
abbrev readCrns : List Int := [0, 1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 14]

/-- One W2 case `crnK_opV`, in the case lemmas' own binder order. -/
abbrev ReadCase (W : Footprint) (sX : State) (k v : Int) : Prop :=
  ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → ReadAG W sX op0 op1 crn crm op2 t → crn = k → op0 = v →
    ReadOK W sX op0 op1 crn crm op2 t

/-- W2's inputs at one context: every split case, the `CRn` rest and the `op0 ∉ {2, 3}` case. -/
structure ReadCases (W : Footprint) (sX : State) : Prop where
  case : ∀ k, k ∈ readCrns → ∀ v, (v = 2 ∨ v = 3) → ReadCase W sX k v
  rest : ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → ReadAG W sX op0 op1 crn crm op2 t →
    crn ≠ 0 → crn ≠ 1 → crn ≠ 2 → crn ≠ 4 → crn ≠ 5 → crn ≠ 7 → crn ≠ 8 → crn ≠ 9 → crn ≠ 10 → crn ≠ 12 → crn ≠ 13 →
    crn ≠ 14 → ReadOK W sX op0 op1 crn crm op2 t
  op0other : ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → ReadAG W sX op0 op1 crn crm op2 t →
    op0 ≠ 2 → op0 ≠ 3 → ReadOK W sX op0 op1 crn crm op2 t

/-- The read wrapper at every encoding from W2's cases (the case split of the assembly). -/
theorem wrapRead_of_cases {W : Footprint} {sX : State} (h : ReadCases W sX) (op0 op1 crn crm op2 t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) (hAG : ReadAG W sX op0 op1 crn crm op2 t) : ReadOK W sX op0 op1 crn crm op2 t := by
  by_cases ho : op0 = 2 ∨ op0 = 3
  · by_cases hk : crn ∈ readCrns
    · exact h.case crn hk op0 ho op0 op1 crn crm op2 t ht hAG rfl rfl
    · have hn : ¬ (crn = 0 ∨ crn = 1 ∨ crn = 2 ∨ crn = 4 ∨ crn = 5 ∨ crn = 7 ∨ crn = 8 ∨ crn = 9 ∨ crn = 10 ∨
          crn = 12 ∨ crn = 13 ∨ crn = 14) := by simpa [readCrns] using hk
      exact h.rest op0 op1 crn crm op2 t ht hAG (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact h.op0other op0 op1 crn crm op2 t ht hAG (fun e => ho (Or.inl e)) (fun e => ho (Or.inr e))

/-- `ReadCases` from per-`(k, v)` facts, so an integration can supply the 24 cases one by one. -/
theorem readCases_mk {W : Footprint} {sX : State}
    (c0₂ : ReadCase W sX 0 2) (c0₃ : ReadCase W sX 0 3) (c1₂ : ReadCase W sX 1 2) (c1₃ : ReadCase W sX 1 3)
    (c2₂ : ReadCase W sX 2 2) (c2₃ : ReadCase W sX 2 3) (c4₂ : ReadCase W sX 4 2) (c4₃ : ReadCase W sX 4 3)
    (c5₂ : ReadCase W sX 5 2) (c5₃ : ReadCase W sX 5 3) (c7₂ : ReadCase W sX 7 2) (c7₃ : ReadCase W sX 7 3)
    (c8₂ : ReadCase W sX 8 2) (c8₃ : ReadCase W sX 8 3) (c9₂ : ReadCase W sX 9 2) (c9₃ : ReadCase W sX 9 3)
    (c10₂ : ReadCase W sX 10 2) (c10₃ : ReadCase W sX 10 3) (c12₂ : ReadCase W sX 12 2) (c12₃ : ReadCase W sX 12 3)
    (c13₂ : ReadCase W sX 13 2) (c13₃ : ReadCase W sX 13 3) (c14₂ : ReadCase W sX 14 2) (c14₃ : ReadCase W sX 14 3)
    (rest : ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → ReadAG W sX op0 op1 crn crm op2 t →
      crn ≠ 0 → crn ≠ 1 → crn ≠ 2 → crn ≠ 4 → crn ≠ 5 → crn ≠ 7 → crn ≠ 8 → crn ≠ 9 → crn ≠ 10 → crn ≠ 12 →
      crn ≠ 13 → crn ≠ 14 → ReadOK W sX op0 op1 crn crm op2 t)
    (op0other : ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → ReadAG W sX op0 op1 crn crm op2 t →
      op0 ≠ 2 → op0 ≠ 3 → ReadOK W sX op0 op1 crn crm op2 t) :
    ReadCases W sX := by
  refine ⟨?_, rest, op0other⟩
  intro k hk v hv
  simp only [readCrns, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl <;>
    assumption

end

end IsaWitness.Std.Cycle.Proof.SysGen
