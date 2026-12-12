/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.ReadOpenInst2
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3SysRegClose
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.AutoGen

/-!
# DISPRES W2 reads on a scoped encoding set (decision 357)

`ReadCases` needs every case at every encoding. Decision 357 drops one `MRS` encoding (`PMXEVCNTR_EL0`) from the
program's scope. This module is the same assembly with the `crn = 9, op0 = 3` case taken under a scope predicate `S`
(`ReadCaseS`). It is generic in `S`; `ReadClosed357` instantiates it. The other 23 cases are the closed lemmas
`readCases_of_ctx` uses.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

/-- One W2 case `crnK_opV` on the encodings satisfying `S`. -/
abbrev ReadCaseS (S : Int → Int → Int → Int → Int → Prop) (W : Footprint) (sX : State) (k v : Int) : Prop :=
  ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → ReadAG W sX op0 op1 crn crm op2 t → crn = k → op0 = v →
    S op0 op1 crn crm op2 → ReadOK W sX op0 op1 crn crm op2 t

/-- W2's inputs with the `crn = 9, op0 = 3` case scoped by `S`. -/
structure ReadCasesS (S : Int → Int → Int → Int → Int → Prop) (W : Footprint) (sX : State) : Prop where
  case : ∀ k, k ∈ readCrns → ∀ v, (v = 2 ∨ v = 3) → ¬ (k = 9 ∧ v = 3) → ReadCase W sX k v
  c9_3 : ReadCaseS S W sX 9 3
  rest : ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → ReadAG W sX op0 op1 crn crm op2 t →
    crn ≠ 0 → crn ≠ 1 → crn ≠ 2 → crn ≠ 4 → crn ≠ 5 → crn ≠ 7 → crn ≠ 8 → crn ≠ 9 → crn ≠ 10 → crn ≠ 12 → crn ≠ 13 →
    crn ≠ 14 → ReadOK W sX op0 op1 crn crm op2 t
  op0other : ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → ReadAG W sX op0 op1 crn crm op2 t →
    op0 ≠ 2 → op0 ≠ 3 → ReadOK W sX op0 op1 crn crm op2 t

/-- The read wrapper at every encoding in `S`. -/
theorem wrapRead_of_casesS {S : Int → Int → Int → Int → Int → Prop} {W : Footprint} {sX : State} (h : ReadCasesS S W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (hAG : ReadAG W sX op0 op1 crn crm op2 t)
    (hS : S op0 op1 crn crm op2) : ReadOK W sX op0 op1 crn crm op2 t := by
  by_cases h93 : crn = 9 ∧ op0 = 3
  · exact h.c9_3 op0 op1 crn crm op2 t ht hAG h93.1 h93.2 hS
  by_cases ho : op0 = 2 ∨ op0 = 3
  · by_cases hk : crn ∈ readCrns
    · exact h.case crn hk op0 ho h93 op0 op1 crn crm op2 t ht hAG rfl rfl
    · have hn : ¬ (crn = 0 ∨ crn = 1 ∨ crn = 2 ∨ crn = 4 ∨ crn = 5 ∨ crn = 7 ∨ crn = 8 ∨ crn = 9 ∨ crn = 10 ∨
          crn = 12 ∨ crn = 13 ∨ crn = 14) := by simpa [readCrns] using hk
      exact h.rest op0 op1 crn crm op2 t ht hAG (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact h.op0other op0 op1 crn crm op2 t ht hAG (fun e => ho (Or.inl e)) (fun e => ho (Or.inr e))

/-- `ReadCasesS` from per-`(k, v)` facts. -/
theorem readCasesS_mk {S : Int → Int → Int → Int → Int → Prop} {W : Footprint} {sX : State}
    (c0₂ : ReadCase W sX 0 2)
    (c0₃ : ReadCase W sX 0 3)
    (c1₂ : ReadCase W sX 1 2)
    (c1₃ : ReadCase W sX 1 3)
    (c2₂ : ReadCase W sX 2 2)
    (c2₃ : ReadCase W sX 2 3)
    (c4₂ : ReadCase W sX 4 2)
    (c4₃ : ReadCase W sX 4 3)
    (c5₂ : ReadCase W sX 5 2)
    (c5₃ : ReadCase W sX 5 3)
    (c7₂ : ReadCase W sX 7 2)
    (c7₃ : ReadCase W sX 7 3)
    (c8₂ : ReadCase W sX 8 2)
    (c8₃ : ReadCase W sX 8 3)
    (c9₂ : ReadCase W sX 9 2)
    (c9₃ : ReadCaseS S W sX 9 3)
    (c10₂ : ReadCase W sX 10 2)
    (c10₃ : ReadCase W sX 10 3)
    (c12₂ : ReadCase W sX 12 2)
    (c12₃ : ReadCase W sX 12 3)
    (c13₂ : ReadCase W sX 13 2)
    (c13₃ : ReadCase W sX 13 3)
    (c14₂ : ReadCase W sX 14 2)
    (c14₃ : ReadCase W sX 14 3)
    (rest : ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → ReadAG W sX op0 op1 crn crm op2 t →
      crn ≠ 0 → crn ≠ 1 → crn ≠ 2 → crn ≠ 4 → crn ≠ 5 → crn ≠ 7 → crn ≠ 8 → crn ≠ 9 → crn ≠ 10 → crn ≠ 12 →
      crn ≠ 13 → crn ≠ 14 → ReadOK W sX op0 op1 crn crm op2 t)
    (op0other : ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → ReadAG W sX op0 op1 crn crm op2 t →
      op0 ≠ 2 → op0 ≠ 3 → ReadOK W sX op0 op1 crn crm op2 t) :
    ReadCasesS S W sX := by
  refine ⟨?_, c9₃, rest, op0other⟩
  intro k hk v hv hn
  simp only [readCrns, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl <;>
    first | assumption | exact absurd ⟨rfl, rfl⟩ hn

/-- `ReadCasesS` at a context: the closed lemmas and the scoped `crn = 9, op0 = 3` case. -/
theorem readCasesS_of_ctx {S : Int → Int → Int → Int → Int → Prop} {W : Footprint} {sX : State} (ctx : SysRegCtx W sX)
    (hD : TdccOnAt W sX) (c9 : ReadCaseS S W sX 9 3) : ReadCasesS S W sX :=
  readCasesS_mk
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn0_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm hD op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn0_op3_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn1_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn1_op3 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn2_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn2_op3_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn4_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn4_op3 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn5_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn5_op3_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn7_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn7_op3_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn8_op2_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn8_op3_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn9_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    c9
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn10_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn10_op3_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn12_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn12_op3_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn13_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn13_op3 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn14_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (readCase_crn14_op3 ctx)
    (fun op0 op1 crn crm op2 t ht hAG c0 c1 c2 c4 c5 c7 c8 c9 c10 c12 c13 c14 => wrapRead_rest ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG c0 c1 c2 c4 c5 c7 c8 c9 c10 c12 c13 c14)
    (fun op0 op1 crn crm op2 t ht hAG c2 c3 => wrapRead_op0other ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG c2 c3)

end

end IsaWitness.Std.Cycle.Proof.SysGen

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- `ReadCaseOK` on the encodings satisfying `S` (the scope premise after `NotImpDefEnc`, before the dispatcher). -/
abbrev ReadCaseOKS (S : Int → Int → Int → Int → Int → Prop) : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, DispPt W sX → SysGen.SysRegCtx W sX →
    ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → EncRange op0 op1 crn crm op2 → NotImpDefEnc op0 crn →
      S op0 op1 crn crm op2 →
      (∀ el : BitVec 2, SysGen.GT W sX (AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0) (integer_subrange op1 2 0)
        (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t)) →
      SysGT W sX (AArch64_SysRegRead op0 op1 crn crm op2 t)

/-- The scoped `crn = 9, op0 = 3` case at every strong context. -/
abbrev ReadOpenSPt (S : Int → Int → Int → Int → Int → Prop) : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, DispPt W sX → SysGen.ReadCaseS S W sX 9 3

theorem readCaseOKS_of_open {S : Int → Int → Int → Int → Int → Prop} (h : ReadOpenSPt S) : ReadCaseOKS S :=
  fun P ctx op0 op1 crn crm op2 t ht _ _ hS hAG =>
    SysGen.wrapRead_of_casesS (SysGen.readCasesS_of_ctx ctx (tdccOnAt_of_atom P.gap P.tdcc) (h P))
      op0 op1 crn crm op2 t ht hAG hS

/-- Any scope is implied by the unscoped fact. -/
theorem readCaseOKS_of_readCaseOK {S : Int → Int → Int → Int → Int → Prop} (h : ReadCaseOK) : ReadCaseOKS S :=
  fun P ctx op0 op1 crn crm op2 t ht hr hni _ hAG => h P ctx op0 op1 crn crm op2 t ht hr hni hAG

end

end IsaWitness.Std.Cycle.Proof
