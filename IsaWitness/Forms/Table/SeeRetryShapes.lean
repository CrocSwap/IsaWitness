/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Forms.Table.SeeCleanRaisers
public import IsaWitness.Forms.Table.SeeCleanData
public import IsaWitness.Forms.Table.Calls
import IsaWitness.Forms.System.Missing11Valid
public import IsaWitness.Forms.Kit.Raises.Table

/-!
# Per-form SEE-raise shapes for all 14 `SeeRetry.seeRaiserForms` in `fullData` (D1009)

For every case program `c.prog real x` of each of the 14 SEE-raising forms, proves
`ProgSeeShape f.seeIndex (raiserWordCond f (d.encode x)) (c.prog real x)`:
either the program is `ProgNoSee`, or it is `BtiStep.decodePrefix f.seeIndex ks (.raise e)`
with `raiserWordCond f (d.encode x)` holding.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace IsaWitness.Forms.Table.SeeRetryShapes
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Table.SeeCleanData
open IsaWitness.Forms.Table.SeeCleanRaisers
open IsaWitness.Forms.Impl

attribute [local irreducible] IsaWitness.Forms.Kit.Raises.Fp.Safety.SafeRaises

@[expose] public section

/-- The 14 SEE-raising forms (identical to `SeeRetry.seeRaiserForms`). -/
def seeRaiserForms14 : List Form :=
  [.autia_aarch64_instrs_integer_pac_autia_hint,
   .autib_aarch64_instrs_integer_pac_autib_hint,
   .hint_aarch64_instrs_system_hints,
   .fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd,
   .fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd,
   .msr_imm_aarch64_instrs_system_register_cpsr,
   .pacia_aarch64_instrs_integer_pac_pacia_hint,
   .pacib_aarch64_instrs_integer_pac_pacib_hint,
   .rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical,
   .scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd,
   .ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd,
   .sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd,
   .uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd,
   .sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd]

/-- The 7 `HINT` words that raise `Error_See`. -/
def hintSeeWords : List (BitVec 32) :=
  [0xD50320FF#32, 0xD503211F#32, 0xD503215F#32, 0xD503231F#32,
   0xD503233F#32, 0xD503235F#32, 0xD503237F#32]

/-- Word-level condition guaranteed whenever a raiser form `f` executes its `Error_See` raise. -/
def raiserWordCond (f : Form) (w : BitVec 32) : Prop :=
  match f with
  | .autia_aarch64_instrs_integer_pac_autia_hint => w = 0xD50321BF#32
  | .autib_aarch64_instrs_integer_pac_autib_hint => w = 0xD50321FF#32
  | .pacia_aarch64_instrs_integer_pac_pacia_hint => w = 0xD503213F#32
  | .pacib_aarch64_instrs_integer_pac_pacib_hint => w = 0xD503217F#32
  | .hint_aarch64_instrs_system_hints => w ∈ hintSeeWords
  | .msr_imm_aarch64_instrs_system_register_cpsr =>
      ∃ (crm : BitVec 4) (op2 : BitVec 3), (op2 = 0#3 ∨ op2 = 1#3 ∨ op2 = 2#3) ∧
        w = (0xD500401F#32 ||| (crm.zeroExtend 32 <<< 8) ||| (op2.zeroExtend 32 <<< 5))
  | .fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd =>
      w &&& 0xBFF8FC00#32 = 0x0F00FC00#32
  | .fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd =>
      w &&& 0xBFF8FC00#32 = 0x2F00FC00#32
  | .rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical =>
      w &&& 0xBFF8FC00#32 = 0x0F008C00#32
  | .scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd => False
  | .ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd => False
  | .sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd =>
      w &&& 0xBFF8FC00#32 = 0x0F009C00#32
  | .uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd =>
      w &&& 0xBFF8FC00#32 = 0x2F009C00#32
  | .sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd =>
      w &&& 0xBFF8FC00#32 = 0x2F008C00#32
  | _ => False

/-- A program either raises no `Error_See`, or is `decodePrefix see ks (.raise e)` with `wCond`. -/
def ProgSeeShape (see : Int) (wCond : Prop) (p : Prog) : Prop :=
  ProgNoSee p ∨ ∃ (ks : List Nat) (e : State → exception),
    p = IsaWitness.Std.BtiStep.decodePrefix see ks (.raise e) ∧ wCond

end

private theorem see_not_mem_seeFreeKinds : RaiseKind.see ∉ seeFreeKinds := by decide

private theorem noSee_of_raises_calls {ks : List RaiseKind} {cs : List CallKind}
    (hks : RaiseKind.see ∉ ks) (hcs : CallKind.query ∉ cs)
    {p : Prog} (h : p.Raises ks) (hC : p.Calls cs) : ProgNoSee p := by
  induction h with
  | done => exact .done
  | setRegs _ ih => cases hC with | setRegs h => exact .setRegs (ih h)
  | bump _ ih => cases hC with | bump h => exact .bump (ih h)
  | skip _ ih => cases hC with | skip h => exact .skip (ih h)
  | peek _ ih => cases hC with | peek h => exact .peek fun v => ih v (h v)
  | choose _ ih => cases hC with | choose h => exact .choose fun v => ih v (h v)
  | test _ _ iht ihe => cases hC with | test h1 h2 => exact .test (iht h1) (ihe h2)
  | call _ ih =>
    cases hC with
    | call hk h => exact .call (fun s hq => hcs (hq ▸ hk s)) fun v => ih v (h v)
  | @raise e hr =>
    refine .raise fun s => ?_
    have h1 := hr s
    cases hE : e s <;> rw [hE] at h1 <;> first | rfl | exact absurd h1 hks

private theorem noSee_bumps (ks : List Nat) {p : Prog} (h : ProgNoSee p) :
    ProgNoSee (IsaWitness.Std.BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact h
  | cons _ _ ih => exact .bump ih

private theorem noSee_decodePrefix {see : Int} {ks : List Nat} {p : Prog} (h : ProgNoSee p) :
    ProgNoSee (IsaWitness.Std.BtiStep.decodePrefix see ks p) :=
  .setRegs (noSee_bumps ks h)

private theorem calls_bumps_inv {cs : List CallKind} (ks : List Nat) {p : Prog}
    (h : (IsaWitness.Std.BtiStep.bumps ks p).Calls cs) : p.Calls cs := by
  induction ks with
  | nil => exact h
  | cons _ _ ih => cases h with | bump h => exact ih h

private theorem calls_decodePrefix_inv {cs : List CallKind} {see : Int} {ks : List Nat} {p : Prog}
    (h : (IsaWitness.Std.BtiStep.decodePrefix see ks p).Calls cs) : p.Calls cs := by
  cases h with | setRegs h => exact calls_bumps_inv ks h

private theorem shape_of_noSee {see : Int} {ks : List Nat} {wCond : Prop} {cs : List CallKind}
    (hq : CallKind.query ∉ cs) {p : Prog}
    (hr : p.Raises seeFreeKinds) (hc : p.Calls cs) :
    ProgSeeShape see wCond (IsaWitness.Std.BtiStep.decodePrefix see ks p) :=
  Or.inl (noSee_decodePrefix (noSee_of_raises_calls see_not_mem_seeFreeKinds hq hr hc))

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := BitVec.eq_zero_or_eq_one x

private theorem bv3_cases (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
  rcases x with ⟨⟨v, hv⟩⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  | _ + 8, h => exfalso; omega

private theorem bv4_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  rcases x with ⟨⟨v, hv⟩⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | 8, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl))))))))
  | 9, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl rfl)))))))))
  | 10, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl rfl))))))))))
  | 11, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  | 12, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  | 13, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
  | 14, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
  | 15, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))))
  | _ + 16, h => exfalso; omega

local macro "cube_tac" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ofFin, BitVec.getLsbD_append]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ =>
    simp (config := {decide := true})
  | _ + 32, h => exfalso; omega))

/-! ## Group 1: System (6 forms) -/

private theorem sh_Autia :
    ∀ c ∈ Forms.System.Autia.data.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      ProgSeeShape Forms.System.Autia.form.seeIndex
        (raiserWordCond Forms.System.Autia.form (Forms.System.Autia.data.encode x))
        (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.System.Autia.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.System.Autia.data.calls := by decide
  revert hC
  simp only [Forms.System.Autia.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    unfold Forms.System.Autia.body Forms.System.PacHint.body at hC ⊢
    split
    · rename_i hsel
      refine Or.inr ⟨_, _, rfl, ?_⟩
      obtain ⟨link, second⟩ := x
      change Forms.System.Autia.encode ⟨link, second⟩ = 0xD50321BF#32
      rcases bv1_cases link with rfl | rfl <;> rcases bv1_cases second with rfl | rfl <;>
        first | exact absurd hsel (by decide) | decide
    · simp only [*] at hC
      exact shape_of_noSee hq (by rk_walk) hC

private theorem sh_Autib :
    ∀ c ∈ Forms.System.Autib.data.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      ProgSeeShape Forms.System.Autib.form.seeIndex
        (raiserWordCond Forms.System.Autib.form (Forms.System.Autib.data.encode x))
        (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.System.Autib.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.System.Autib.data.calls := by decide
  revert hC
  simp only [Forms.System.Autib.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    unfold Forms.System.Autib.body Forms.System.PacHint.body at hC ⊢
    split
    · rename_i hsel
      refine Or.inr ⟨_, _, rfl, ?_⟩
      obtain ⟨link, second⟩ := x
      change Forms.System.Autib.encode ⟨link, second⟩ = 0xD50321FF#32
      rcases bv1_cases link with rfl | rfl <;> rcases bv1_cases second with rfl | rfl <;>
        first | exact absurd hsel (by decide) | decide
    · simp only [*] at hC
      exact shape_of_noSee hq (by rk_walk) hC

private theorem sh_PaciaHint :
    ∀ c ∈ Forms.System.PaciaHint.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgSeeShape Forms.System.PaciaHint.form.seeIndex
          (raiserWordCond Forms.System.PaciaHint.form (Forms.System.PaciaHint.data.encode x))
          (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.System.PaciaHint.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.System.PaciaHint.data.calls := by decide
  revert hC
  simp only [Forms.System.PaciaHint.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    unfold Forms.System.PaciaHint.program Forms.System.PacAddHint.program Option.elim at hC ⊢
    split
    · simp only [*] at hC
      exact shape_of_noSee hq (by rk_walk) hC
    · rename_i hsel
      refine Or.inr ⟨_, _, rfl, ?_⟩
      obtain ⟨link, second⟩ := x
      change Forms.System.PaciaHint.encode ⟨link, second⟩ = 0xD503213F#32
      rcases bv1_cases link with rfl | rfl <;> rcases bv1_cases second with rfl | rfl <;>
        first | exact absurd hsel (by decide) | decide

private theorem sh_PacibHint :
    ∀ c ∈ Forms.System.PacibHint.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgSeeShape Forms.System.PacibHint.form.seeIndex
          (raiserWordCond Forms.System.PacibHint.form (Forms.System.PacibHint.data.encode x))
          (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.System.PacibHint.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.System.PacibHint.data.calls := by decide
  revert hC
  simp only [Forms.System.PacibHint.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    unfold Forms.System.PacibHint.program Forms.System.PacAddHint.program Option.elim at hC ⊢
    split
    · simp only [*] at hC
      exact shape_of_noSee hq (by rk_walk) hC
    · rename_i hsel
      refine Or.inr ⟨_, _, rfl, ?_⟩
      obtain ⟨link, second⟩ := x
      change Forms.System.PacibHint.encode ⟨link, second⟩ = 0xD503217F#32
      rcases bv1_cases link with rfl | rfl <;> rcases bv1_cases second with rfl | rfl <;>
        first | exact absurd hsel (by decide) | decide

private theorem sh_Hint :
    ∀ c ∈ Forms.System.Hint.data.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      ProgSeeShape Forms.System.Hint.form.seeIndex
        (raiserWordCond Forms.System.Hint.form (Forms.System.Hint.data.encode x))
        (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.System.Hint.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.System.Hint.data.calls := by decide
  revert hC
  simp only [Forms.System.Hint.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    unfold Forms.System.Hint.body at hC ⊢
    cases hkind : Forms.System.Hint.kind x.CRm x.op2 with
    | nop => simp only [hkind] at hC ⊢; exact shape_of_noSee hq (by rk_walk) hC
    | call op => simp only [hkind] at hC ⊢; exact shape_of_noSee hq (by rk_walk) hC
    | feat f => simp only [hkind] at hC ⊢; exact shape_of_noSee hq (by rk_walk) hC
    | see n =>
      simp only [hkind] at hC ⊢
      refine Or.inr ⟨_, _, rfl, ?_⟩
      change Forms.System.Hint.raw x.CRm x.op2 ∈ hintSeeWords
      revert hkind
      rcases x with ⟨crm, op2, -⟩
      intro hkind
      rcases bv4_cases crm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases bv3_cases op2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (cases hkind; done) | (dsimp only; decide)
    | unalloc => simp only [hkind] at hC ⊢; exact shape_of_noSee hq (by rk_walk) hC

private theorem sh_MsrImmediate :
    ∀ c ∈ IsaWitness.Forms.System.Missing11.MsrImmediate.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgSeeShape IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex
          (raiserWordCond IsaWitness.Forms.System.Missing11.MsrImmediate.form
            (IsaWitness.Forms.System.Missing11.MsrImmediate.data.encode x))
          (c.prog real x) := by
  intro c hc real _ _ x
  have hC := IsaWitness.Forms.System.Missing11.MsrImmediate.structural_ok.calls_ok c hc real x
  have hq : CallKind.query ∉ IsaWitness.Forms.System.Missing11.MsrImmediate.data.calls := by decide
  revert hC
  simp only [IsaWitness.Forms.System.Missing11.MsrImmediate.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    unfold IsaWitness.Forms.System.Missing11.MsrImmediate.body at hC ⊢
    split
    · rename_i hrt
      refine Or.inr ⟨_, _, rfl, ?_⟩
      have hcond : x.val.op1 = 0#3 ∧ (x.val.op2 = 0#3 ∨ x.val.op2 = 1#3 ∨ x.val.op2 = 2#3) := by
        unfold IsaWitness.Forms.System.Missing11.MsrImmediate.routingError at hrt
        split at hrt
        · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1, Or.inl h.2⟩
        · split at hrt
          · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
            exact ⟨h.1, Or.inr (Or.inl h.2)⟩
          · split at hrt
            · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact ⟨h.1, Or.inr (Or.inr h.2)⟩
            · cases hrt
      refine ⟨x.val.crm, x.val.op2, hcond.2, ?_⟩
      change IsaWitness.Forms.System.Missing11.MsrImmediate.encode x = _
      unfold IsaWitness.Forms.System.Missing11.MsrImmediate.encode
        IsaWitness.Forms.System.Missing11.MsrImmediate.rawEncode
      rw [hcond.1]
      cube_tac
    · simp only [*] at hC
      exact shape_of_noSee hq (by
        unfold IsaWitness.Forms.System.Missing11.MsrImmediate.complete
          IsaWitness.Forms.System.Missing11.MsrImmediate.continuation
          IsaWitness.Forms.System.Missing11.MsrImmediate.selected
          IsaWitness.Forms.System.Missing11.MsrImmediate.featureGate
          IsaWitness.Forms.System.Missing11.MsrImmediate.daif
          IsaWitness.Forms.System.Missing11.MsrImmediate.daifTrap
          IsaWitness.Forms.System.Missing11.MsrImmediate.trapThen
          IsaWitness.Forms.System.Missing11.MsrImmediate.writePState
          IsaWitness.Forms.System.Missing11.undefinedExit
        rk_walk) hC

/-! ## Group 2: VectorArithmetic (4 forms) -/

private theorem sh_Rshrn :
    ∀ c ∈ Forms.VectorArithmetic.Rshrn.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgSeeShape Forms.VectorArithmetic.Rshrn.form.seeIndex
          (raiserWordCond Forms.VectorArithmetic.Rshrn.form
            (Forms.VectorArithmetic.Rshrn.data.encode x))
          (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.VectorArithmetic.Rshrn.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.VectorArithmetic.Rshrn.data.calls := by decide
  revert hC
  simp only [Forms.VectorArithmetic.Rshrn.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    unfold Forms.VectorArithmetic.Rshrn.body at hC ⊢
    split
    · rename_i hi
      refine Or.inr ⟨_, _, rfl, ?_⟩
      try simp only [beq_iff_eq] at hi
      change Forms.VectorArithmetic.Rshrn.encode x &&& 0xBFF8FC00#32 = 0x0F008C00#32
      simp only [Forms.VectorArithmetic.Rshrn.encode, hi]; cube_tac
    · simp only [*, ↓reduceIte] at hC
      exact shape_of_noSee hq (by rk_walk) hC

private theorem sh_SqrshrnVector :
    ∀ c ∈ Forms.VectorArithmetic.SqrshrnVector.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgSeeShape Forms.VectorArithmetic.SqrshrnVector.form.seeIndex
          (raiserWordCond Forms.VectorArithmetic.SqrshrnVector.form
            (Forms.VectorArithmetic.SqrshrnVector.data.encode x))
          (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.VectorArithmetic.SqrshrnVector.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.VectorArithmetic.SqrshrnVector.data.calls := by decide
  revert hC
  simp only [Forms.VectorArithmetic.SqrshrnVector.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    unfold Forms.VectorArithmetic.SqrshrnVector.body at hC ⊢
    split
    · rename_i hi
      refine Or.inr ⟨_, _, rfl, ?_⟩
      try simp only [beq_iff_eq] at hi
      change Forms.VectorArithmetic.SqrshrnVector.encode x &&& 0xBFF8FC00#32 = 0x0F009C00#32
      simp only [Forms.VectorArithmetic.SqrshrnVector.encode, hi]; cube_tac
    · simp only [*, ↓reduceIte] at hC
      exact shape_of_noSee hq (by rk_walk) hC

private theorem sh_UqrshrnVector :
    ∀ c ∈ Forms.VectorArithmetic.UqrshrnVector.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgSeeShape Forms.VectorArithmetic.UqrshrnVector.form.seeIndex
          (raiserWordCond Forms.VectorArithmetic.UqrshrnVector.form
            (Forms.VectorArithmetic.UqrshrnVector.data.encode x))
          (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.VectorArithmetic.UqrshrnVector.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.VectorArithmetic.UqrshrnVector.data.calls := by decide
  revert hC
  simp only [Forms.VectorArithmetic.UqrshrnVector.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    unfold Forms.VectorArithmetic.UqrshrnVector.body at hC ⊢
    split
    · rename_i hi
      refine Or.inr ⟨_, _, rfl, ?_⟩
      try simp only [beq_iff_eq] at hi
      change Forms.VectorArithmetic.UqrshrnVector.encode x &&& 0xBFF8FC00#32 = 0x2F009C00#32
      simp only [Forms.VectorArithmetic.UqrshrnVector.encode, hi]; cube_tac
    · simp only [*, ↓reduceIte] at hC
      exact shape_of_noSee hq (by rk_walk) hC

private theorem sh_SqrshrunVector :
    ∀ c ∈ Forms.VectorArithmetic.SqrshrunVector.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgSeeShape Forms.VectorArithmetic.SqrshrunVector.form.seeIndex
          (raiserWordCond Forms.VectorArithmetic.SqrshrunVector.form
            (Forms.VectorArithmetic.SqrshrunVector.data.encode x))
          (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.VectorArithmetic.SqrshrunVector.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.VectorArithmetic.SqrshrunVector.data.calls := by decide
  revert hC
  simp only [Forms.VectorArithmetic.SqrshrunVector.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Impl.EodCases.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    unfold Forms.VectorArithmetic.SqrshrunVector.body at hC ⊢
    split
    · rename_i hi
      refine Or.inr ⟨_, _, rfl, ?_⟩
      try simp only [beq_iff_eq] at hi
      change Forms.VectorArithmetic.SqrshrunVector.encode x &&& 0xBFF8FC00#32 = 0x2F008C00#32
      simp only [Forms.VectorArithmetic.SqrshrunVector.encode, hi]; cube_tac
    · simp only [*, ↓reduceIte] at hC
      exact shape_of_noSee hq (by rk_walk) hC

/-! ## Group 3: ScalarFP (4 vector forms) -/

private theorem ofLawful_eq {F : Type} (ctx : List Atom)
    (f : (real : Type) → [SailReal real] → [SailReal.Laws real] → F → Prog)
    (real : Type) [SailReal real] [hL : SailReal.Laws real] (x : F) :
    (Case.ofLawful ctx f Prog.done).prog real x = f real x := by
  unfold Case.ofLawful; dsimp only; split
  · rfl
  · rename_i hne; exact absurd hL hne

private theorem sh_FcvtzsVector :
    ∀ c ∈ Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgSeeShape Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.form.seeIndex
          (raiserWordCond Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.form
            (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.encode x))
          (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    unfold Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.body at hC ⊢
    unfold Case.ofLawful at hC ⊢
    dsimp only at hC ⊢
    simp only [‹SailReal.Laws real›, ↓reduceDIte] at hC ⊢
    unfold Forms.ScalarFP.SimdScaledToFixed.converted at hC ⊢
    split
    · rename_i hi
      refine Or.inr ⟨_, _, rfl, ?_⟩
      simp only [Bool.true_and, beq_iff_eq] at hi
      change Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode x &&& 0xBFF8FC00#32 =
        0x0F00FC00#32
      simp only [Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode, hi]; cube_tac
    · simp only [*] at hC
      exact shape_of_noSee hq (by rk_walk) hC

private theorem sh_FcvtzuVector :
    ∀ c ∈ Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgSeeShape Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.form.seeIndex
          (raiserWordCond Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.form
            (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.encode x))
          (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    unfold Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.body at hC ⊢
    unfold Case.ofLawful at hC ⊢
    dsimp only at hC ⊢
    simp only [‹SailReal.Laws real›, ↓reduceDIte] at hC ⊢
    unfold Forms.ScalarFP.SimdScaledToFixed.converted at hC ⊢
    split
    · rename_i hi
      refine Or.inr ⟨_, _, rfl, ?_⟩
      simp only [Bool.true_and, beq_iff_eq] at hi
      change Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode x &&& 0xBFF8FC00#32 =
        0x2F00FC00#32
      simp only [Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode, hi]; cube_tac
    · simp only [*] at hC
      exact shape_of_noSee hq (by rk_walk) hC

private theorem sh_ScvtfVector :
    ∀ c ∈ Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgSeeShape Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.form.seeIndex
          (raiserWordCond Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.form
            (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.encode x))
          (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    unfold Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.body at hC ⊢
    unfold Case.ofLawful at hC ⊢
    dsimp only at hC ⊢
    simp only [‹SailReal.Laws real›, ↓reduceDIte] at hC ⊢
    unfold Forms.ScalarFP.SimdScaledFromFixed.converted at hC ⊢
    split
    · rename_i hi
      simp only [Bool.true_and, beq_iff_eq] at hi
      exfalso
      apply x.property
      simp only [Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.Raw.encode, hi]; cube_tac
    · simp only [*] at hC
      exact shape_of_noSee hq (by rk_walk) hC

private theorem sh_UcvtfVector :
    ∀ c ∈ Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgSeeShape Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.form.seeIndex
          (raiserWordCond Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.form
            (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.encode x))
          (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    unfold Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.body at hC ⊢
    unfold Case.ofLawful at hC ⊢
    dsimp only at hC ⊢
    simp only [‹SailReal.Laws real›, ↓reduceDIte] at hC ⊢
    unfold Forms.ScalarFP.SimdScaledFromFixed.converted at hC ⊢
    split
    · rename_i hi
      simp only [Bool.true_and, beq_iff_eq] at hi
      exfalso
      apply x.property
      simp only [Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.Raw.encode, hi]; cube_tac
    · simp only [*] at hC
      exact shape_of_noSee hq (by rk_walk) hC

private theorem noSee_FcvtzsScalar :
    ∀ c ∈ Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgNoSee (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply noSee_decodePrefix
    unfold Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.body at hC ⊢
    unfold Case.ofLawful at hC ⊢
    dsimp only at hC ⊢
    simp only [‹SailReal.Laws real›, ↓reduceDIte] at hC ⊢
    unfold Forms.ScalarFP.SimdScaledToFixed.converted at hC ⊢
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hC ⊢
    exact noSee_of_raises_calls see_not_mem_seeFreeKinds hq (by rk_walk) hC

private theorem noSee_FcvtzuScalar :
    ∀ c ∈ Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgNoSee (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply noSee_decodePrefix
    unfold Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.body at hC ⊢
    unfold Case.ofLawful at hC ⊢
    dsimp only at hC ⊢
    simp only [‹SailReal.Laws real›, ↓reduceDIte] at hC ⊢
    unfold Forms.ScalarFP.SimdScaledToFixed.converted at hC ⊢
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hC ⊢
    exact noSee_of_raises_calls see_not_mem_seeFreeKinds hq (by rk_walk) hC

private theorem noSee_ScvtfScalar :
    ∀ c ∈ Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgNoSee (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply noSee_decodePrefix
    unfold Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.body at hC ⊢
    unfold Case.ofLawful at hC ⊢
    dsimp only at hC ⊢
    simp only [‹SailReal.Laws real›, ↓reduceDIte] at hC ⊢
    unfold Forms.ScalarFP.SimdScaledFromFixed.converted at hC ⊢
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hC ⊢
    exact noSee_of_raises_calls see_not_mem_seeFreeKinds hq (by rk_walk) hC

private theorem noSee_UcvtfScalar :
    ∀ c ∈ Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.cases,
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
        ProgNoSee (c.prog real x) := by
  intro c hc real _ _ x
  have hC := Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.calls_ok c hc real x
  have hq : CallKind.query ∉ Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.calls := by decide
  revert hC
  simp only [Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data,
    Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply noSee_decodePrefix
    unfold Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.body at hC ⊢
    unfold Case.ofLawful at hC ⊢
    dsimp only at hC ⊢
    simp only [‹SailReal.Laws real›, ↓reduceDIte] at hC ⊢
    unfold Forms.ScalarFP.SimdScaledFromFixed.converted at hC ⊢
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hC ⊢
    exact noSee_of_raises_calls see_not_mem_seeFreeKinds hq (by rk_walk) hC

public section

/-- **All 14 `SeeRetry.seeRaiserForms` in `fullData` satisfy `ProgSeeShape`** (D1009). -/
theorem fullData_raisers_seeShape (f : Form) (d : FormData f)
    (hR : f ∈ seeRaiserForms14) (hd : fullData f = some d) :
    ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : d.Fields),
      ProgSeeShape f.seeIndex (raiserWordCond f (d.encode x)) (c.prog real x) := by
  simp only [seeRaiserForms14, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
  · cases hd; exact sh_Autia
  · cases hd; exact sh_Autib
  · cases hd; exact sh_Hint
  · cases hd; exact sh_FcvtzsVector
  · cases hd; exact sh_FcvtzuVector
  · cases hd; exact sh_MsrImmediate
  · cases hd; exact sh_PaciaHint
  · cases hd; exact sh_PacibHint
  · cases hd; exact sh_Rshrn
  · cases hd; exact sh_ScvtfVector
  · cases hd; exact sh_UcvtfVector
  · cases hd; exact sh_SqrshrnVector
  · cases hd; exact sh_UqrshrnVector
  · cases hd; exact sh_SqrshrunVector

/-- The 4 `sisd` forms in `seeRaiserForms18` outside `seeRaiserForms14` never raise `Error_See`. -/
theorem fullData_sisd4_noSee (f : Form) (d : FormData f)
    (h18 : f ∈ seeRaiserForms18) (h14 : f ∉ seeRaiserForms14) (hd : fullData f = some d) :
    ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : d.Fields),
      ProgNoSee (c.prog real x) := by
  simp only [seeRaiserForms18, List.mem_cons, List.not_mem_nil, or_false] at h18
  rcases h18 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · exact absurd (by decide) h14
  · exact absurd (by decide) h14
  · exact absurd (by decide) h14
  · exact absurd (by decide) h14
  · exact absurd (by decide) h14
  · cases hd; exact noSee_FcvtzsScalar
  · cases hd; exact noSee_FcvtzuScalar
  · exact absurd (by decide) h14
  · exact absurd (by decide) h14
  · exact absurd (by decide) h14
  · exact absurd (by decide) h14
  · exact absurd (by decide) h14
  · exact absurd (by decide) h14
  · cases hd; exact noSee_ScvtfScalar
  · cases hd; exact noSee_UcvtfScalar
  · exact absurd (by decide) h14
  · exact absurd (by decide) h14
  · exact absurd (by decide) h14

end

end IsaWitness.Forms.Table.SeeRetryShapes
