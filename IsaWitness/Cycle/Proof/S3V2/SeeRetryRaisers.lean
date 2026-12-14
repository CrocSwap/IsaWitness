/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.SeeRetry
public import IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Proof.S3V2.SeeRetryAboveCert
public import IsaWitness.Cycle.Proof.S3V2.SeeRetryArms
public import IsaWitness.Cycle.Proof.S7Sound
public import IsaWitness.Forms.Api
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Decode.Interface.SimdFallthrough
public import IsaWitness.ModelIface.Step.Interface.SeeRetryDecode

public noncomputable section

/-!
# S3 V2 `s3_partSeeRetryV2_proved` assembly for all 14 raiser forms (D1009)

Combines:
- `SeeRetryArms` (generic arms a/b/c + `retry_state`)
- `SeeAboveCert` (decidable `classifyFormAbove` certificates)
- `Decode.SimdFallthrough.Facts` (the 5 AdvSIMD fall-through decode certificates)
- `Step.SeeRetryDecode.Facts` (`AUTIA`/`AUTIB` arm-c decode, 45 `MSR (immediate)` unallocated
  decode retries, and `MemPremises` preservation under `SEE` + `bumpsState`)
- `RaiserShapes canon` (the 14 per-form `ProgSeeShape` hypotheses, discharged by
  `Forms.Export.SeeRetryShapes.fullData_raisers_seeShape`)
to discharge `SeeRetryV2F.S3V2F.s3_partSeeRetryV2_proved canon`.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.S3V2.SeeRetry
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Cycle.Proof.S3V2.SeeAboveCert
open IsaWitness.Cycle.Proof.S3V2.SeeRetryArms
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.SeeRetryRaisers

/-- The 7 `HINT` words that raise `Error_See`. -/
@[expose] def hintSeeWords : List (BitVec 32) :=
  [0xD50320FF#32, 0xD503211F#32, 0xD503215F#32, 0xD503231F#32,
   0xD503233F#32, 0xD503235F#32, 0xD503237F#32]

/-- Word-level condition guaranteed whenever a raiser form `f` executes its `Error_See` raise
(identical to `Forms.Export.SeeRetryShapes.raiserWordCond`). -/
@[expose] def raiserWordCond (f : Form) (w : BitVec 32) : Prop :=
  match f with
  | .autia_aarch64_instrs_integer_pac_autia_hint => w = 0xD50321BF#32
  | .autib_aarch64_instrs_integer_pac_autib_hint => w = 0xD50321FF#32
  | .pacia_aarch64_instrs_integer_pac_pacia_hint => w = 0xD503213F#32
  | .pacib_aarch64_instrs_integer_pac_pacib_hint => w = 0xD503217F#32
  | .hint_aarch64_instrs_system_hints => w ∈ hintSeeWords
  | .msr_imm_aarch64_instrs_system_register_cpsr =>
      ∃ (crm : BitVec 4) (op2 : BitVec 3), (op2 = 0#3 ∨ op2 = 1#3 ∨ op2 = 2#3) ∧
        w = IsaWitness.ModelIface.Step.SeeRetryDecode.msrImmWord crm op2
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

/-- Per-form SEE-raise shape bundle for all 14 `seeRaiserForms` in `canon`. -/
structure RaiserShapes (canon : InventoryWitnesses) : Prop where
  shape : ∀ (f : Form) (W : FormWitness f), f ∈ seeRaiserForms → canon f = some W →
    ∀ (real : Type) [SailReal real] [SailReal.Laws real]
      (c0 : Case W.spec.Fields), c0 ∈ W.spec.cases → ∀ x,
      Prog.NoSee (c0.prog real x) ∨
        ∃ (ks : List Nat) (e : State → exception),
          c0.prog real x = BtiStep.decodePrefix f.seeIndex ks (.raise e) ∧
          raiserWordCond f (W.spec.encode x)

private theorem bumps_run_raise (ks : List Nat) (e : State → exception) (s : State) :
    (BtiStep.bumps ks (.raise e)).run s = .error (.User (e (BtiStep.bumpsState ks s)))
      (BtiStep.bumpsState ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem decodePrefix_raise_run (see : Int) (ks : List Nat) (e : State → exception)
    (s : State) :
    (BtiStep.decodePrefix see ks (.raise e)).run s =
      .error (.User (e (BtiStep.bumpsState ks { s with regs := Register.SEE.set see s.regs })))
        (BtiStep.bumpsState ks { s with regs := Register.SEE.set see s.regs }) := by
  unfold BtiStep.decodePrefix
  exact bumps_run_raise ks e { s with regs := Register.SEE.set see s.regs }

private theorem shape_extract {f : Form} {W : FormWitness f} {real : Type} [SailReal real]
    [SailReal.Laws real] {c0 : Case W.spec.Fields} {x : W.spec.Fields}
    {sX s1 : State} {e : exception} (hP : PrimNoSee)
    (hsh : Prog.NoSee (c0.prog real x) ∨
      ∃ (ks : List Nat) (e0 : State → exception),
        c0.prog real x = BtiStep.decodePrefix f.seeIndex ks (.raise e0) ∧
        raiserWordCond f (W.spec.encode x))
    (hDS : (c0.prog real x).DrawsSafe)
    (hrun : (c0.prog real x).run sX = .error (.User e) s1)
    (hsee : IsSEE e = true) :
    ∃ ks : List Nat,
      s1 = BtiStep.bumpsState ks { sX with regs := Register.SEE.set f.seeIndex sX.regs } ∧
      raiserWordCond f (W.spec.encode x) := by
  rcases hsh with hns | ⟨ks, e0, heq, hwc⟩
  · exfalso
    have hfalse := hns.run hP hDS hrun
    rw [hsee] at hfalse; cases hfalse
  · rw [heq, decodePrefix_raise_run] at hrun
    injection hrun with _ hs1
    exact ⟨ks, hs1.symm, hwc⟩

/-! ## Decidable `classifyFormAbove` certificates -/

private theorem autia_above_none : classifyFormAbove 63 0xD50321BF#32 = none :=
  classifyFormAbove_none_of_cert (M := 0xFFFFFFFF#32) (V := 0xD50321BF#32)
    (by decide) (by decide +kernel)

private theorem autib_above_none : classifyFormAbove 65 0xD50321FF#32 = none :=
  classifyFormAbove_none_of_cert (M := 0xFFFFFFFF#32) (V := 0xD50321FF#32)
    (by decide) (by decide +kernel)

private theorem pacia_word_is_hint :
    classifyForm 0xD503213F#32 = some .hint_aarch64_instrs_system_hints := by decide +kernel

private theorem pacib_word_is_hint :
    classifyForm 0xD503217F#32 = some .hint_aarch64_instrs_system_hints := by decide +kernel

private theorem hint_xpaclri_cert : certTarget 104 0xFFFFFFFF#32 0xD50320FF#32 1033 = true := by
  decide +kernel

private theorem hint_pacia_above :
    classifyFormAbove 104 0xD503211F#32 = some .pacia_aarch64_instrs_integer_pac_pacia_hint ∧
    classifyFormAbove 104 0xD503231F#32 = some .pacia_aarch64_instrs_integer_pac_pacia_hint ∧
    classifyFormAbove 104 0xD503233F#32 = some .pacia_aarch64_instrs_integer_pac_pacia_hint := by
  refine ⟨classifyFormAbove_of_cert (M := 0xFFFFFFFF#32) (V := 0xD503211F#32)
      (by decide) (by decide +kernel),
    classifyFormAbove_of_cert (M := 0xFFFFFFFF#32) (V := 0xD503231F#32)
      (by decide) (by decide +kernel),
    classifyFormAbove_of_cert (M := 0xFFFFFFFF#32) (V := 0xD503233F#32)
      (by decide) (by decide +kernel)⟩

private theorem hint_pacib_above :
    classifyFormAbove 104 0xD503215F#32 = some .pacib_aarch64_instrs_integer_pac_pacib_hint ∧
    classifyFormAbove 104 0xD503235F#32 = some .pacib_aarch64_instrs_integer_pac_pacib_hint ∧
    classifyFormAbove 104 0xD503237F#32 = some .pacib_aarch64_instrs_integer_pac_pacib_hint := by
  refine ⟨classifyFormAbove_of_cert (M := 0xFFFFFFFF#32) (V := 0xD503215F#32)
      (by decide) (by decide +kernel),
    classifyFormAbove_of_cert (M := 0xFFFFFFFF#32) (V := 0xD503235F#32)
      (by decide) (by decide +kernel),
    classifyFormAbove_of_cert (M := 0xFFFFFFFF#32) (V := 0xD503237F#32)
      (by decide) (by decide +kernel)⟩

private theorem msr_xaflag_cert : certTarget 703 0xFFFFFFFF#32 0xD500403F#32 1030 = true := by
  decide +kernel

private theorem msr_unalloc_none_all :
    ([0#3, 1#3, 2#3] : List (BitVec 3)).all (fun op2 =>
      ([0#4, 1#4, 2#4, 3#4, 4#4, 5#4, 6#4, 7#4, 8#4, 9#4, 10#4, 11#4, 12#4, 13#4, 14#4, 15#4] :
        List (BitVec 4)).all (fun crm =>
        (op2 == 1#3 && crm == 0#4) ||
          certNone 703 0xFFFFFFFF#32
            (IsaWitness.ModelIface.Step.SeeRetryDecode.msrImmWord crm op2))) = true := by
  decide +kernel

private theorem msr_unalloc_none (op2 : BitVec 3) (crm : BitVec 4)
    (hop2 : op2 = 0#3 ∨ op2 = 1#3 ∨ op2 = 2#3) (hne : ¬ (op2 = 1#3 ∧ crm = 0#4)) :
    classifyFormAbove 703
      (IsaWitness.ModelIface.Step.SeeRetryDecode.msrImmWord crm op2) = none := by
  have hop2_mem : op2 ∈ ([0#3, 1#3, 2#3] : List (BitVec 3)) := by
    rcases hop2 with rfl | rfl | rfl <;> decide
  have hcrm_mem : ∀ c : BitVec 4, c ∈ ([0#4, 1#4, 2#4, 3#4, 4#4, 5#4, 6#4, 7#4, 8#4, 9#4, 10#4,
      11#4, 12#4, 13#4, 14#4, 15#4] : List (BitVec 4)) := by decide
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 msr_unalloc_none_all op2 hop2_mem) crm
    (hcrm_mem crm)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with h | hcert
  · exact absurd h hne
  · exact classifyFormAbove_none_of_cert (M := 0xFFFFFFFF#32)
      (by change _ &&& BitVec.allOnes 32 = _; exact BitVec.and_allOnes) hcert

private theorem fcvtzs_cert : certTarget 339 0xBFF8FC00#32 0x0F00FC00#32 405 = true := by
  decide +kernel
private theorem fcvtzu_none : certNone 341 0xBFF8FC00#32 0x2F00FC00#32 = true := by decide +kernel
private theorem rshrn_none : certNone 744 0xBFF8FC00#32 0x0F008C00#32 = true := by decide +kernel
private theorem sqrshrn_none : certNone 920 0xBFF8FC00#32 0x0F009C00#32 = true := by decide +kernel
private theorem uqrshrn_none : certNone 924 0xBFF8FC00#32 0x2F009C00#32 = true := by decide +kernel
private theorem sqrshrun_none : certNone 928 0xBFF8FC00#32 0x2F008C00#32 = true := by decide +kernel

private theorem hint_pac_noSee {canon : InventoryWitnesses} (hSh : RaiserShapes canon)
    (hP : PrimNoSee) (hDS_canon : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
      (f : Form) (W : FormWitness f), canon f = some W →
      ∀ (c : Case W.spec.Fields), c ∈ W.spec.cases → ∀ x, (c.prog real x).DrawsSafe)
    {real : Type} [SailReal real] [SailReal.Laws real]
    {g : Form} (hg : g = .pacia_aarch64_instrs_integer_pac_pacia_hint ∨
      g = .pacib_aarch64_instrs_integer_pac_pacib_hint)
    {w : BitVec 32} (hne1 : w ≠ 0xD503213F#32) (hne2 : w ≠ 0xD503217F#32)
    (W : FormWitness g) (hW : canon g = some W) (cs : Case W.spec.Fields)
    (hcs : cs ∈ W.spec.cases) (x : W.spec.Fields) (henc : W.spec.encode x = w)
    (s1 t : State) (e : exception) (hrun : (cs.prog real x).run s1 = .error (.User e) t) :
    IsSEE e = false := by
  cases hsee : IsSEE e with
  | false => rfl
  | true =>
    exfalso
    have hmem : g ∈ seeRaiserForms := by rcases hg with rfl | rfl <;> decide
    have hsh := hSh.shape g W hmem hW real cs hcs x
    obtain ⟨_, _, hwc⟩ := shape_extract hP hsh (hDS_canon real g W hW cs hcs x) hrun hsee
    rw [henc] at hwc
    rcases hg with rfl | rfl
    · exact hne1 hwc
    · exact hne2 hwc

/-- **Main D1009 theorem**: discharges `SeeRetryV2F.S3V2F.s3_partSeeRetryV2_proved canon`
directly from `S3V2Top.Facts canon`, `NonRaiserNoSee canon`, `FetchRetryTarget canon`,
`SeeFramesDebugOff`, `PrimNoSee`, `RaiserShapes canon`, and `DrawsSafe` on `canon`. -/
theorem s3_partSeeRetryV2_proved_direct
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hRun : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
    [hSimd : IsaWitness.ModelIface.Decode.SimdFallthrough.Facts]
    [hSD : IsaWitness.ModelIface.Step.SeeRetryDecode.Facts]
    {canon : InventoryWitnesses}
    [hNR : NonRaiserNoSee canon]
    [hFR : FetchRetryTarget canon]
    (hReady : S3V2F.s3_partReadyExec canon)
    (hDS_free : S3PartTakenCensusV2.S3V2F.drawsSafe_s3_free canon)
    (hOff : SeeFramesDebugOff)
    (hP : PrimNoSee)
    (hSh : RaiserShapes canon)
    (hDS_canon : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
      (f : Form) (W : FormWitness f), canon f = some W →
      ∀ (c : Case W.spec.Fields), c ∈ W.spec.cases → ∀ x, (c.prog real x).DrawsSafe) :
    SeeRetryV2F.S3V2F.s3_partSeeRetryV2_proved canon := by
  intro real _ _ inv s c acc H hWR sF sX drawn w d0 hReach hcl c0 hc0 _hctx e s1 hrun hsee
  obtain ⟨hU, -, hE, hMem⟩ := hReady inv s c acc H sF sX drawn w d0 hReach hcl
  have hC : RetryCtx canon inv sX d0.form.seeIndex w d0.form :=
    ⟨hU, hE, hMem, H.invCanon, hFR.retryTarget H hWR hReach hcl⟩
  have hw := s7_classify_sound inv w d0 hcl
  have hcf : classifyForm w = some d0.form := by
    unfold classify at hcl
    split at hcl
    · cases hcl
    · rename_i f hf
      split at hcl
      · cases hcl
      · split at hcl
        · cases hcl; exact hf
        · cases hcl
  have hDS := hDS_free inv s c acc H d0.form d0.witness d0.inInv real c0 hc0 d0.fields
  show RetryOutcome real inv w s1
  obtain ⟨f, W, hinv, x⟩ := d0
  simp only at hC hw hcf hDS hc0 hrun
  by_cases hmem : f ∈ seeRaiserForms
  · have hWcanon := H.invCanon f W hinv
    have hsh := hSh.shape f W hmem hWcanon real c0 hc0 x
    obtain ⟨ks, rfl, hwc⟩ := shape_extract hP hsh hDS hrun hsee
    rw [hw] at hwc
    simp only [seeRaiserForms, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
    · -- AUTIA (63): arm (c)
      have hword : w = 0xD50321BF#32 := hwc
      subst hword
      obtain ⟨hS, hHalt, hE1, hM1, -⟩ := retry_state hOff 63 ks hC.ready hC.exec hC.mem
      refine Or.inr (Or.inr ⟨Or.inl rfl, ?_, hHalt, hE1, hM1, armC_autia real sX ks⟩)
      have hca : classifyAbove inv (Register.SEE.get (BtiStep.bumpsState ks
          { sX with regs := Register.SEE.set 63 sX.regs }).regs) 0xD50321BF#32 = none := by
        rw [hS]; exact classifyAbove_none autia_above_none
      exact hca
    · -- AUTIB (65): arm (c)
      have hword : w = 0xD50321FF#32 := hwc
      subst hword
      obtain ⟨hS, hHalt, hE1, hM1, -⟩ := retry_state hOff 65 ks hC.ready hC.exec hC.mem
      refine Or.inr (Or.inr ⟨Or.inr rfl, ?_, hHalt, hE1, hM1, armC_autib real sX ks⟩)
      have hca : classifyAbove inv (Register.SEE.get (BtiStep.bumpsState ks
          { sX with regs := Register.SEE.set 65 sX.regs }).regs) 0xD50321FF#32 = none := by
        rw [hS]; exact classifyAbove_none autib_above_none
      exact hca
    · -- HINT (104): 7 words -> arm (a)
      simp only [raiserWordCond, hintSeeWords, List.mem_cons, List.not_mem_nil, or_false] at hwc
      rcases hwc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact armA_cert real hOff (hDS_canon real) hC ks 1033 (M := 0xFFFFFFFF#32)
          (V := 0xD50320FF#32) (by decide) hint_xpaclri_cert (by decide)
      · obtain ⟨hS, hHalt, hE1, hM1, hR1⟩ := retry_state hOff 104 ks hC.ready hC.exec hC.mem
        exact armA real hint_pacia_above.1 (fun _ h => by cases h; decide)
          (hC.retry _ hint_pacia_above.1) hS hHalt hE1 hM1 hR1
          (fun W' hW' cs hcs x' henc e' t' hrun' =>
            hint_pac_noSee hSh hP hDS_canon (Or.inl rfl) (by decide) (by decide)
              W' (hC.canonSub _ W' hW') cs hcs x' henc _ t' e' hrun')
      · obtain ⟨hS, hHalt, hE1, hM1, hR1⟩ := retry_state hOff 104 ks hC.ready hC.exec hC.mem
        exact armA real hint_pacib_above.1 (fun _ h => by cases h; decide)
          (hC.retry _ hint_pacib_above.1) hS hHalt hE1 hM1 hR1
          (fun W' hW' cs hcs x' henc e' t' hrun' =>
            hint_pac_noSee hSh hP hDS_canon (Or.inr rfl) (by decide) (by decide)
              W' (hC.canonSub _ W' hW') cs hcs x' henc _ t' e' hrun')
      · obtain ⟨hS, hHalt, hE1, hM1, hR1⟩ := retry_state hOff 104 ks hC.ready hC.exec hC.mem
        exact armA real hint_pacia_above.2.1 (fun _ h => by cases h; decide)
          (hC.retry _ hint_pacia_above.2.1) hS hHalt hE1 hM1 hR1
          (fun W' hW' cs hcs x' henc e' t' hrun' =>
            hint_pac_noSee hSh hP hDS_canon (Or.inl rfl) (by decide) (by decide)
              W' (hC.canonSub _ W' hW') cs hcs x' henc _ t' e' hrun')
      · obtain ⟨hS, hHalt, hE1, hM1, hR1⟩ := retry_state hOff 104 ks hC.ready hC.exec hC.mem
        exact armA real hint_pacia_above.2.2 (fun _ h => by cases h; decide)
          (hC.retry _ hint_pacia_above.2.2) hS hHalt hE1 hM1 hR1
          (fun W' hW' cs hcs x' henc e' t' hrun' =>
            hint_pac_noSee hSh hP hDS_canon (Or.inl rfl) (by decide) (by decide)
              W' (hC.canonSub _ W' hW') cs hcs x' henc _ t' e' hrun')
      · obtain ⟨hS, hHalt, hE1, hM1, hR1⟩ := retry_state hOff 104 ks hC.ready hC.exec hC.mem
        exact armA real hint_pacib_above.2.1 (fun _ h => by cases h; decide)
          (hC.retry _ hint_pacib_above.2.1) hS hHalt hE1 hM1 hR1
          (fun W' hW' cs hcs x' henc e' t' hrun' =>
            hint_pac_noSee hSh hP hDS_canon (Or.inr rfl) (by decide) (by decide)
              W' (hC.canonSub _ W' hW') cs hcs x' henc _ t' e' hrun')
      · obtain ⟨hS, hHalt, hE1, hM1, hR1⟩ := retry_state hOff 104 ks hC.ready hC.exec hC.mem
        exact armA real hint_pacib_above.2.2 (fun _ h => by cases h; decide)
          (hC.retry _ hint_pacib_above.2.2) hS hHalt hE1 hM1 hR1
          (fun W' hW' cs hcs x' henc e' t' hrun' =>
            hint_pac_noSee hSh hP hDS_canon (Or.inr rfl) (by decide) (by decide)
              W' (hC.canonSub _ W' hW') cs hcs x' henc _ t' e' hrun')
    · -- FCVTZS vector (339): arm (a) -> SEE 405
      exact armA_cert real hOff (hDS_canon real) hC ks 405 hwc fcvtzs_cert (by decide)
    · -- FCVTZU vector (341): arm (b)
      obtain ⟨hS, hHalt, hE1, hM1, -⟩ := retry_state hOff 341 ks hC.ready hC.exec hC.mem
      exact armB real (classifyFormAbove_none_of_cert hwc fcvtzu_none) hS hHalt hE1 hM1
        (hSimd.decode_fcvtzuVector _ _ hwc (Int.le_of_eq hS.symm))
    · -- MSR immediate (703): XAFLAG -> arm (a), else -> arm (b)
      obtain ⟨crm, op2, hop2, rfl⟩ := hwc
      by_cases hxa : op2 = 1#3 ∧ crm = 0#4
      · obtain ⟨rfl, rfl⟩ := hxa
        exact armA_cert real hOff (hDS_canon real) hC ks 1030 (M := 0xFFFFFFFF#32)
          (V := 0xD500403F#32) (by decide) msr_xaflag_cert (by decide)
      · obtain ⟨hS, hHalt, hE1, hM1, -⟩ := retry_state hOff 703 ks hC.ready hC.exec hC.mem
        exact armB real (msr_unalloc_none op2 crm hop2 hxa) hS hHalt hE1 hM1
          (hSD.retry_msr_unalloc _ _ op2 crm hop2 hxa hS)
    · -- PACIA hint (712): vacuous (classified as HINT)
      have hword : w = 0xD503213F#32 := hwc
      subst hword; rw [pacia_word_is_hint] at hcf; cases hcf
    · -- PACIB hint (714): vacuous (classified as HINT)
      have hword : w = 0xD503217F#32 := hwc
      subst hword; rw [pacib_word_is_hint] at hcf; cases hcf
    · -- RSHRN (744): arm (b)
      obtain ⟨hS, hHalt, hE1, hM1, -⟩ := retry_state hOff 744 ks hC.ready hC.exec hC.mem
      exact armB real (classifyFormAbove_none_of_cert hwc rshrn_none) hS hHalt hE1 hM1
        (hSimd.decode_rshrn _ _ hwc (Int.le_of_eq hS.symm))
    · -- SCVTF vector: vacuous
      exact hwc.elim
    · -- UCVTF vector: vacuous
      exact hwc.elim
    · -- SQRSHRN vector (920): arm (b)
      obtain ⟨hS, hHalt, hE1, hM1, -⟩ := retry_state hOff 920 ks hC.ready hC.exec hC.mem
      exact armB real (classifyFormAbove_none_of_cert hwc sqrshrn_none) hS hHalt hE1 hM1
        (hSimd.decode_sqrshrnVector _ _ hwc (Int.le_of_eq hS.symm))
    · -- UQRSHRN vector (924): arm (b)
      obtain ⟨hS, hHalt, hE1, hM1, -⟩ := retry_state hOff 924 ks hC.ready hC.exec hC.mem
      exact armB real (classifyFormAbove_none_of_cert hwc uqrshrn_none) hS hHalt hE1 hM1
        (hSimd.decode_uqrshrnVector _ _ hwc (Int.le_of_eq hS.symm))
    · -- SQRSHRUN vector (928): arm (b)
      obtain ⟨hS, hHalt, hE1, hM1, -⟩ := retry_state hOff 928 ks hC.ready hC.exec hC.mem
      exact armB real (classifyFormAbove_none_of_cert hwc sqrshrun_none) hS hHalt hE1 hM1
        (hSimd.decode_sqrshrunVector _ _ hwc (Int.le_of_eq hS.symm))
  · have hns := hNR.noSee real f W (H.invCanon f W hinv) hmem sX c0 hc0 x e s1 hDS hrun
    rw [hsee] at hns; cases hns

/-- Wrapper taking `[S3V2Top.Facts canon]`. -/
theorem s3_partSeeRetryV2_proved_full
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hRun : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
    [hSimd : IsaWitness.ModelIface.Decode.SimdFallthrough.Facts]
    [hSD : IsaWitness.ModelIface.Step.SeeRetryDecode.Facts]
    {canon : InventoryWitnesses}
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    [hNR : NonRaiserNoSee canon]
    [hFR : FetchRetryTarget canon]
    (hOff : SeeFramesDebugOff)
    (hP : PrimNoSee)
    (hSh : RaiserShapes canon)
    (hDS_canon : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
      (f : Form) (W : FormWitness f), canon f = some W →
      ∀ (c : Case W.spec.Fields), c ∈ W.spec.cases → ∀ x, (c.prog real x).DrawsSafe) :
    SeeRetryV2F.S3V2F.s3_partSeeRetryV2_proved canon :=
  s3_partSeeRetryV2_proved_direct hF.s3_partReadyExec hF.drawsSafe_s3_free hOff hP hSh hDS_canon

end IsaWitness.Cycle.Proof.S3V2.SeeRetryRaisers
