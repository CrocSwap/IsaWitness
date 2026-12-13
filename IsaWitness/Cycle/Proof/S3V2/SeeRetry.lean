/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.Class
public import IsaWitness.Cycle.Proof.S7Sound

/-!
# S3 V2 s3_partSeeRetryV2_proved (PartSeeRetryV2 canon, D879 CP3)

Verbatim Cycle-side assembly of v10 S3SeeRetryV2F + S3SeeRetryCertF:
- seeRaiserForms: the 14 forms that can raise Error_See.
- RetryOutcome / RetryCtx: the conclusion and shared context of PartSeeRetryV2.
- NonRaiserNoSee canon: every form outside seeRaiserForms never raises IsSEE (combines
  ModelCallsNoSee (D812 OPEN) with ct-1's per-form SEE-freedom via CensusSee).
- SeeRetryRaisers canon: the 14 per-form raiser cases.
- s3_partSeeRetryV2_proved: discharges S3V2F.s3_partSeeRetryV2_proved canon.
-/

set_option autoImplicit false
namespace IsaWitness.Cycle.Proof.S3V2.SeeRetry
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

@[expose] public section

/-- The 14 forms in the SEE raiser census (v10 S3SeeRaiserCensus.seeRaiserForms). -/
def seeRaiserForms : List Form :=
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

/-- The conclusion of PartSeeRetryV2 for word w and post-raise state s1. -/
def RetryOutcome (real : Type) [SailReal real] (inv : InventoryWitnesses) (w : BitVec 32)
    (s1 : State) : Prop :=
  (∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      classifyAbove inv (Register.SEE.get s1.regs) w = some d ∧
      cs ∈ d.witness.spec.cases ∧ cs.ctx.Holds s1.regs ∧
      UserReady d.form s1 ∧ Halted () s1 = .ok false s1 ∧
      CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
      (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
        (cs.prog real d.fields).run s1 ∧
      (∀ e' t', (cs.prog real d.fields).run s1 = .error (.User e') t' → IsSEE e' = false)) ∨
    (classifyAbove inv (Register.SEE.get s1.regs) w = none ∧
      Halted () s1 = .ok false s1 ∧ CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
      (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
        ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) s1) ∨
    ((w = 0xD50321BF#32 ∨ w = 0xD50321FF#32) ∧
      classifyAbove inv (Register.SEE.get s1.regs) w = none ∧
      Halted () s1 = .ok false s1 ∧ CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
      (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
          (BtiStep.bumpsState [4018] { s1 with regs := Register.SEE.set 104 s1.regs }))

/-- Shared premises for every per-form SEE retry case. -/
structure RetryCtx (canon : InventoryWitnesses) (inv : InventoryWitnesses) (sX : State)
    (k : Int) (w : BitVec 32) (f0 : Form) : Prop where
  ready : UserReady f0 sX
  exec : CycleExecReady sX
  mem : Mem.Store.MemPremises sX
  canonSub : ∀ f W, inv f = some W → canon f = some W
  retry : ∀ g, classifyFormAbove k w = some g → (inv g).isSome

/-- Every non-raiser form in canon never raises an IsSEE exception (D812 ModelCallsNoSee +
ct-1 per-form SEE-freedom via CensusSee). -/
class NonRaiserNoSee (canon : InventoryWitnesses) : Prop where
  noSee : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (g : Form) (W : FormWitness g),
    canon g = some W → g ∉ seeRaiserForms →
    ∀ (sX : State) (cs : Case W.spec.Fields), cs ∈ W.spec.cases →
    ∀ x e s1, (cs.prog real x).DrawsSafe →
      (cs.prog real x).run sX = .error (.User e) s1 → IsSEE e = false

/-- Extracting the WitnessedRetry target at the fetched word from ReachExec. -/
class FetchRetryTarget (canon : InventoryWitnesses) : Prop where
  retryTarget : ∀ {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor}, S3HypFullG canon inv s c acc → WitnessedRetry inv s c acc →
    ∀ {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {d0 : DecodedForm inv},
      ReachExec s sF sX drawn w → classify inv w = some d0 →
      ∀ g, classifyFormAbove d0.form.seeIndex w = some g → (inv g).isSome

/-- Per-form SEE retry resolution for the 14 forms in seeRaiserForms. -/
class SeeRetryRaisers (canon : InventoryWitnesses) : Prop where
  case_raiser : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {sX : State} {w : BitVec 32} {f : Form} {W : FormWitness f},
    f ∈ seeRaiserForms → canon f = some W →
    RetryCtx canon inv sX f.seeIndex w f →
    ∀ {c0 : Case W.spec.Fields}, c0 ∈ W.spec.cases →
    ∀ x, W.spec.encode x = w →
    ∀ {e s1}, (c0.prog real x).DrawsSafe →
      (c0.prog real x).run sX = .error (.User e) s1 → IsSEE e = true →
      RetryOutcome real inv w s1

/-- A form whose SEE index no raiser has is outside seeRaiserForms. -/
theorem notRaiser_of_seeIndex {g : Form} {tgt : Int} (hi : g.seeIndex = tgt)
    (h : (seeRaiserForms.all fun f => f.seeIndex != tgt) = true) :
    g ∉ seeRaiserForms := by
  intro hm
  have := List.all_eq_true.1 h g hm
  simp [hi] at this

/-- **S3 V2 s3_partSeeRetryV2_proved**: discharges PartSeeRetryV2 canon from
S3V2Top.Facts canon (s3_partReadyExec, drawsSafe_s3_free), NonRaiserNoSee canon,
FetchRetryTarget canon, and SeeRetryRaisers canon. -/
theorem s3_partSeeRetryV2_proved {canon : InventoryWitnesses}
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    [hNR : NonRaiserNoSee canon]
    [hFR : FetchRetryTarget canon]
    [hR : SeeRetryRaisers canon] :
    SeeRetryV2F.S3V2F.s3_partSeeRetryV2_proved canon := by
  intro real _ _ inv s c acc H hWR sF sX drawn w d0 hReach hcl c0 hc0 _hctx e s1 hrun hsee
  obtain ⟨hU, -, hE, hMem⟩ := hF.s3_partReadyExec inv s c acc H sF sX drawn w d0 hReach hcl
  have hC : RetryCtx canon inv sX d0.form.seeIndex w d0.form :=
    ⟨hU, hE, hMem, H.invCanon, hFR.retryTarget H hWR hReach hcl⟩
  have hw := s7_classify_sound inv w d0 hcl
  have hDS := hF.drawsSafe_s3_free inv s c acc H d0.form d0.witness d0.inInv real c0 hc0 d0.fields
  show RetryOutcome real inv w s1
  obtain ⟨f, W, hinv, x⟩ := d0
  simp only at hC hw hDS hc0 hrun
  by_cases hmem : f ∈ seeRaiserForms
  · exact hR.case_raiser real hmem (H.invCanon f W hinv) hC hc0 x hw hDS hrun hsee
  · have hns := hNR.noSee real f W (H.invCanon f W hinv) hmem sX c0 hc0 x e s1 hDS hrun
    rw [hsee] at hns
    cases hns

end

end IsaWitness.Cycle.Proof.S3V2.SeeRetry
