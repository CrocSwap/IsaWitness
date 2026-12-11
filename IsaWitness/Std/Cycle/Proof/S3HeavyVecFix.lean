module
public import IsaWitness.Std.Cycle.Proof.S3SeeRaisesKern
public import IsaWitness.Std.Cycle.Proof.S3SeeCleanForms
import all IsaWitness.Std.Cycle.Proof.S3SeeCleanForms
public import IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixedForms
public import IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixedForms
import all IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixedForms
import all IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixedForms

open IsaWitness.Std.SimdControlFacts IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore IsaWitness.Std.Cycle.Proof.S3SeeRaisesFp IsaWitness.Std.Cycle.Proof.S3RaisesMore
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesKern IsaWitness.Std.Cycle.Proof.S3SeeCleanForms
namespace IsaWitness.Std.Cycle.Proof.S3HeavyVecFix
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-!
# Decision 199: the four vector fixed-point conversions raise SEE

`ScvtfVector`, `UcvtfVector`, `FcvtzsVector` and `FcvtzuVector` raise `Error_See "asimdimm"` when `immh = 0`.
In the decoder that encoding belongs to MOVI, but each form's statement ranges over all fields. So their
`HeavyFormsSeeFree` fields (`Raises seeFreeKinds`) were false. The consumers need only:
- the census: `Raises allowedKinds`, which includes `.see`;
- the SEE-clean table: `Prog.SeeClean`, where the SEE raise comes before any call.
Both are proved here directly, and the four fields are removed.
-/

public section

theorem ra_SimdScaledFromFixed_ScvtfVector : ∀ c ∈ (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
    (c.prog real x).Raises allowedKinds := by
  kernA_rk_cases

theorem sc_SimdScaledFromFixed_ScvtfVector : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness).spec.Fields),
    cs ∈ (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness).spec.cases → ∀ fields, Prog.SeeClean (cs.prog real fields) := by
  intro real _ _ c hc (x : Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.Fields)
  have hC := (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness).effects.calls_ok c hc real x
  have hq : CallKind.query ∉ (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness).effects.calls := by decide
  revert hC hq
  simp only [Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness, Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.spec, Forms.ScalarFP.Sign.RealEndOfDecode.spec, Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC hq
    simp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.body at hC ⊢
    simp only [Case.ofLawful_prog] at hC ⊢
    unfold Forms.ScalarFP.SimdScaledFromFixed.converted at hC ⊢
    split <;>
    first
    | exact .raise
    | (simp only [*, ↓reduceIte, Bool.false_eq_true] at hC; exact seeClean_rest hq (by kern_close) hC)

theorem ra_SimdScaledFromFixed_UcvtfVector : ∀ c ∈ (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
    (c.prog real x).Raises allowedKinds := by
  kernA_rk_cases

theorem sc_SimdScaledFromFixed_UcvtfVector : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.witness).spec.Fields),
    cs ∈ (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.witness).spec.cases → ∀ fields, Prog.SeeClean (cs.prog real fields) := by
  intro real _ _ c hc (x : Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.Fields)
  have hC := (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.witness).effects.calls_ok c hc real x
  have hq : CallKind.query ∉ (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.witness).effects.calls := by decide
  revert hC hq
  simp only [Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.witness, Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.spec, Forms.ScalarFP.Sign.RealEndOfDecode.spec, Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC hq
    simp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.body at hC ⊢
    simp only [Case.ofLawful_prog] at hC ⊢
    unfold Forms.ScalarFP.SimdScaledFromFixed.converted at hC ⊢
    split <;>
    first
    | exact .raise
    | (simp only [*, ↓reduceIte, Bool.false_eq_true] at hC; exact seeClean_rest hq (by kern_close) hC)

theorem ra_SimdScaledToFixed_FcvtzsVector : ∀ c ∈ (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
    (c.prog real x).Raises allowedKinds := by
  kernA_rk_cases

theorem sc_SimdScaledToFixed_FcvtzsVector : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.witness).spec.Fields),
    cs ∈ (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.witness).spec.cases → ∀ fields, Prog.SeeClean (cs.prog real fields) := by
  intro real _ _ c hc (x : Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.Fields)
  have hC := (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.witness).effects.calls_ok c hc real x
  have hq : CallKind.query ∉ (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.witness).effects.calls := by decide
  revert hC hq
  simp only [Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.witness, Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.spec, Forms.ScalarFP.Sign.RealEndOfDecode.spec, Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC hq
    simp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.body at hC ⊢
    simp only [Case.ofLawful_prog] at hC ⊢
    unfold Forms.ScalarFP.SimdScaledToFixed.converted at hC ⊢
    split <;>
    first
    | exact .raise
    | (simp only [*, ↓reduceIte, Bool.false_eq_true] at hC; exact seeClean_rest hq (by kern_close) hC)

theorem ra_SimdScaledToFixed_FcvtzuVector : ∀ c ∈ (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
    (c.prog real x).Raises allowedKinds := by
  kernA_rk_cases

theorem sc_SimdScaledToFixed_FcvtzuVector : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness).spec.Fields),
    cs ∈ (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness).spec.cases → ∀ fields, Prog.SeeClean (cs.prog real fields) := by
  intro real _ _ c hc (x : Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.Fields)
  have hC := (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness).effects.calls_ok c hc real x
  have hq : CallKind.query ∉ (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness).effects.calls := by decide
  revert hC hq
  simp only [Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness, Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.spec, Forms.ScalarFP.Sign.RealEndOfDecode.spec, Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · intro hC hq
    simp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC ⊢
    replace hC := calls_decodePrefix_inv hC
    apply seeClean_decodePrefix
    unfold Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.body at hC ⊢
    simp only [Case.ofLawful_prog] at hC ⊢
    unfold Forms.ScalarFP.SimdScaledToFixed.converted at hC ⊢
    split <;>
    first
    | exact .raise
    | (simp only [*, ↓reduceIte, Bool.false_eq_true] at hC; exact seeClean_rest hq (by kern_close) hC)

end
end IsaWitness.Std.Cycle.Proof.S3HeavyVecFix
