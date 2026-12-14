/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepFp
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-! # `Release.FormsStep.ScalarFpKit`: shared `FormData.Step` bridge helpers for ScalarFP (D1078) -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep

public theorem bit1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have h : x.toNat < 2 := x.isLt
  have : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases this with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

public theorem bit2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have h : x.toNat < 4 := x.isLt
  have : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases this with h0 | h1 | h2 | h3
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h1))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h2)))
  · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h3)))

public theorem bit3_cases (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨
    x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
  have h : x.toNat < 8 := x.isLt
  have : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨
      x.toNat = 4 ∨ x.toNat = 5 ∨ x.toNat = 6 ∨ x.toNat = 7 := by omega
  rcases this with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h1))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h4)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h5))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h6)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h7)))))))

public theorem eod_split {F : Type} {body : Bool → F → Prog}
    {see : Int} {occs : List Nat} {c : Case F}
    (hc : c ∈ IsaWitness.Forms.Impl.EodCases.cases body see occs)
    {s : State} (hctx : c.ctx.Holds s.regs) :
    (c = IsaWitness.Forms.Impl.EodCases.caseB body see occs false ∧
      featureAt s.regs .FEAT_BTI = false) ∨
    (c = IsaWitness.Forms.Impl.EodCases.caseB body see occs true ∧
      featureAt s.regs .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Or.inl ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inr ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
    · cases hc

public theorem realEod_split {F : Type}
    {body : Forms.ScalarFP.Sign.RealEndOfDecode.Program F}
    {see : Int} {c : Case F}
    (hc : c ∈ Forms.ScalarFP.Sign.RealEndOfDecode.cases body see)
    {s : State} (hctx : c.ctx.Holds s.regs) :
    (c = Forms.ScalarFP.Sign.RealEndOfDecode.caseB body see false ∧
      featureAt s.regs .FEAT_BTI = false) ∨
    (c = Forms.ScalarFP.Sign.RealEndOfDecode.caseB body see true ∧
      featureAt s.regs .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Or.inl ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inr ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
    · cases hc

public theorem realBti_split {F : Type} {exec : IsaWitness.Forms.Impl.RealBtiStep.ExecSpec F}
    {see : Int} {occs : List Nat} {c : Case F}
    (hc : c ∈ IsaWitness.Forms.Impl.RealBtiStep.cases exec see occs)
    {s : State} (hctx : c.ctx.Holds s.regs) :
    (c = IsaWitness.Forms.Impl.RealBtiStep.caseOff exec see occs ∧
      featureAt s.regs .FEAT_BTI = false) ∨
    (c = IsaWitness.Forms.Impl.RealBtiStep.caseOn exec see occs ∧
      featureAt s.regs .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Or.inl ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inr ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
    · cases hc


public theorem extract_append_lo {w₁ w₂ : Nat} (a : BitVec w₁) (b : BitVec w₂)
    (lo len : Nat) (h : lo + len ≤ w₂) :
    (a +++ b).extractLsb' lo len = b.extractLsb' lo len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have hlt : lo + i < w₂ := by omega
  simp [hlt]

public theorem extract_append_hi {w₁ w₂ : Nat} (a : BitVec w₁) (b : BitVec w₂)
    (lo len : Nat) (h : w₂ ≤ lo) :
    (a +++ b).extractLsb' lo len = a.extractLsb' (lo - w₂) len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have hge : ¬ (lo + i < w₂) := by omega
  have heq : lo + i - w₂ = lo - w₂ + i := by omega
  simp [hge, heq]

public theorem extract_self {w : Nat} (a : BitVec w) :
    a.extractLsb' 0 w = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb']


public abbrev EffectsEq {α : Type}
    (m₁ : Forms.ScalarFP.Effects α) (m₂ : FpEffects.Effects α) : Prop :=
  ∀ k : α → Prog, m₁.lower k = m₂.lower k

public theorem forms_lower_bind {α β : Type} (m : Forms.ScalarFP.Effects α)
    (f : α → Forms.ScalarFP.Effects β) (k : β → Prog) :
    (m.bind f).lower k = m.lower (fun a => (f a).lower k) := by
  induction m with
  | pure a => rfl
  | alternate next ih =>
    change Prog.peek _ (fun a => ((next a).bind f).lower k) = _
    congr 1; funext a; exact ih a
  | query c next ih =>
    cases c <;> (
      dsimp only [Forms.ScalarFP.Effects.bind, Forms.ScalarFP.Effects.lower,
        Forms.ScalarFP.ControlQuery.lower]
      try exact ih false
      try (congr 1; funext a; exact ih a))
  | ufc next ih =>
    dsimp only [Forms.ScalarFP.Effects.bind, Forms.ScalarFP.Effects.lower]
    rw [ih]
  | tinyRound fpexc next ih =>
    cases fpexc <;> (
      dsimp only [Forms.ScalarFP.Effects.bind, Forms.ScalarFP.Effects.lower]
      rw [ih])
  | bump site next ih =>
    dsimp only [Forms.ScalarFP.Effects.bind, Forms.ScalarFP.Effects.lower]
    rw [ih]
  | choose site gen pd rec next ih =>
    dsimp only [Forms.ScalarFP.Effects.bind, Forms.ScalarFP.Effects.lower]
    congr 1; funext a; exact ih a
  | fpException exc fpcr next ih =>
    dsimp only [Forms.ScalarFP.Effects.bind, Forms.ScalarFP.Effects.lower]
    rw [ih]
  | raise e => rfl

public theorem iface_lower_bind {α β : Type} (m : FpEffects.Effects α)
    (f : α → FpEffects.Effects β) (k : β → Prog) :
    (m.bind f).lower k = m.lower (fun a => (f a).lower k) := by
  induction m with
  | pure a => rfl
  | alternate next ih =>
    change Prog.peek _ (fun a => ((next a).bind f).lower k) = _
    congr 1; funext a; exact ih a
  | query c next ih =>
    cases c <;> (
      dsimp only [FpEffects.Effects.bind, FpEffects.Effects.lower,
        FpEffects.ControlQuery.lower]
      try exact ih false
      try (congr 1; funext a; exact ih a))
  | ufc next ih =>
    dsimp only [FpEffects.Effects.bind, FpEffects.Effects.lower]
    rw [ih]
  | tinyRound fpexc next ih =>
    cases fpexc <;> (
      dsimp only [FpEffects.Effects.bind, FpEffects.Effects.lower]
      rw [ih])
  | bump site next ih =>
    dsimp only [FpEffects.Effects.bind, FpEffects.Effects.lower]
    rw [ih]
  | choose site gen pd next ih =>
    dsimp only [FpEffects.Effects.bind, FpEffects.Effects.lower]
    congr 1; funext a; exact ih a
  | fpException exc fpcr next ih =>
    dsimp only [FpEffects.Effects.bind, FpEffects.Effects.lower]
    rw [ih]
  | raise e => rfl

public theorem effectsEq_pure {α : Type} (a : α) :
    EffectsEq (.pure a) (.pure a) := fun _ => rfl

public theorem effectsEq_bind {α β : Type}
    {m₁ : Forms.ScalarFP.Effects α} {m₂ : FpEffects.Effects α}
    {f₁ : α → Forms.ScalarFP.Effects β} {f₂ : α → FpEffects.Effects β}
    (hm : EffectsEq m₁ m₂) (hf : ∀ a, EffectsEq (f₁ a) (f₂ a)) :
    EffectsEq (m₁ >>= f₁) (m₂ >>= f₂) := by
  intro k
  change (m₁.bind f₁).lower k = (m₂.bind f₂).lower k
  rw [forms_lower_bind, iface_lower_bind, hm]
  congr 1; funext a; exact hf a k

public theorem effectsEq_alternate :
    EffectsEq Forms.ScalarFP.Effects.alternateFP FpEffects.Effects.alternateFP :=
  fun _ => rfl

public theorem effectsEq_ask_aarch32 :
    EffectsEq (Forms.ScalarFP.Effects.ask .aarch32) (FpEffects.Effects.ask .aarch32) :=
  fun _ => rfl

public theorem effectsEq_ask_streaming :
    EffectsEq (Forms.ScalarFP.Effects.ask .streaming) (FpEffects.Effects.ask .streaming) :=
  fun _ => rfl

public theorem effectsEq_ask_fullA64 :
    EffectsEq (Forms.ScalarFP.Effects.ask .fullA64) (FpEffects.Effects.ask .fullA64) :=
  fun _ => rfl

public theorem effectsEq_markUnderflow :
    EffectsEq Forms.ScalarFP.Effects.markUnderflow FpEffects.Effects.markUnderflow :=
  fun _ => rfl

public theorem effectsEq_markTinyRound (b : Bool) :
    EffectsEq (Forms.ScalarFP.Effects.markTinyRound b) (FpEffects.Effects.markTinyRound b) :=
  fun _ => rfl

public theorem effectsEq_bump (site : Nat) {α : Type}
    {m₁ : Forms.ScalarFP.Effects α} {m₂ : FpEffects.Effects α} (hm : EffectsEq m₁ m₂) :
    EffectsEq (.bump site m₁) (.bump site m₂) := by
  intro k; dsimp only [Forms.ScalarFP.Effects.lower, FpEffects.Effects.lower]; rw [hm]

public theorem effectsEq_sample {α : Type} (site : Nat) (g : Undef α)
    (h1 : g.Pure) (hrec : site ∈ Forms.ScalarFP.arithmeticChoiceSites) (h2 : g.Safe) :
    EffectsEq (Forms.ScalarFP.Effects.sample site g h1 hrec)
      (FpEffects.Effects.sample site g h2) :=
  fun _ => rfl

public theorem effectsEq_signal (exc : ArmFull.FPExc) (fpcr : BitVec 64) :
    EffectsEq (Forms.ScalarFP.Effects.signal exc fpcr) (FpEffects.Effects.signal exc fpcr) :=
  fun _ => rfl

public theorem effectsEq_raise {α : Type} (e : ArmFull.exception) :
    EffectsEq (α := α) (.raise e) (.raise e) :=
  fun _ => rfl

public def toFormat : Forms.ScalarFP.Format → FpKit.Format
  | .half => .half
  | .single => .single
  | .double => .double

public theorem askMerging_eq (fpcr : IsaWitness.ModelIface.Model.Regs → BitVec 64)
    {k₁ k₂ : Bool → Prog} (hk : ∀ b, k₁ b = k₂ b) :
    Forms.ScalarFP.askMerging fpcr k₁ = FpKit.askMerging fpcr k₂ := by
  have h : k₁ = k₂ := funext hk
  subst h
  rfl

public theorem calculation_eq {α : Type} (fmt : Forms.ScalarFP.Format) (dst mergeSource : Fin 32)
    (op₁ op₂ : IsaWitness.ModelIface.Model.Regs → α) (hop : op₁ = op₂)
    (a₁ : α → BitVec 64 → Forms.ScalarFP.Effects (BitVec fmt.bits))
    (a₂ : α → BitVec 64 → FpEffects.Effects (BitVec (toFormat fmt).bits))
    (ha : ∀ x ctrl k, (a₁ x ctrl).lower k =
      (a₂ x ctrl).lower (fun v => k (by cases fmt <;> exact v))) :
    Forms.ScalarFP.calculation fmt dst mergeSource op₁ a₁ =
    FpExecution.calculation (toFormat fmt) dst mergeSource op₂ a₂ := by
  subst hop
  cases fmt <;> (
    unfold Forms.ScalarFP.calculation Forms.ScalarFP.accumulate
      FpExecution.calculation FpExecution.accumulate toFormat
    apply congrArg IsaWitness.Std.SimdAccess.checkFpen
    apply congrArg (Prog.peek op₁); funext args
    rw [show Forms.ScalarFP.fpcrAt = FpKit.fpcrAt from rfl]
    apply congrArg (Prog.peek FpKit.fpcrAt); funext fpcr
    apply askMerging_eq; intro merge
    cases merge
    · dsimp only [↓reduceIte, Bool.false_eq_true]
      apply congrArg (Prog.peek FpKit.fpcrAt); funext current
      exact ha args current _
    · dsimp only [↓reduceIte]
      apply congrArg (Prog.peek _); funext seed
      apply congrArg (Prog.peek FpKit.fpcrAt); funext current
      exact ha args current _)


public theorem effectsEq_ite {α : Type} {c : Prop} [Decidable c]
    {t₁ e₁ : Forms.ScalarFP.Effects α} {t₂ e₂ : FpEffects.Effects α}
    (ht : c → EffectsEq t₁ t₂) (he : ¬c → EffectsEq e₁ e₂) :
    EffectsEq (if c then t₁ else e₁) (if c then t₂ else e₂) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

public theorem effectsEq_dite {α : Type} {c : Prop} [Decidable c]
    {t₁ : c → Forms.ScalarFP.Effects α} {e₁ : ¬c → Forms.ScalarFP.Effects α}
    {t₂ : c → FpEffects.Effects α} {e₂ : ¬c → FpEffects.Effects α}
    (ht : ∀ h, EffectsEq (t₁ h) (t₂ h)) (he : ∀ h, EffectsEq (e₁ h) (e₂ h)) :
    EffectsEq (if h : c then t₁ h else e₁ h) (if h : c then t₂ h else e₂ h) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

public theorem effectsEq_seqRight {α β : Type}
    {m₁ : Forms.ScalarFP.Effects α} {m₂ : FpEffects.Effects α}
    {n₁ : Forms.ScalarFP.Effects β} {n₂ : FpEffects.Effects β}
    (hm : EffectsEq m₁ m₂) (hn : EffectsEq n₁ n₂) :
    EffectsEq (m₁ *> n₁) (m₂ *> n₂) :=
  effectsEq_bind hm (fun _ => hn)


public theorem effectsEq_map {α β : Type} (f : α → β)
    {m₁ : Forms.ScalarFP.Effects α} {m₂ : FpEffects.Effects α} (hm : EffectsEq m₁ m₂) :
    EffectsEq (f <$> m₁) (f <$> m₂) :=
  effectsEq_bind hm (fun a => effectsEq_pure (f a))

public theorem effectsEq_prod_cases {α β γ : Type} (p : α × β)
    {f₁ : α → β → Forms.ScalarFP.Effects γ} {f₂ : α → β → FpEffects.Effects γ}
    (hf : ∀ a b, EffectsEq (f₁ a b) (f₂ a b)) :
    EffectsEq (match p with | (a, b) => f₁ a b) (match p with | (a, b) => f₂ a b) := by
  cases p; exact hf _ _

public theorem effectsEq_option_cases {α γ : Type} (o : Option α)
    {n₁ : Forms.ScalarFP.Effects γ} {n₂ : FpEffects.Effects γ}
    {s₁ : α → Forms.ScalarFP.Effects γ} {s₂ : α → FpEffects.Effects γ}
    (hn : EffectsEq n₁ n₂) (hs : ∀ a, EffectsEq (s₁ a) (s₂ a)) :
    EffectsEq (match o with | none => n₁ | some a => s₁ a)
      (match o with | none => n₂ | some a => s₂ a) := by
  cases o
  · exact hn
  · exact hs _


public def EarlyEq {r α : Type}
    (m₁ : Forms.ScalarFP.Early r α) (m₂ : FpBounds.Early r α) : Prop :=
  EffectsEq (ExceptT.run m₁) (ExceptT.run m₂)

public theorem earlyEq_pure {r α : Type} (a : α) :
    EarlyEq (r := r) (pure a) (pure a) :=
  effectsEq_pure (Except.ok a)

public theorem earlyEq_exit {r α : Type} (v : r) :
    EarlyEq (α := α) (Forms.ScalarFP.Early.exit v) (FpBounds.Early.exit v) :=
  effectsEq_pure (Except.error v)

public theorem earlyEq_lift {r α : Type}
    {m₁ : Forms.ScalarFP.Effects α} {m₂ : FpEffects.Effects α} (hm : EffectsEq m₁ m₂) :
    EarlyEq (r := r) (Forms.ScalarFP.Early.lift m₁) (FpBounds.Early.lift m₂) :=
  effectsEq_map Except.ok hm

public theorem earlyEq_bind {r α β : Type}
    {m₁ : Forms.ScalarFP.Early r α} {m₂ : FpBounds.Early r α}
    {f₁ : α → Forms.ScalarFP.Early r β} {f₂ : α → FpBounds.Early r β}
    (hm : EarlyEq m₁ m₂) (hf : ∀ a, EarlyEq (f₁ a) (f₂ a)) :
    EarlyEq (m₁ >>= f₁) (m₂ >>= f₂) := by
  apply effectsEq_bind hm
  intro x; cases x with
  | error e => exact effectsEq_pure (Except.error e)
  | ok a => exact hf a

public theorem earlyEq_seqRight {r α β : Type}
    {m₁ : Forms.ScalarFP.Early r α} {m₂ : FpBounds.Early r α}
    {n₁ : Forms.ScalarFP.Early r β} {n₂ : FpBounds.Early r β}
    (hm : EarlyEq m₁ m₂) (hn : EarlyEq n₁ n₂) :
    EarlyEq (m₁ *> n₁) (m₂ *> n₂) :=
  earlyEq_bind hm (fun _ => hn)

public theorem earlyEq_map {r α β : Type} (f : α → β)
    {m₁ : Forms.ScalarFP.Early r α} {m₂ : FpBounds.Early r α} (hm : EarlyEq m₁ m₂) :
    EarlyEq (f <$> m₁) (f <$> m₂) :=
  earlyEq_bind hm (fun a => earlyEq_pure (f a))

public theorem earlyEq_ite {r α : Type} {c : Prop} [Decidable c]
    {t₁ e₁ : Forms.ScalarFP.Early r α} {t₂ e₂ : FpBounds.Early r α}
    (ht : c → EarlyEq t₁ t₂) (he : ¬c → EarlyEq e₁ e₂) :
    EarlyEq (if c then t₁ else e₁) (if c then t₂ else e₂) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

public theorem earlyEq_dite {r α : Type} {c : Prop} [Decidable c]
    {t₁ : c → Forms.ScalarFP.Early r α} {e₁ : ¬c → Forms.ScalarFP.Early r α}
    {t₂ : c → FpBounds.Early r α} {e₂ : ¬c → FpBounds.Early r α}
    (ht : ∀ h, EarlyEq (t₁ h) (t₂ h)) (he : ∀ h, EarlyEq (e₁ h) (e₂ h)) :
    EarlyEq (if h : c then t₁ h else e₁ h) (if h : c then t₂ h else e₂ h) := by
  split
  · exact ht ‹_›
  · exact he ‹_›

public theorem earlyEq_close {r : Type}
    {m₁ : Forms.ScalarFP.Early r r} {m₂ : FpBounds.Early r r} (hm : EarlyEq m₁ m₂) :
    EffectsEq (Forms.ScalarFP.Early.close m₁) (FpBounds.Early.close m₂) := by
  unfold Forms.ScalarFP.Early.close FpBounds.Early.close
  apply effectsEq_bind hm
  intro x; cases x <;> exact effectsEq_pure _

public theorem eodW_testRegs_feat (bti : Bool) (f : ArmFull.Feature) (y n : Prog) (s : State) :
    (IsaWitness.Std.EodCases.eodW bti (IsaWitness.Std.SimdAccess.testRegs
      (fun r => featureAt r f) y n)).run s =
    (IsaWitness.Std.SimdAccess.testRegs (fun r => featureAt r f)
      (IsaWitness.Std.EodCases.eodW bti y) (IsaWitness.Std.EodCases.eodW bti n)).run s := by
  cases bti
  · rfl
  · cases h : featureAt s.regs f <;>
      cases h2 : IsaWitness.Std.btiFault s <;>
      simp only [IsaWitness.Std.EodCases.eodW, IsaWitness.Std.EodCases.bteCall,
        IsaWitness.Std.SimdAccess.testRegs, Prog.run, Call.run, Exc.run,
        bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        pure, EStateM.pure, h, h2, Bool.false_eq_true, ↓reduceIte]
    all_goals
      obtain ⟨e, t, hErr⟩ :=
        (inferInstance : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts).ae_bte
          (IsaWitness.Std.pcBits s) |>.err s
      simp only [hErr]


public theorem forms_lower_refine {α : Type} {p : α → Prop} (m : Forms.ScalarFP.Effects α)
    (h : m.Returns p) (k : Subtype p → Prog) (g : α → Prog)
    (hg : ∀ a (ha : p a), k ⟨a, ha⟩ = g a) :
    (m.refineResult h).lower k = m.lower g := by
  induction m with
  | pure a => exact hg a h
  | alternate next ih =>
    dsimp only [Forms.ScalarFP.Effects.refineResult, Forms.ScalarFP.Effects.lower]
    congr 1; funext b; exact ih b (h b)
  | query c next ih =>
    cases c <;> (
      dsimp only [Forms.ScalarFP.Effects.refineResult, Forms.ScalarFP.Effects.lower,
        Forms.ScalarFP.ControlQuery.lower]
      try exact ih false (h false)
      try (congr 1; funext b; exact ih b (h b)))
  | ufc next ih =>
    dsimp only [Forms.ScalarFP.Effects.refineResult, Forms.ScalarFP.Effects.lower]
    rw [ih h]
  | tinyRound fpexc next ih =>
    cases fpexc <;> (
      dsimp only [Forms.ScalarFP.Effects.refineResult, Forms.ScalarFP.Effects.lower]
      rw [ih h])
  | bump site next ih =>
    dsimp only [Forms.ScalarFP.Effects.refineResult, Forms.ScalarFP.Effects.lower]
    rw [ih h]
  | choose site gen pd rec next ih =>
    dsimp only [Forms.ScalarFP.Effects.refineResult, Forms.ScalarFP.Effects.lower]
    congr 1; funext b; exact ih b (h b)
  | fpException exc fpcr next ih =>
    dsimp only [Forms.ScalarFP.Effects.refineResult, Forms.ScalarFP.Effects.lower]
    rw [ih h]
  | raise e => rfl

public theorem iface_lower_refine {α : Type} {p : α → Prop} (m : FpEffects.Effects α)
    (h : m.Returns p) (k : Subtype p → Prog) (g : α → Prog)
    (hg : ∀ a (ha : p a), k ⟨a, ha⟩ = g a) :
    (m.refineResult h).lower k = m.lower g := by
  induction m with
  | pure a => exact hg a h
  | alternate next ih =>
    dsimp only [FpEffects.Effects.refineResult, FpEffects.Effects.lower]
    congr 1; funext b; exact ih b (h b)
  | query c next ih =>
    cases c <;> (
      dsimp only [FpEffects.Effects.refineResult, FpEffects.Effects.lower,
        FpEffects.ControlQuery.lower]
      try exact ih false (h false)
      try (congr 1; funext b; exact ih b (h b)))
  | ufc next ih =>
    dsimp only [FpEffects.Effects.refineResult, FpEffects.Effects.lower]
    rw [ih h]
  | tinyRound fpexc next ih =>
    cases fpexc <;> (
      dsimp only [FpEffects.Effects.refineResult, FpEffects.Effects.lower]
      rw [ih h])
  | bump site next ih =>
    dsimp only [FpEffects.Effects.refineResult, FpEffects.Effects.lower]
    rw [ih h]
  | choose site gen pd next ih =>
    dsimp only [FpEffects.Effects.refineResult, FpEffects.Effects.lower]
    congr 1; funext b; exact ih b (h b)
  | fpException exc fpcr next ih =>
    dsimp only [FpEffects.Effects.refineResult, FpEffects.Effects.lower]
    rw [ih h]
  | raise e => rfl

public theorem effectsEq_refine_bind {α β : Type} {P₁ P₂ : α → Prop}
    {m₁ : Forms.ScalarFP.Effects α} {m₂ : FpEffects.Effects α}
    {h₁ : m₁.Returns P₁} {h₂ : m₂.Returns P₂}
    {f₁ : Subtype P₁ → Forms.ScalarFP.Effects β} {f₂ : Subtype P₂ → FpEffects.Effects β}
    (hm : EffectsEq m₁ m₂)
    (hP : ∀ a, P₁ a ↔ P₂ a)
    (hf : ∀ a (p₁ : P₁ a) (p₂ : P₂ a), EffectsEq (f₁ ⟨a, p₁⟩) (f₂ ⟨a, p₂⟩)) :
    EffectsEq (m₁.refineResult h₁ >>= f₁) (m₂.refineResult h₂ >>= f₂) := by
  intro k
  change ((m₁.refineResult h₁).bind f₁).lower k = ((m₂.refineResult h₂).bind f₂).lower k
  rw [forms_lower_bind, iface_lower_bind]
  let g : α → Prog := fun a =>
    @dite _ (P₁ a) (Classical.propDecidable _) (fun h => (f₁ ⟨a, h⟩).lower k) (fun _ => .done)
  rw [forms_lower_refine m₁ h₁ _ g (fun a ha => by simp only [g, ha, ↓reduceDIte])]
  rw [iface_lower_refine m₂ h₂ _ g (fun a ha => by
    have h1 : P₁ a := (hP a).2 ha
    simp only [g, h1, ↓reduceDIte]
    exact (hf a h1 ha k).symm)]
  exact hm g

public theorem unpack_post_iff {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (a : ArmFull.FPType × BitVec 1 × real) :
    (a.1 = .FPType_Nonzero → a.2.2 ≠ IsaWitness.ModelIface.Model.SailReal.zero ∧
      Nonempty (Forms.ScalarFP.BoundedRatio 2048 a.2.2)) ↔
    (a.1 = .FPType_Nonzero → a.2.2 ≠ IsaWitness.ModelIface.Model.SailReal.zero ∧
      Nonempty (FpBounds.BoundedRatio 2048 a.2.2)) := by
  constructor <;> intro h hnz <;> obtain ⟨hne, hr⟩ := h hnz <;> refine ⟨hne, hr.elim fun b => ⟨?_⟩⟩
  · exact ⟨b.numerator, b.denominator, b.positive, b.numerator_fits, b.denominator_fits,
      b.represents⟩
  · exact ⟨b.numerator, b.denominator, b.positive, b.numerator_fits, b.denominator_fits,
      b.represents⟩

end IsaWitness.Release.FormsStep.ScalarFpKit
