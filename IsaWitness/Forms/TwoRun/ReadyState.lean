/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Common.Data3

/-!
# `Forms.TwoRun.ReadyState`: the inventory ready state is `UserReady` (D1634)

Public restatement, at Forms level, of the facts `Forms.System.Missing11Extra` proves privately
about `BtiStep.readyState` (EL0, AArch64, every non-AArch32 feature implemented except possibly
BTI), so the two-run witness can build on it without importing the model-proof layer.
-/

public section
set_option autoImplicit false
namespace IsaWitness.Forms.TwoRun.ReadyState
open IsaWitness.Std IsaWitness.ModelIface IsaWitness.Forms.Impl

theorem featVec_get (bti : Bool) (f : Model.Feature)
    (hf : Sail.Int.toNatChecked (Model.num_of_Feature f) < 259) :
    (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature f)]! =
      if Sail.Int.toNatChecked (Model.num_of_Feature f) =
          Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_BTI) then bti
      else !BtiStep.aa32Above (Sail.Int.toNatChecked (Model.num_of_Feature f)) := by
  rw [getElem!_pos (BtiStep.featVec bti) _ hf]
  simp only [BtiStep.featVec, Vector.getElem_ofFn]

theorem readyState_bti (bti : Bool) :
    featureAt (BtiStep.readyState bti).regs .FEAT_BTI = bti := by
  show (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_BTI)]! = bti
  rw [featVec_get bti _ (by decide)]
  simp

theorem readyState_aa64 (bti : Bool) :
    featureAt (BtiStep.readyState bti).regs .FEAT_AA64EL0 = true := by
  show (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_AA64EL0)]! = true
  rw [featVec_get bti _ (by decide), if_neg (by decide)]
  decide

theorem readyState_off (bti : Bool) (f : Model.Feature)
    (hf : Sail.Int.toNatChecked (Model.num_of_Feature f) < 259)
    (h : Sail.Int.toNatChecked (Model.num_of_Feature f) ≠
        Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_BTI) ∧
      BtiStep.aa32Above (Sail.Int.toNatChecked (Model.num_of_Feature f)) = true) :
    featureAt (BtiStep.readyState bti).regs f = false := by
  show (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature f)]! = false
  rw [featVec_get bti _ hf, if_neg h.1, h.2]
  rfl

theorem readyState_on (bti : Bool) (f : Model.Feature)
    (hf : Sail.Int.toNatChecked (Model.num_of_Feature f) < 259)
    (h : Sail.Int.toNatChecked (Model.num_of_Feature f) ≠
        Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_BTI) ∧
      BtiStep.aa32Above (Sail.Int.toNatChecked (Model.num_of_Feature f)) = false) :
    featureAt (BtiStep.readyState bti).regs f = true := by
  show (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature f)]! = true
  rw [featVec_get bti _ hf, if_neg h.1, h.2]
  rfl

theorem readyState_securityEncoding (bti : Bool) :
    SecurityEncodingValid (BtiStep.readyState bti).regs := by
  intro _
  have h3 : featureAt (BtiStep.readyState bti).regs .FEAT_AA64EL3 = true :=
    readyState_on bti _ (by decide) (by decide)
  have hs : featureAt (BtiStep.readyState bti).regs .FEAT_SEL2 = true :=
    readyState_on bti _ (by decide) (by decide)
  have hscr : Model.Register.SCR_EL3.get (BtiStep.readyState bti).regs =
      Model.Register.SCR_EL3.get (default : Model.Regs) := rfl
  simp only [effectiveSCR_EL3_NS, rmeEL3, h3, hs, hscr, Bool.true_or, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Bool.and_false]
  right; right
  constructor <;> first | trivial | rfl | decide

theorem readyState_implementationParameters (bti : Bool) :
    ImplementationParametersWellFormed (BtiStep.readyState bti).regs := by
  have hm : (BtiStep.readyState bti).regs.bank_Int .__max_implemented_smeveclen = 128 := rfl
  have hv : (BtiStep.readyState bti).regs.bank_Int .__max_implemented_sveveclen = 128 := rfl
  by_cases h : featureAt (BtiStep.readyState bti).regs .FEAT_SME_FA64 = true <;>
    simp [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, hm, hv,
      ValidImplementedVectorLength, h]

theorem readyState_census (bti : Bool) : CensusReady (BtiStep.readyState bti).regs := by
  have on : ∀ f : Model.Feature, Sail.Int.toNatChecked (Model.num_of_Feature f) < 259 →
      (Sail.Int.toNatChecked (Model.num_of_Feature f) ≠
          Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_BTI) ∧
        BtiStep.aa32Above (Sail.Int.toNatChecked (Model.num_of_Feature f)) = false) →
      featureAt (BtiStep.readyState bti).regs f = true :=
    readyState_on bti
  have hLSE := on .FEAT_LSE (by decide) (by decide)
  have hHAF := on .FEAT_HAFDBS (by decide) (by decide)
  have hDF := on .FEAT_DoubleFault (by decide) (by decide)
  have hSEL2 := on .FEAT_SEL2 (by decide) (by decide)
  have hMTE2 := on .FEAT_MTE2 (by decide) (by decide)
  have hEL2 := on .FEAT_AA64EL2 (by decide) (by decide)
  have hLPA2 := on .FEAT_LPA2 (by decide) (by decide)
  have hD128 := on .FEAT_D128 (by decide) (by decide)
  have hMTX := on .FEAT_PAuth2 (by decide) (by decide)
  have hXS := on .FEAT_XS (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals
    simp (config := { decide := true }) only [DebugResourcesWellFormed, DebugCountOk,
      PmuCountersWellFormed, PAMaxWellFormed, ZeroBlockWellFormed, BrbeRecordsWellFormed,
      RmeDependencies, Res0WalkWellFormed, MairEncodingsWellFormed, MairByteOk, mairByte,
      GptConfigWellFormed, RealmEL2, hLSE, hHAF, hDF, hSEL2, hMTE2, hEL2, hLPA2, hD128, hMTX,
      hXS, Bool.true_eq_false, false_implies, implies_true, true_implies, and_true, true_and,
      and_self]
  · exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨by change (0 : Int) ≤ 0; decide, by change (0 : Int) ≤ 31; decide⟩
  · change (48 : Int) ∈ [32, 36, 40, 42, 44, 48, 52, 56]; decide
  · exact ⟨by change 4 * 2 ^ (4 : Nat) ≤ 2048; decide,
      by change 16 ≤ 4 * 2 ^ (4 : Nat); decide⟩
  · intro _; change (0x40#8 : BitVec 8) ∈ [0x08#8, 0x10#8, 0x20#8, 0x40#8]; decide
  · intro _ h; cases bti <;> exact absurd h (by decide)

theorem readyState_ready (f : Form) (hidx : -1 < f.seeIndex) (hfl : f.seeFloor = none)
    (bti : Bool) : UserReady f (BtiStep.readyState bti) where
  el0 := rfl
  aarch64 := rfl
  aa64el0 := readyState_aa64 bti
  seeLt := by
    change (-1 : Int) < f.seeIndex
    exact hidx
  seeGe := by intro k hk; rw [hfl] at hk; cases hk
  noAArch32Above :=
    ⟨readyState_off bti _ (by decide) (by decide),
     readyState_off bti _ (by decide) (by decide),
     readyState_off bti _ (by decide) (by decide)⟩
  implementationParameters := readyState_implementationParameters bti
  securityEncoding := readyState_securityEncoding bti
  census := readyState_census bti

end IsaWitness.Forms.TwoRun.ReadyState
