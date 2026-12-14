/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Table.Data
public import IsaWitness.Forms.Common.Data1
public import IsaWitness.Base.Interface.Classify
public import IsaWitness.Base.Interface.Enum

/-!
# Cheap-shape table proofs for `lawful_fp`, `invisible_sub`, `covers`, and `sat` (D909)

Discharges 4 `FormValid` fields across all 774 forms in `Forms.Export.data` in a single
module via `decide +kernel` over `allForms` + one generic `BtiStep.readyState` soundness
lemma (zero per-family modules).
-/

set_option autoImplicit false
namespace IsaWitness.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface IsaWitness.Forms.Impl

private theorem allForms_mem (f : Form) : f ∈ allForms := by
  have hlt : f.ctorIdx < 786 := by cases f <;> decide
  have hmap : allForms.map Form.ctorIdx = List.range 786 := by decide +kernel
  have h : f.ctorIdx ∈ allForms.map Form.ctorIdx := hmap ▸ List.mem_range.2 hlt
  obtain ⟨g, hg, heq⟩ := List.mem_map.1 h
  have : g = f := by
    have h1 := Form.ofNat_ctorIdx g
    have h2 := Form.ofNat_ctorIdx f
    rw [heq] at h1
    exact h1.symm.trans h2
  exact this ▸ hg

private def isBtiAtom (b : Bool) : Atom → Bool
  | .feature .FEAT_BTI b' => b == b'
  | _ => false

private theorem isBtiAtom_eq {b : Bool} {a : Atom} (h : isBtiAtom b a = true) :
    a = .feature .FEAT_BTI b := by
  cases a with
  | feature ft b' =>
    cases ft <;> simp only [isBtiAtom] at h
    · cases h
    all_goals try cases h
    have hb : b = b' := beq_iff_eq.1 h
    subst hb; rfl
  | _ => cases h

private def isBtiCases {F : Type} (cs : List (Case F)) : Bool :=
  match cs with
  | [c0, c1] =>
    match c0.ctx, c1.ctx with
    | [a0], [a1] => isBtiAtom false a0 && isBtiAtom true a1
    | _, _ => false
  | _ => false

private noncomputable def checkBasic (f : Form) : Bool :=
  match Export.data f with
  | none => true
  | some d =>
    (!d.lawful || f.isFP) &&
    d.invisible.all (fun i => d.choices.contains i) &&
    isBtiCases d.cases &&
    decide (f.seeFloor.getD (-1) < f.seeIndex)

private theorem checkBasic_all : allForms.all checkBasic = true := by
  decide +kernel

private theorem checkBasic_of_some {f : Form} {d : FormData f} (hd : Export.data f = some d) :
    (!d.lawful || f.isFP) = true ∧
    d.invisible.all (fun i => d.choices.contains i) = true ∧
    isBtiCases d.cases = true ∧
    f.seeFloor.getD (-1) < f.seeIndex := by
  have h := List.all_eq_true.1 checkBasic_all f (allForms_mem f)
  unfold checkBasic at h
  rw [hd] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-! ## `readyStateSee` for `sat` (handles both `seeFloor = none` and `seeFloor = some k`) -/

private noncomputable def readyStateSee (bti : Bool) (see : Int) : State :=
  let s := BtiStep.readyState bti
  { s with regs := Model.Register.SEE.set see s.regs }

private theorem featVec_get (bti : Bool) (f : Model.Feature)
    (hf : Sail.Int.toNatChecked (Model.num_of_Feature f) < 259) :
    (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature f)]! =
      if Sail.Int.toNatChecked (Model.num_of_Feature f) =
          Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_BTI) then bti
      else !BtiStep.aa32Above (Sail.Int.toNatChecked (Model.num_of_Feature f)) := by
  rw [getElem!_pos (BtiStep.featVec bti) _ hf]
  simp only [BtiStep.featVec, Vector.getElem_ofFn]

private theorem readySee_bti (bti : Bool) (see : Int) :
    featureAt (readyStateSee bti see).regs .FEAT_BTI = bti := by
  show (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_BTI)]! = bti
  rw [featVec_get bti _ (by decide)]
  simp

private theorem readySee_aa64 (bti : Bool) (see : Int) :
    featureAt (readyStateSee bti see).regs .FEAT_AA64EL0 = true := by
  show (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_AA64EL0)]! = true
  rw [featVec_get bti _ (by decide), ite_eq_right (by decide)]
  decide

private theorem readySee_off (bti : Bool) (see : Int) (f : Model.Feature)
    (hf : Sail.Int.toNatChecked (Model.num_of_Feature f) < 259)
    (h : Sail.Int.toNatChecked (Model.num_of_Feature f) ≠
        Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_BTI) ∧
      BtiStep.aa32Above (Sail.Int.toNatChecked (Model.num_of_Feature f)) = true) :
    featureAt (readyStateSee bti see).regs f = false := by
  show (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature f)]! = false
  rw [featVec_get bti _ hf, ite_eq_right h.1, h.2]
  rfl

private theorem readySee_on (bti : Bool) (see : Int) (f : Model.Feature)
    (hf : Sail.Int.toNatChecked (Model.num_of_Feature f) < 259)
    (h : Sail.Int.toNatChecked (Model.num_of_Feature f) ≠
        Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_BTI) ∧
      BtiStep.aa32Above (Sail.Int.toNatChecked (Model.num_of_Feature f)) = false) :
    featureAt (readyStateSee bti see).regs f = true := by
  show (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature f)]! = true
  rw [featVec_get bti _ hf, ite_eq_right h.1, h.2]
  rfl

private theorem readySee_ready (f : Form) (hidx : f.seeFloor.getD (-1) < f.seeIndex) (bti : Bool) :
    UserReady f (readyStateSee bti (f.seeFloor.getD (-1))) where
  el0 := rfl
  aarch64 := rfl
  aa64el0 := readySee_aa64 bti _
  seeLt := by
    change f.seeFloor.getD (-1) < f.seeIndex
    exact hidx
  seeGe := by
    intro k hk
    change k ≤ f.seeFloor.getD (-1)
    rw [hk]
    exact Int.le_refl k
  noAArch32Above :=
    ⟨readySee_off bti _ _ (by decide) (by decide),
     readySee_off bti _ _ (by decide) (by decide),
     readySee_off bti _ _ (by decide) (by decide)⟩
  implementationParameters := by
    have hm : (readyStateSee bti (f.seeFloor.getD (-1))).regs.bank_Int
        .__max_implemented_smeveclen = 128 := rfl
    have hv : (readyStateSee bti (f.seeFloor.getD (-1))).regs.bank_Int
        .__max_implemented_sveveclen = 128 := rfl
    by_cases h : featureAt (readyStateSee bti (f.seeFloor.getD (-1))).regs .FEAT_SME_FA64 = true <;>
      simp [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, hm, hv,
        ValidImplementedVectorLength, h]
  securityEncoding := by
    intro _
    have h3 : featureAt (readyStateSee bti (f.seeFloor.getD (-1))).regs .FEAT_AA64EL3 = true :=
      readySee_on bti _ _ (by decide) (by decide)
    have hs : featureAt (readyStateSee bti (f.seeFloor.getD (-1))).regs .FEAT_SEL2 = true :=
      readySee_on bti _ _ (by decide) (by decide)
    have hscr : Model.Register.SCR_EL3.get (readyStateSee bti (f.seeFloor.getD (-1))).regs =
        Model.Register.SCR_EL3.get (default : Model.Regs) := rfl
    simp only [effectiveSCR_EL3_NS, rmeEL3, h3, hs, hscr, Bool.true_or, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Bool.and_false]
    right; right
    constructor <;> first | trivial | rfl | decide
  census := by
    have on : ∀ ft : Model.Feature, Sail.Int.toNatChecked (Model.num_of_Feature ft) < 259 →
        (Sail.Int.toNatChecked (Model.num_of_Feature ft) ≠
            Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_BTI) ∧
          BtiStep.aa32Above (Sail.Int.toNatChecked (Model.num_of_Feature ft)) = false) →
        featureAt (readyStateSee bti (f.seeFloor.getD (-1))).regs ft = true :=
      readySee_on bti (f.seeFloor.getD (-1))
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
        hXS, implies_true, true_implies, and_self]
    · exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨by change (0 : Int) ≤ 0; decide, by change (0 : Int) ≤ 31; decide⟩
    · change (48 : Int) ∈ [32, 36, 40, 42, 44, 48, 52, 56]; decide
    · exact ⟨by change 4 * 2 ^ (4 : Nat) ≤ 2048; decide,
        by change 16 ≤ 4 * 2 ^ (4 : Nat); decide⟩
    · intro _; change (0x40#8 : BitVec 8) ∈ [0x08#8, 0x10#8, 0x20#8, 0x40#8]; decide
    · intro _ h
      have hgp : Model.Register.GPCCR_EL3.get (readyStateSee bti (f.seeFloor.getD (-1))).regs =
          0#64 := rfl
      rw [hgp] at h; exact absurd h (by decide)

/-! ## Exported table-wide theorems (774/774) -/

public section

theorem Export.lawful_fp (f : Form) (d : FormData f) (hd : Export.data f = some d)
    (hl : d.lawful = true) : f.isFP = true := by
  have h := (checkBasic_of_some hd).1
  simp [hl] at h
  exact h

theorem Export.invisible_sub (f : Form) (d : FormData f) (hd : Export.data f = some d)
    (i : Nat) (hi : i ∈ d.invisible) : i ∈ d.choices := by
  have h := List.all_eq_true.1 (checkBasic_of_some hd).2.1 i hi
  exact List.contains_iff_mem.1 h

theorem Export.covers (f : Form) (d : FormData f) (hd : Export.data f = some d)
    (s : State) (_ : UserReady f s) : ∃ c ∈ d.cases, c.ctx.Holds s.regs := by
  have hb := (checkBasic_of_some hd).2.2.1
  rcases hcs : d.cases with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩
  · simp [isBtiCases, hcs] at hb
  · simp [isBtiCases, hcs] at hb
  · simp only [isBtiCases, hcs] at hb
    rcases hc0 : c0.ctx with _ | ⟨a0, _ | _⟩ <;> rcases hc1 : c1.ctx with _ | ⟨a1, _ | _⟩ <;>
      simp only [hc0, hc1] at hb <;> try cases hb
    simp only [Bool.and_eq_true] at hb
    have ha0 := isBtiAtom_eq hb.1
    have ha1 := isBtiAtom_eq hb.2
    cases hfeat : featureAt s.regs .FEAT_BTI
    · refine ⟨c0, by simp, ?_⟩
      intro a ha; simp only [hc0, List.mem_singleton] at ha; subst ha
      simp [ha0, Atom.holds, hfeat]
    · refine ⟨c1, by simp, ?_⟩
      intro a ha; simp only [hc1, List.mem_singleton] at ha; subst ha
      simp [ha1, Atom.holds, hfeat]
  · simp [isBtiCases, hcs] at hb

theorem Export.sat (f : Form) (d : FormData f) (hd : Export.data f = some d)
    (c : Case d.Fields) (hc : c ∈ d.cases) : ∃ s : State, UserReady f s ∧ c.ctx.Holds s.regs := by
  have ⟨_, _, hb, hidx⟩ := checkBasic_of_some hd
  rcases hcs : d.cases with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩
  · simp [isBtiCases, hcs] at hb
  · simp [isBtiCases, hcs] at hb
  · simp only [isBtiCases, hcs] at hb
    rcases hc0 : c0.ctx with _ | ⟨a0, _ | _⟩ <;> rcases hc1 : c1.ctx with _ | ⟨a1, _ | _⟩ <;>
      simp only [hc0, hc1] at hb <;> try cases hb
    simp only [Bool.and_eq_true] at hb
    have ha0 := isBtiAtom_eq hb.1
    have ha1 := isBtiAtom_eq hb.2
    rw [hcs] at hc
    rcases List.mem_cons.1 hc with rfl | hc
    · refine ⟨readyStateSee false (f.seeFloor.getD (-1)), readySee_ready f hidx false, ?_⟩
      intro a ha; simp only [hc0, List.mem_singleton] at ha; subst ha
      simp [ha0, Atom.holds, readySee_bti]
    rcases List.mem_cons.1 hc with rfl | hc
    · refine ⟨readyStateSee true (f.seeFloor.getD (-1)), readySee_ready f hidx true, ?_⟩
      intro a ha; simp only [hc1, List.mem_singleton] at ha; subst ha
      simp [ha1, Atom.holds, readySee_bti]
    cases hc
  · simp [isBtiCases, hcs] at hb

end

end IsaWitness.Forms
