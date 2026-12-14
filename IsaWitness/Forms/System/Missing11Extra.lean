/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.System.Missing11
public import IsaWitness.Forms.Common.Data3

/-!
# Encoding, `sat`, and `reads_ok` for `Forms.System.Missing11` (D899)

Proves `encode_mask`, `encode_inj`, `encode_onto`, `sat`, and `reads_ok` for all 11 System forms
in `Forms.System.Missing11` (`dcps1/2/3`, `wfet`, `wfit`, `sys`, `sysl`, `sysp`, `mrs`,
`msr_reg`, `msr_imm`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.System.Missing11
open IsaWitness.Std IsaWitness.ModelIface IsaWitness.Forms.Impl

public structure ExtraValid {f : Form} (d : FormData f) : Prop where
  encode_mask : ∀ x, d.encode x &&& f.mask = f.value
  encode_inj : Function.Injective d.encode
  encode_onto : ∀ w, w &&& f.mask = f.value → (∀ c ∈ f.reserved, w &&& c.1 ≠ c.2) →
    ∃ x, d.encode x = w
  sat : ∀ c ∈ d.cases, ∃ s : State, UserReady f s ∧ c.ctx.Holds s.regs
  reads_ok : d.AllProgs (·.Reads d.reads)

/-! ## BitVec append helpers (kernel-pure, no bv_decide) -/

private theorem append_inj {m n : Nat} {a a' : BitVec m} {b b' : BitVec n}
    (h : a +++ b = a' +++ b') : a = a' ∧ b = b' := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have h1 := congrArg (·.getLsbD (n + i)) h
    simp only [BitVec.getLsbD_append, show ¬(n + i < n) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left] at h1
    exact h1
  · have h1 := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_append, hi, ↓reduceIte] at h1
    exact h1

private theorem eq_of_bits_lt {n : Nat} {a b : BitVec n}
    (h : ∀ i, i < n → a.getLsbD i = b.getLsbD i) : a = b :=
  BitVec.eq_of_getLsbD_eq h

private theorem getLsbD_eq_of_and {w m v : BitVec 32} (hw : w &&& m = v) (i : Nat)
    (hm : m.getLsbD i = true) : w.getLsbD i = v.getLsbD i := by
  have h := congrArg (·.getLsbD i) hw
  simp only [BitVec.getLsbD_and, hm, Bool.and_true] at h
  exact h


/-! ## `sat` via `BtiStep.readyState` -/

private theorem featVec_get (bti : Bool) (f : Model.Feature)
    (hf : Sail.Int.toNatChecked (Model.num_of_Feature f) < 259) :
    (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature f)]! =
      if Sail.Int.toNatChecked (Model.num_of_Feature f) =
          Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_BTI) then bti
      else !BtiStep.aa32Above (Sail.Int.toNatChecked (Model.num_of_Feature f)) := by
  rw [getElem!_pos (BtiStep.featVec bti) _ hf]
  simp only [BtiStep.featVec, Vector.getElem_ofFn]

private theorem readyState_bti (bti : Bool) :
    featureAt (BtiStep.readyState bti).regs .FEAT_BTI = bti := by
  show (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_BTI)]! = bti
  rw [featVec_get bti _ (by decide)]
  simp

private theorem readyState_aa64 (bti : Bool) :
    featureAt (BtiStep.readyState bti).regs .FEAT_AA64EL0 = true := by
  show (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_AA64EL0)]! = true
  rw [featVec_get bti _ (by decide), if_neg (by decide)]
  decide

private theorem readyState_off (bti : Bool) (f : Model.Feature)
    (hf : Sail.Int.toNatChecked (Model.num_of_Feature f) < 259)
    (h : Sail.Int.toNatChecked (Model.num_of_Feature f) ≠
        Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_BTI) ∧
      BtiStep.aa32Above (Sail.Int.toNatChecked (Model.num_of_Feature f)) = true) :
    featureAt (BtiStep.readyState bti).regs f = false := by
  show (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature f)]! = false
  rw [featVec_get bti _ hf, if_neg h.1, h.2]
  rfl

private theorem readyState_on (bti : Bool) (f : Model.Feature)
    (hf : Sail.Int.toNatChecked (Model.num_of_Feature f) < 259)
    (h : Sail.Int.toNatChecked (Model.num_of_Feature f) ≠
        Sail.Int.toNatChecked (Model.num_of_Feature .FEAT_BTI) ∧
      BtiStep.aa32Above (Sail.Int.toNatChecked (Model.num_of_Feature f)) = false) :
    featureAt (BtiStep.readyState bti).regs f = true := by
  show (BtiStep.featVec bti)[Sail.Int.toNatChecked (Model.num_of_Feature f)]! = true
  rw [featVec_get bti _ hf, if_neg h.1, h.2]
  rfl

private theorem readyState_securityEncoding (bti : Bool) :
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

private theorem readyState_implementationParameters (bti : Bool) :
    ImplementationParametersWellFormed (BtiStep.readyState bti).regs := by
  have hm : (BtiStep.readyState bti).regs.bank_Int .__max_implemented_smeveclen = 128 := rfl
  have hv : (BtiStep.readyState bti).regs.bank_Int .__max_implemented_sveveclen = 128 := rfl
  by_cases h : featureAt (BtiStep.readyState bti).regs .FEAT_SME_FA64 = true <;>
    simp [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, hm, hv,
      ValidImplementedVectorLength, h]

private theorem readyState_census (bti : Bool) : CensusReady (BtiStep.readyState bti).regs := by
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

private theorem readyState_ready (f : Form) (hidx : -1 < f.seeIndex) (hfl : f.seeFloor = none)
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

private theorem eodCases_sat {F : Type} (f : Form) (hidx : -1 < f.seeIndex)
    (hfl : f.seeFloor = none) (D : Bool → F → Prog) (see : Int) :
    ∀ c ∈ EodCases.cases D see [], ∃ s : State, UserReady f s ∧ c.ctx.Holds s.regs := by
  intro c hc
  have one (b : Bool) :
      ∃ s : State, UserReady f s ∧ (EodCases.caseB D see [] b).ctx.Holds s.regs := by
    refine ⟨BtiStep.readyState b, readyState_ready f hidx hfl b, ?_⟩
    intro a ha; simp only [EodCases.caseB, List.mem_singleton] at ha; subst ha
    simp [Atom.holds, readyState_bti]
  rcases List.mem_cons.1 hc with rfl | hc
  · exact one false
  rcases List.mem_cons.1 hc with rfl | hc
  · exact one true
  cases hc

/-! ## `reads_ok` helpers -/

private theorem eodCases_all {F : Type} {D : Bool → F → Prog} {see : Int} {P : Prog → Prop}
    (h : ∀ b x, P (BtiStep.decodePrefix see [] (D b x))) :
    ∀ c ∈ EodCases.cases D see [], ∀ (real : Type) [Model.SailReal real] (x : F),
      P (c.prog real x) := by
  intro c hc real _ x
  rcases List.mem_cons.1 hc with rfl | hc
  · exact h false x
  rcases List.mem_cons.1 hc with rfl | hc
  · exact h true x
  cases hc

private theorem haltedAt_agree {ls : List Loc}
    (h1 : Loc.bBitVec_32 ._EDSCR ∈ ls) (h2 : Loc.bBitVec_64 .MDCCSR_EL0 ∈ ls)
    (s s' : State) (ha : Agree ls s.regs s'.regs) : haltedAt s.regs = haltedAt s'.regs := by
  have e1 := agree_b32 ha ._EDSCR h1
  have e2 := agree_b64 ha .MDCCSR_EL0 h2
  simp only [haltedAt, BtiStep.edscr_get, BtiStep.mdccsr_get, e1, e2]

private theorem gprValue_agree (n : Nat) {ls : List Loc}
    (hg : ∀ i : Fin 31, Loc.gpr i ∈ ls) (r r' : Model.Regs) (ha : Agree ls r r') :
    Forms.Branch.Compare.gprValue n r = Forms.Branch.Compare.gprValue n r' := by
  unfold Forms.Branch.Compare.gprValue
  split
  · rename_i hn
    exact agree_gpr ha ⟨n, hn⟩ (hg ⟨n, hn⟩)
  · rfl

private theorem dcps_reads (target : BitVec 2) (b : Bool) :
    (debugChangeBody target b).Reads BtiStep.btiReads :=
  .test (haltedAt_agree (by decide) (by decide))
    (EodCases.eodW_reads (fun _ h => h) b (.call (fun _ _ _ => rfl) fun _ => .done))
    (EodCases.eodW_reads (fun _ h => h) b (.raise fun _ _ _ => rfl))

private theorem timedWait_bti : ∀ l ∈ BtiStep.btiReads, l ∈ timedWaitReads := by
  intro l hl
  unfold timedWaitReads
  exact List.mem_append_left _ (List.mem_append_right _ hl)

private theorem timedWait_reads (interrupt : Bool) (rd : BitVec 5) (b : Bool) :
    (Prog.test (fun s => featureAt s.regs .FEAT_WFxT)
      (EodCases.eodW b (timedWaitProg interrupt rd))
      (EodCases.eodW b undefinedExit)).Reads timedWaitReads := by
  refine .test (fun _ _ h => FeatureGate.feature_agree .FEAT_WFxT h (by decide)) ?_ ?_
  · refine EodCases.eodW_reads timedWait_bti b ?_
    refine .peek (gprValue_agree rd.toNat fun i => ?_) fun _ => ?_
    · unfold timedWaitReads
      exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
    · exact .test (haltedAt_agree (by decide) (by decide))
        (.choose fun skip => by
          cases skip with
          | false => exact .call (fun _ _ _ => rfl) fun _ => .done
          | true => exact .raise fun _ _ _ => rfl)
        (.call (fun _ _ _ => rfl) fun _ => .done)
  · exact EodCases.eodW_reads timedWait_bti b (.raise fun _ _ _ => rfl)

private theorem sysSeq_reads (c1 c2 : Call Unit) (b : Bool) :
    (EodCases.eodW b (sysSeq c1 c2)).Reads BtiStep.btiReads :=
  EodCases.eodW_reads (fun _ h => h) b
    (.call (fun _ _ _ => rfl) fun _ => .call (fun _ _ _ => rfl) fun _ => .done)

private theorem msrImm_bti : ∀ l ∈ BtiStep.btiReads, l ∈ MsrImmediate.data.reads :=
  fun _ h => List.mem_append_left _ (List.mem_append_left _ h)

private theorem msrImm_access : ∀ l ∈ SimdAccess.accessReads, l ∈ MsrImmediate.data.reads :=
  fun _ h => List.mem_append_left _ (List.mem_append_right _ h)

private theorem msrImm_feat : Loc.field .FeatureImpl ∈ MsrImmediate.data.reads :=
  msrImm_access _ (by decide)

private theorem msrImm_sctlr : Loc.bBitVec_64 .SCTLR_EL1 ∈ MsrImmediate.data.reads :=
  List.mem_append_right _ (List.mem_singleton_self _)

private theorem umaTrap_agree (r r' : Model.Regs) (h : Agree MsrImmediate.data.reads r r') :
    MsrImmediate.umaTrap r = MsrImmediate.umaTrap r' := by
  have hs : Model.Register.SCTLR_EL1.get r = Model.Register.SCTLR_EL1.get r' :=
    agree_b64 h .SCTLR_EL1 msrImm_sctlr
  exact congrArg (fun v => Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb v 9 9) == 0#1) hs

private theorem daif_reads (field : Model.PSTATEField) (crm : BitVec 4) :
    (MsrImmediate.daif field crm).Reads MsrImmediate.data.reads := by
  unfold MsrImmediate.daif
  have hwp : (MsrImmediate.writePState field crm).Reads MsrImmediate.data.reads :=
    .call (fun _ _ _ => rfl) fun _ => .done
  have htrap : (MsrImmediate.daifTrap field crm).Reads MsrImmediate.data.reads := by
    unfold MsrImmediate.daifTrap
    refine SimdAccess.askEL2_reads msrImm_access fun b => ?_
    cases b with
    | false => exact .call (fun _ _ _ => rfl) fun _ => hwp
    | true =>
      refine SimdAccess.testRegs_reads (fun r r' h => ?_)
        (.call (fun _ _ _ => rfl) fun _ => hwp)
        (.call (fun _ _ _ => rfl) fun _ => hwp)
      have hh : Model.Register.HCR_EL2.get r = Model.Register.HCR_EL2.get r' :=
        agree_b64 h .HCR_EL2 (msrImm_access _ (by decide))
      exact congrArg (fun v => Model._get_HCR_EL2_Type_TGE v == 1#1) hh
  refine SimdAccess.askHost_reads msrImm_access fun b => ?_
  cases b with
  | false => exact SimdAccess.testRegs_reads umaTrap_agree htrap hwp
  | true => exact htrap

private theorem featureGate_reads (feat : Model.Feature) (field : Model.PSTATEField)
    (crm : BitVec 4) :
    (MsrImmediate.featureGate feat field crm).Reads MsrImmediate.data.reads :=
  SimdAccess.testRegs_reads
    (fun _ _ h => FeatureGate.feature_agree feat h msrImm_feat)
    (.call (fun _ _ _ => rfl) fun _ => .done)
    (.raise fun _ _ _ => rfl)

/-! ## Generic encoding helpers for the 5 encoding shapes -/

private theorem dcps_enc_mask (k : BitVec 5) (val : BitVec 32)
    (hk : ∀ i < 5, k.getLsbD i = val.getLsbD i)
    (hmid : ∀ i < 21, 5 ≤ i → val.getLsbD i = false)
    (hhi : ∀ i < 32, 21 ≤ i → (1701#11).getLsbD (i - 21) = val.getLsbD i)
    (x : BitVec 16) : (1701#11 +++ x +++ k) &&& 0xFFE0001F#32 = val := by
  apply eq_of_bits_lt; intro i hi
  rw [BitVec.getLsbD_and]
  by_cases h1 : i < 5
  · have hm : (0xFFE0001F#32).getLsbD i = true :=
      (by decide : ∀ j < 5, (0xFFE0001F#32).getLsbD j = true) i h1
    simp only [BitVec.getLsbD_append, h1, ↓reduceIte, hm, Bool.and_true]
    exact hk i h1
  · by_cases h2 : i < 21
    · have hm : (0xFFE0001F#32).getLsbD i = false :=
        (by decide : ∀ j < 21, 5 ≤ j → (0xFFE0001F#32).getLsbD j = false) i h2 (by omega)
      simp only [hm, Bool.and_false, hmid i h2 (by omega)]
    · have hm : (0xFFE0001F#32).getLsbD i = true :=
        (by decide : ∀ j < 32, 21 ≤ j → (0xFFE0001F#32).getLsbD j = true) i hi (by omega)
      simp only [BitVec.getLsbD_append, h1, ↓reduceIte, hm, Bool.and_true,
        show ¬(i - 5 < 16) by omega, show i - 5 - 16 = i - 21 by omega]
      exact hhi i hi (by omega)

private theorem dcps_enc_onto (k : BitVec 5) (val : BitVec 32)
    (hk : ∀ i < 5, k.getLsbD i = val.getLsbD i)
    (hhi : ∀ i < 32, 21 ≤ i → (1701#11).getLsbD (i - 21) = val.getLsbD i)
    (w : BitVec 32) (hw : w &&& 0xFFE0001F#32 = val) :
    1701#11 +++ w.extractLsb' 5 16 +++ k = w := by
  apply eq_of_bits_lt; intro i hi
  by_cases h1 : i < 5
  · have hm : (0xFFE0001F#32).getLsbD i = true :=
      (by decide : ∀ j < 5, (0xFFE0001F#32).getLsbD j = true) i h1
    simp only [BitVec.getLsbD_append, h1, ↓reduceIte]
    rw [hk i h1, getLsbD_eq_of_and hw i hm]
  · by_cases h2 : i < 21
    · simp only [BitVec.getLsbD_append, ↓reduceIte, h1, show i - 5 < 16 by omega,
        BitVec.getLsbD_extractLsb', decide_eq_true, Bool.true_and, Nat.zero_add,
        show 5 + (i - 5) = i by omega]
    · have hm : (0xFFE0001F#32).getLsbD i = true :=
        (by decide : ∀ j < 32, 21 ≤ j → (0xFFE0001F#32).getLsbD j = true) i hi (by omega)
      simp only [BitVec.getLsbD_append, h1, ↓reduceIte, show ¬(i - 5 < 16) by omega,
        show i - 5 - 16 = i - 21 by omega]
      rw [hhi i hi (by omega), getLsbD_eq_of_and hw i hm]

private theorem wfx_enc_mask (pref : BitVec 27) (val : BitVec 32)
    (hlo : ∀ i < 5, val.getLsbD i = false)
    (hhi : ∀ i < 32, 5 ≤ i → pref.getLsbD (i - 5) = val.getLsbD i)
    (rd : BitVec 5) : (pref +++ rd) &&& 0xFFFFFFE0#32 = val := by
  apply eq_of_bits_lt; intro i hi
  rw [BitVec.getLsbD_and]
  by_cases h1 : i < 5
  · have hm : (0xFFFFFFE0#32).getLsbD i = false :=
      (by decide : ∀ j < 5, (0xFFFFFFE0#32).getLsbD j = false) i h1
    simp only [hm, Bool.and_false, hlo i h1]
  · have hm : (0xFFFFFFE0#32).getLsbD i = true :=
      (by decide : ∀ j < 32, 5 ≤ j → (0xFFFFFFE0#32).getLsbD j = true) i hi (by omega)
    simp only [BitVec.getLsbD_append, h1, ↓reduceIte, hm, Bool.and_true]
    exact hhi i hi (by omega)

private theorem wfx_enc_onto (pref : BitVec 27) (val : BitVec 32)
    (hhi : ∀ i < 32, 5 ≤ i → pref.getLsbD (i - 5) = val.getLsbD i)
    (w : BitVec 32) (hw : w &&& 0xFFFFFFE0#32 = val) :
    pref +++ w.extractLsb' 0 5 = w := by
  apply eq_of_bits_lt; intro i hi
  by_cases h1 : i < 5
  · simp only [BitVec.getLsbD_append, ↓reduceIte, h1, BitVec.getLsbD_extractLsb', decide_eq_true,
      Bool.true_and, Nat.zero_add]
  · have hm : (0xFFFFFFE0#32).getLsbD i = true :=
      (by decide : ∀ j < 32, 5 ≤ j → (0xFFFFFFE0#32).getLsbD j = true) i hi (by omega)
    simp only [BitVec.getLsbD_append, h1, ↓reduceIte]
    rw [hhi i hi (by omega), getLsbD_eq_of_and hw i hm]

private theorem sys_enc_mask (pref : BitVec 13) (val : BitVec 32)
    (hlo : ∀ i < 19, val.getLsbD i = false)
    (hhi : ∀ i < 32, 19 ≤ i → pref.getLsbD (i - 19) = val.getLsbD i)
    (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) :
    (pref +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFF80000#32 = val := by
  apply eq_of_bits_lt; intro i hi
  rw [BitVec.getLsbD_and]
  by_cases h1 : i < 19
  · have hm : (0xFFF80000#32).getLsbD i = false :=
      (by decide : ∀ j < 19, (0xFFF80000#32).getLsbD j = false) i h1
    simp only [hm, Bool.and_false, hlo i h1]
  · have hm : (0xFFF80000#32).getLsbD i = true :=
      (by decide : ∀ j < 32, 19 ≤ j → (0xFFF80000#32).getLsbD j = true) i hi (by omega)
    simp only [BitVec.getLsbD_append, show ¬(i < 5) by omega, show ¬(i - 5 < 3) by omega,
      show ¬(i - 5 - 3 < 4) by omega, show ¬(i - 5 - 3 - 4 < 4) by omega,
      show ¬(i - 5 - 3 - 4 - 4 < 3) by omega, ↓reduceIte, hm, Bool.and_true,
      show i - 5 - 3 - 4 - 4 - 3 = i - 19 by omega]
    exact hhi i hi (by omega)

private theorem sys_enc_onto (pref : BitVec 13) (val : BitVec 32)
    (hhi : ∀ i < 32, 19 ≤ i → pref.getLsbD (i - 19) = val.getLsbD i)
    (w : BitVec 32) (hw : w &&& 0xFFF80000#32 = val) :
    pref +++ w.extractLsb' 16 3 +++ w.extractLsb' 12 4 +++ w.extractLsb' 8 4 +++
      w.extractLsb' 5 3 +++ w.extractLsb' 0 5 = w := by
  apply eq_of_bits_lt; intro i hi
  by_cases h0 : i < 5
  · simp only [BitVec.getLsbD_append, ↓reduceIte, h0, BitVec.getLsbD_extractLsb', decide_eq_true,
      Bool.true_and, Nat.zero_add]
  · by_cases h1 : i < 8
    · simp only [BitVec.getLsbD_append, ↓reduceIte, h0, show i - 5 < 3 by omega,
        BitVec.getLsbD_extractLsb', decide_eq_true, Bool.true_and, Nat.zero_add,
        show 5 + (i - 5) = i by omega]
    · by_cases h2 : i < 12
      · simp only [BitVec.getLsbD_append, ↓reduceIte, h0, show ¬(i - 5 < 3) by omega,
          show i - 5 - 3 < 4 by omega, BitVec.getLsbD_extractLsb', decide_eq_true, Bool.true_and,
              Nat.zero_add,
          show 8 + (i - 5 - 3) = i by omega]
      · by_cases h3 : i < 16
        · simp only [BitVec.getLsbD_append, ↓reduceIte, h0, show ¬(i - 5 < 3) by omega,
            show ¬(i - 5 - 3 < 4) by omega, show i - 5 - 3 - 4 < 4 by omega,
            BitVec.getLsbD_extractLsb', decide_eq_true, Bool.true_and, Nat.zero_add,
                show 12 + (i - 5 - 3 - 4) = i by omega]
        · by_cases h4 : i < 19
          · simp only [BitVec.getLsbD_append, ↓reduceIte, h0, show ¬(i - 5 < 3) by omega,
              show ¬(i - 5 - 3 < 4) by omega, show ¬(i - 5 - 3 - 4 < 4) by omega,
              show i - 5 - 3 - 4 - 4 < 3 by omega, BitVec.getLsbD_extractLsb', decide_eq_true,
                  Bool.true_and, Nat.zero_add,
              show 16 + (i - 5 - 3 - 4 - 4) = i by omega]
          · have hm : (0xFFF80000#32).getLsbD i = true :=
              (by decide : ∀ j < 32, 19 ≤ j → (0xFFF80000#32).getLsbD j = true) i hi (by omega)
            simp only [BitVec.getLsbD_append, h0, show ¬(i - 5 < 3) by omega,
              show ¬(i - 5 - 3 < 4) by omega, show ¬(i - 5 - 3 - 4 < 4) by omega,
              show ¬(i - 5 - 3 - 4 - 4 < 3) by omega, ↓reduceIte,
              show i - 5 - 3 - 4 - 4 - 3 = i - 19 by omega]
            rw [hhi i hi (by omega), getLsbD_eq_of_and hw i hm]

private theorem sysreg_enc_mask (pref : BitVec 12) (val : BitVec 32)
    (hlo : ∀ i < 20, val.getLsbD i = false)
    (hhi : ∀ i < 32, 20 ≤ i → pref.getLsbD (i - 20) = val.getLsbD i)
    (o0 : BitVec 1) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) :
    (pref +++ o0 +++ op1 +++ crn +++ crm +++ op2 +++ rt) &&& 0xFFF00000#32 = val := by
  apply eq_of_bits_lt; intro i hi
  rw [BitVec.getLsbD_and]
  by_cases h1 : i < 20
  · have hm : (0xFFF00000#32).getLsbD i = false :=
      (by decide : ∀ j < 20, (0xFFF00000#32).getLsbD j = false) i h1
    simp only [hm, Bool.and_false, hlo i h1]
  · have hm : (0xFFF00000#32).getLsbD i = true :=
      (by decide : ∀ j < 32, 20 ≤ j → (0xFFF00000#32).getLsbD j = true) i hi (by omega)
    simp only [BitVec.getLsbD_append, show ¬(i < 5) by omega, show ¬(i - 5 < 3) by omega,
      show ¬(i - 5 - 3 < 4) by omega, show ¬(i - 5 - 3 - 4 < 4) by omega,
      show ¬(i - 5 - 3 - 4 - 4 < 3) by omega, show ¬(i - 5 - 3 - 4 - 4 - 3 < 1) by omega,
      ↓reduceIte, hm, Bool.and_true, show i - 5 - 3 - 4 - 4 - 3 - 1 = i - 20 by omega]
    exact hhi i hi (by omega)

private theorem sysreg_enc_onto (pref : BitVec 12) (val : BitVec 32)
    (hhi : ∀ i < 32, 20 ≤ i → pref.getLsbD (i - 20) = val.getLsbD i)
    (w : BitVec 32) (hw : w &&& 0xFFF00000#32 = val) :
    pref +++ w.extractLsb' 19 1 +++ w.extractLsb' 16 3 +++ w.extractLsb' 12 4 +++
      w.extractLsb' 8 4 +++ w.extractLsb' 5 3 +++ w.extractLsb' 0 5 = w := by
  apply eq_of_bits_lt; intro i hi
  by_cases h0 : i < 5
  · simp only [BitVec.getLsbD_append, ↓reduceIte, h0, BitVec.getLsbD_extractLsb', decide_eq_true,
      Bool.true_and, Nat.zero_add]
  · by_cases h1 : i < 8
    · simp only [BitVec.getLsbD_append, ↓reduceIte, h0, show i - 5 < 3 by omega,
        BitVec.getLsbD_extractLsb', decide_eq_true, Bool.true_and, Nat.zero_add,
        show 5 + (i - 5) = i by omega]
    · by_cases h2 : i < 12
      · simp only [BitVec.getLsbD_append, ↓reduceIte, h0, show ¬(i - 5 < 3) by omega,
          show i - 5 - 3 < 4 by omega, BitVec.getLsbD_extractLsb', decide_eq_true, Bool.true_and,
              Nat.zero_add,
          show 8 + (i - 5 - 3) = i by omega]
      · by_cases h3 : i < 16
        · simp only [BitVec.getLsbD_append, ↓reduceIte, h0, show ¬(i - 5 < 3) by omega,
            show ¬(i - 5 - 3 < 4) by omega, show i - 5 - 3 - 4 < 4 by omega,
            BitVec.getLsbD_extractLsb', decide_eq_true, Bool.true_and, Nat.zero_add,
                show 12 + (i - 5 - 3 - 4) = i by omega]
        · by_cases h4 : i < 19
          · simp only [BitVec.getLsbD_append, ↓reduceIte, h0, show ¬(i - 5 < 3) by omega,
              show ¬(i - 5 - 3 < 4) by omega, show ¬(i - 5 - 3 - 4 < 4) by omega,
              show i - 5 - 3 - 4 - 4 < 3 by omega, BitVec.getLsbD_extractLsb', decide_eq_true,
                  Bool.true_and, Nat.zero_add,
              show 16 + (i - 5 - 3 - 4 - 4) = i by omega]
          · by_cases h5 : i < 20
            · simp only [BitVec.getLsbD_append, ↓reduceIte, h0, show ¬(i - 5 < 3) by omega,
                show ¬(i - 5 - 3 < 4) by omega, show ¬(i - 5 - 3 - 4 < 4) by omega,
                show ¬(i - 5 - 3 - 4 - 4 < 3) by omega,
                show i - 5 - 3 - 4 - 4 - 3 < 1 by omega, BitVec.getLsbD_extractLsb',
                    decide_eq_true, Bool.true_and, Nat.zero_add,
                show 19 + (i - 5 - 3 - 4 - 4 - 3) = i by omega]
            · have hm : (0xFFF00000#32).getLsbD i = true :=
                (by decide : ∀ j < 32, 20 ≤ j → (0xFFF00000#32).getLsbD j = true) i hi (by omega)
              simp only [BitVec.getLsbD_append, h0, show ¬(i - 5 < 3) by omega,
                show ¬(i - 5 - 3 < 4) by omega, show ¬(i - 5 - 3 - 4 < 4) by omega,
                show ¬(i - 5 - 3 - 4 - 4 < 3) by omega,
                show ¬(i - 5 - 3 - 4 - 4 - 3 < 1) by omega, ↓reduceIte,
                show i - 5 - 3 - 4 - 4 - 3 - 1 = i - 20 by omega]
              rw [hhi i hi (by omega), getLsbD_eq_of_and hw i hm]

/-! ## The 11 `ExtraValid` theorems -/

public section

theorem Dcps1.extra_ok : ExtraValid Dcps1.data where
  encode_mask x := dcps_enc_mask 1#5 0xD4A00001#32 (by decide) (by decide) (by decide) x.imm16
  encode_inj := fun ⟨a⟩ ⟨b⟩ h => by
    have h1 := (append_inj h).1; have h2 := (append_inj h1).2; exact congrArg Dcps1.Fields.mk h2
  encode_onto w hw _ := ⟨⟨w.extractLsb' 5 16⟩,
    dcps_enc_onto 1#5 0xD4A00001#32 (by decide) (by decide) w hw⟩
  sat := eodCases_sat Dcps1.form (by decide) rfl _ _
  reads_ok := eodCases_all fun b _ => BtiStep.prefix_reads _ [] _ (dcps_reads 1#2 b)

theorem Dcps2.extra_ok : ExtraValid Dcps2.data where
  encode_mask x := dcps_enc_mask 2#5 0xD4A00002#32 (by decide) (by decide) (by decide) x.imm16
  encode_inj := fun ⟨a⟩ ⟨b⟩ h => by
    have h1 := (append_inj h).1; have h2 := (append_inj h1).2; exact congrArg Dcps2.Fields.mk h2
  encode_onto w hw _ := ⟨⟨w.extractLsb' 5 16⟩,
    dcps_enc_onto 2#5 0xD4A00002#32 (by decide) (by decide) w hw⟩
  sat := eodCases_sat Dcps2.form (by decide) rfl _ _
  reads_ok := eodCases_all fun b _ => BtiStep.prefix_reads _ [] _ (dcps_reads 2#2 b)

theorem Dcps3.extra_ok : ExtraValid Dcps3.data where
  encode_mask x := dcps_enc_mask 3#5 0xD4A00003#32 (by decide) (by decide) (by decide) x.imm16
  encode_inj := fun ⟨a⟩ ⟨b⟩ h => by
    have h1 := (append_inj h).1; have h2 := (append_inj h1).2; exact congrArg Dcps3.Fields.mk h2
  encode_onto w hw _ := ⟨⟨w.extractLsb' 5 16⟩,
    dcps_enc_onto 3#5 0xD4A00003#32 (by decide) (by decide) w hw⟩
  sat := eodCases_sat Dcps3.form (by decide) rfl _ _
  reads_ok := eodCases_all fun b _ => BtiStep.prefix_reads _ [] _ (dcps_reads 3#2 b)

theorem Wfet.extra_ok : ExtraValid Wfet.data where
  encode_mask x := wfx_enc_mask 111679616#27 0xD5031000#32 (by decide) (by decide) x.rd
  encode_inj := fun ⟨a⟩ ⟨b⟩ h => congrArg Wfet.Fields.mk (append_inj h).2
  encode_onto w hw _ := ⟨⟨w.extractLsb' 0 5⟩,
    wfx_enc_onto 111679616#27 0xD5031000#32 (by decide) w hw⟩
  sat := eodCases_sat Wfet.form (by decide) rfl _ _
  reads_ok := eodCases_all fun b x => BtiStep.prefix_reads _ [] _ (timedWait_reads false x.rd b)

theorem Wfit.extra_ok : ExtraValid Wfit.data where
  encode_mask x := wfx_enc_mask 111679617#27 0xD5031020#32 (by decide) (by decide) x.rd
  encode_inj := fun ⟨a⟩ ⟨b⟩ h => congrArg Wfit.Fields.mk (append_inj h).2
  encode_onto w hw _ := ⟨⟨w.extractLsb' 0 5⟩,
    wfx_enc_onto 111679617#27 0xD5031020#32 (by decide) w hw⟩
  sat := eodCases_sat Wfit.form (by decide) rfl _ _
  reads_ok := eodCases_all fun b x => BtiStep.prefix_reads _ [] _ (timedWait_reads true x.rd b)

theorem Sys.extra_ok : ExtraValid Sys.data where
  encode_mask x :=
    sys_enc_mask 6817#13 0xD5080000#32 (by decide) (by decide) x.op1 x.crn x.crm x.op2 x.rt
  encode_inj := fun ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ h => by
    have ⟨h, e5⟩ := append_inj h; have ⟨h, e4⟩ := append_inj h
    have ⟨h, e3⟩ := append_inj h; have ⟨h, e2⟩ := append_inj h
    have ⟨_, e1⟩ := append_inj h; subst e1 e2 e3 e4 e5; rfl
  encode_onto w hw _ :=
    ⟨⟨w.extractLsb' 16 3, w.extractLsb' 12 4, w.extractLsb' 8 4, w.extractLsb' 5 3,
      w.extractLsb' 0 5⟩, sys_enc_onto 6817#13 0xD5080000#32 (by decide) w hw⟩
  sat := eodCases_sat Sys.form (by decide) rfl _ _
  reads_ok := eodCases_all fun b _ => BtiStep.prefix_reads _ [] _ (sysSeq_reads _ _ b)

theorem Sysl.extra_ok : ExtraValid Sysl.data where
  encode_mask x :=
    sys_enc_mask 6821#13 0xD5280000#32 (by decide) (by decide) x.op1 x.crn x.crm x.op2 x.rt
  encode_inj := fun ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ h => by
    have ⟨h, e5⟩ := append_inj h; have ⟨h, e4⟩ := append_inj h
    have ⟨h, e3⟩ := append_inj h; have ⟨h, e2⟩ := append_inj h
    have ⟨_, e1⟩ := append_inj h; subst e1 e2 e3 e4 e5; rfl
  encode_onto w hw _ :=
    ⟨⟨w.extractLsb' 16 3, w.extractLsb' 12 4, w.extractLsb' 8 4, w.extractLsb' 5 3,
      w.extractLsb' 0 5⟩, sys_enc_onto 6821#13 0xD5280000#32 (by decide) w hw⟩
  sat := eodCases_sat Sysl.form (by decide) rfl _ _
  reads_ok := eodCases_all fun b _ => BtiStep.prefix_reads _ [] _ (sysSeq_reads _ _ b)

theorem Sysp.extra_ok : ExtraValid Sysp.data where
  encode_mask x :=
    sys_enc_mask 6825#13 0xD5480000#32 (by decide) (by decide) x.op1 x.crn x.crm x.op2 x.rt
  encode_inj := fun ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ h => by
    have ⟨h, e5⟩ := append_inj h; have ⟨h, e4⟩ := append_inj h
    have ⟨h, e3⟩ := append_inj h; have ⟨h, e2⟩ := append_inj h
    have ⟨_, e1⟩ := append_inj h; subst e1 e2 e3 e4 e5; rfl
  encode_onto w hw _ :=
    ⟨⟨w.extractLsb' 16 3, w.extractLsb' 12 4, w.extractLsb' 8 4, w.extractLsb' 5 3,
      w.extractLsb' 0 5⟩, sys_enc_onto 6825#13 0xD5480000#32 (by decide) w hw⟩
  sat := eodCases_sat Sysp.form (by decide) rfl _ _
  reads_ok := eodCases_all fun b x => BtiStep.prefix_reads _ [] _
    (.test (fun _ _ h => FeatureGate.feature_agree .FEAT_SYSINSTR128 h (List.Mem.head _))
      (EodCases.eodW_reads (fun _ hl => List.mem_cons_of_mem _ hl) b (by
        split
        · exact .raise fun _ _ _ => rfl
        · exact .call (fun _ _ _ => rfl) fun _ => .call (fun _ _ _ => rfl) fun _ => .done))
      (EodCases.eodW_reads (fun _ hl => List.mem_cons_of_mem _ hl) b (.raise fun _ _ _ => rfl)))

theorem Mrs.extra_ok : ExtraValid Mrs.data where
  encode_mask x :=
    sysreg_enc_mask 3411#12 0xD5300000#32 (by decide) (by decide)
      x.o0 x.op1 x.crn x.crm x.op2 x.rt
  encode_inj := fun ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩ h => by
    have ⟨h, e5⟩ := append_inj h; have ⟨h, e4⟩ := append_inj h
    have ⟨h, e3⟩ := append_inj h; have ⟨h, e2⟩ := append_inj h
    have ⟨h, e1⟩ := append_inj h; have ⟨_, e0⟩ := append_inj h
    subst e0 e1 e2 e3 e4 e5; rfl
  encode_onto w hw _ :=
    ⟨⟨w.extractLsb' 19 1, w.extractLsb' 16 3, w.extractLsb' 12 4, w.extractLsb' 8 4,
      w.extractLsb' 5 3, w.extractLsb' 0 5⟩,
      sysreg_enc_onto 3411#12 0xD5300000#32 (by decide) w hw⟩
  sat := eodCases_sat Mrs.form (by decide) rfl _ _
  reads_ok := eodCases_all fun b _ => BtiStep.prefix_reads _ [] _ (sysSeq_reads _ _ b)

theorem Msr.extra_ok : ExtraValid Msr.data where
  encode_mask x :=
    sysreg_enc_mask 3409#12 0xD5100000#32 (by decide) (by decide)
      x.o0 x.op1 x.crn x.crm x.op2 x.rt
  encode_inj := fun ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩ h => by
    have ⟨h, e5⟩ := append_inj h; have ⟨h, e4⟩ := append_inj h
    have ⟨h, e3⟩ := append_inj h; have ⟨h, e2⟩ := append_inj h
    have ⟨h, e1⟩ := append_inj h; have ⟨_, e0⟩ := append_inj h
    subst e0 e1 e2 e3 e4 e5; rfl
  encode_onto w hw _ :=
    ⟨⟨w.extractLsb' 19 1, w.extractLsb' 16 3, w.extractLsb' 12 4, w.extractLsb' 8 4,
      w.extractLsb' 5 3, w.extractLsb' 0 5⟩,
      sysreg_enc_onto 3409#12 0xD5100000#32 (by decide) w hw⟩
  sat := eodCases_sat Msr.form (by decide) rfl _ _
  reads_ok := eodCases_all fun b _ => BtiStep.prefix_reads _ [] _ (sysSeq_reads _ _ b)

theorem MsrImmediate.extra_ok : ExtraValid MsrImmediate.data where
  encode_mask x := by
    apply eq_of_bits_lt; intro i hi
    rw [BitVec.getLsbD_and]
    show ((6816#13 +++ x.val.op1 +++ 4#4 +++ x.val.crm +++ x.val.op2 +++ 31#5).getLsbD i &&
      (0xFFF8F01F#32).getLsbD i) = (0xD500401F#32).getLsbD i
    by_cases h0 : i < 5
    · have hm := (by decide : ∀ j < 5, (0xFFF8F01F#32).getLsbD j = true) i h0
      have hv := (by decide : ∀ j < 5, (31#5).getLsbD j = (0xD500401F#32).getLsbD j) i h0
      simp only [BitVec.getLsbD_append, h0, ↓reduceIte, hm, Bool.and_true, hv]
    · by_cases h1 : i < 12
      · have hm := (by decide : ∀ j < 12, 5 ≤ j → (0xFFF8F01F#32).getLsbD j = false) i h1
          (by omega)
        have hv := (by decide : ∀ j < 12, 5 ≤ j → (0xD500401F#32).getLsbD j = false) i h1
          (by omega)
        simp only [hm, Bool.and_false, hv]
      · by_cases h2 : i < 16
        · have hm := (by decide : ∀ j < 16, 12 ≤ j → (0xFFF8F01F#32).getLsbD j = true) i h2
            (by omega)
          have hv := (by decide :
            ∀ j < 16, 12 ≤ j → (4#4).getLsbD (j - 12) = (0xD500401F#32).getLsbD j) i h2 (by omega)
          simp only [BitVec.getLsbD_append, h0, show ¬(i - 5 < 3) by omega,
            show ¬(i - 5 - 3 < 4) by omega, show i - 12 < 4 by omega, ↓reduceIte, hm,
            Bool.and_true, show i - 5 - 3 - 4 = i - 12 by omega, hv]
        · by_cases h3 : i < 19
          · have hm := (by decide : ∀ j < 19, 16 ≤ j → (0xFFF8F01F#32).getLsbD j = false) i h3
              (by omega)
            have hv := (by decide : ∀ j < 19, 16 ≤ j → (0xD500401F#32).getLsbD j = false) i h3
              (by omega)
            simp only [hm, Bool.and_false, hv]
          · have hm := (by decide : ∀ j < 32, 19 ≤ j → (0xFFF8F01F#32).getLsbD j = true) i hi
              (by omega)
            have hv := (by decide :
              ∀ j < 32, 19 ≤ j → (6816#13).getLsbD (j - 19) = (0xD500401F#32).getLsbD j) i hi
              (by omega)
            simp only [BitVec.getLsbD_append, h0, show ¬(i - 5 < 3) by omega,
              show ¬(i - 5 - 3 < 4) by omega, show ¬(i - 5 - 3 - 4 < 4) by omega,
              show ¬(i - 5 - 3 - 4 - 4 < 3) by omega, ↓reduceIte, hm, Bool.and_true,
              show i - 5 - 3 - 4 - 4 - 3 = i - 19 by omega, hv]
  encode_inj := fun ⟨⟨a1, a2, a3⟩, _⟩ ⟨⟨b1, b2, b3⟩, _⟩ h => by
    apply Subtype.ext
    have ⟨h, _⟩ := append_inj h; have ⟨h, e3⟩ := append_inj h
    have ⟨h, e2⟩ := append_inj h; have ⟨h, _⟩ := append_inj h
    have ⟨_, e1⟩ := append_inj h; subst e1 e2 e3; rfl
  encode_onto w hw hres := by
    let raw : MsrImmediate.RawFields :=
      ⟨w.extractLsb' 16 3, w.extractLsb' 8 4, w.extractLsb' 5 3⟩
    have hraw : MsrImmediate.rawEncode raw = w := by
      apply eq_of_bits_lt; intro i hi
      by_cases h0 : i < 5
      · have hm := (by decide : ∀ j < 5, (0xFFF8F01F#32).getLsbD j = true) i h0
        have hv := (by decide : ∀ j < 5, (31#5).getLsbD j = (0xD500401F#32).getLsbD j) i h0
        simp only [MsrImmediate.rawEncode, BitVec.getLsbD_append, h0, ↓reduceIte, hv]
        exact (getLsbD_eq_of_and hw i hm).symm
      · by_cases h1 : i < 8
        · simp only [MsrImmediate.rawEncode, raw, BitVec.getLsbD_append, ↓reduceIte, h0,
            show i - 5 < 3 by omega,
            BitVec.getLsbD_extractLsb', decide_eq_true, Bool.true_and, Nat.zero_add,
                show 5 + (i - 5) = i by omega]
        · by_cases h2 : i < 12
          · simp only [MsrImmediate.rawEncode, raw, BitVec.getLsbD_append, ↓reduceIte, h0,
              show ¬(i - 5 < 3) by omega, show i - 5 - 3 < 4 by omega,
              BitVec.getLsbD_extractLsb', decide_eq_true, Bool.true_and, Nat.zero_add,
                  show 8 + (i - 5 - 3) = i by omega]
          · by_cases h3 : i < 16
            · have hm := (by decide : ∀ j < 16, 12 ≤ j → (0xFFF8F01F#32).getLsbD j = true) i h3
                (by omega)
              have hv := (by decide :
                ∀ j < 16, 12 ≤ j → (4#4).getLsbD (j - 12) = (0xD500401F#32).getLsbD j) i h3
                (by omega)
              simp only [MsrImmediate.rawEncode, BitVec.getLsbD_append, h0,
                show ¬(i - 5 < 3) by omega, show ¬(i - 5 - 3 < 4) by omega,
                show i - 12 < 4 by omega, ↓reduceIte,
                show i - 5 - 3 - 4 = i - 12 by omega, hv]
              exact (getLsbD_eq_of_and hw i hm).symm
            · by_cases h4 : i < 19
              · simp only [MsrImmediate.rawEncode, raw, BitVec.getLsbD_append, ↓reduceIte, h0,
                  show ¬(i - 5 < 3) by omega, show ¬(i - 5 - 3 < 4) by omega,
                  show ¬(i - 5 - 3 - 4 < 4) by omega, show i - 5 - 3 - 4 - 4 < 3 by omega,
                  BitVec.getLsbD_extractLsb', decide_eq_true, Bool.true_and, Nat.zero_add,
                      show 16 + (i - 5 - 3 - 4 - 4) = i by omega]
              · have hm := (by decide : ∀ j < 32, 19 ≤ j → (0xFFF8F01F#32).getLsbD j = true) i hi
                  (by omega)
                have hv := (by decide :
                  ∀ j < 32, 19 ≤ j → (6816#13).getLsbD (j - 19) = (0xD500401F#32).getLsbD j) i hi
                  (by omega)
                simp only [MsrImmediate.rawEncode, BitVec.getLsbD_append, h0,
                  show ¬(i - 5 < 3) by omega, show ¬(i - 5 - 3 < 4) by omega,
                  show ¬(i - 5 - 3 - 4 < 4) by omega, show ¬(i - 5 - 3 - 4 - 4 < 3) by omega,
                  ↓reduceIte, show i - 5 - 3 - 4 - 4 - 3 = i - 19 by omega, hv]
                exact (getLsbD_eq_of_and hw i hm).symm
    have hr1 : w ≠ 0xD500405F#32 := by
      intro heq; subst heq
      exact hres (0xFFFFFFFF#32, 0xD500405F#32) (by decide) (by decide)
    have hr2 : w ≠ 0xD500401F#32 := by
      intro heq; subst heq
      exact hres (0xFFFFFFFF#32, 0xD500401F#32) (by decide) (by decide)
    exact ⟨⟨raw, by rw [hraw]; exact ⟨hr1, hr2⟩⟩, hraw⟩
  sat := eodCases_sat MsrImmediate.form (by decide) rfl _ _
  reads_ok := eodCases_all fun b x => BtiStep.prefix_reads _ [] _ (by
    unfold MsrImmediate.body
    cases MsrImmediate.routingError x
    · refine EodCases.eodW_reads msrImm_bti b (.call (fun _ _ _ => rfl) fun _ => .bump ?_)
      split
      · refine .bump ?_
        unfold MsrImmediate.selected
        split
        · exact featureGate_reads _ _ _
        · exact featureGate_reads _ _ _
        · split
          · exact featureGate_reads _ _ _
          · split
            · exact featureGate_reads _ _ _
            · split
              · exact featureGate_reads _ _ _
              · exact .raise fun _ _ _ => rfl
        · exact featureGate_reads _ _ _
        · exact daif_reads _ _
        · exact daif_reads _ _
        · exact .raise fun _ _ _ => rfl
      · exact .raise fun _ _ _ => rfl
    · exact .raise fun _ _ _ => rfl)

end

end IsaWitness.Forms.System.Missing11
