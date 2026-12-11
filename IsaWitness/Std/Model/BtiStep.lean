/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.BtiStep.Defs
import all IsaWitness.Std.Model.BtiStep.Defs
public import IsaWitness.Std.Model.EndOfDecode
public import IsaWitness.Std.Model.AlwaysErr
public import IsaWitness.Std.Model.Agree

public section

/-!
# The two BTI cases of a user-mode data-processing form

Most A64 forms decode as: latch SEE, draw the decode's unused value, run the end-of-decode check, then execute.
Given a form's decode equation (`DecodeEq`) and the equation of its execute at EL0 (`ExecSpec`), this module
proves the whole step theorem obligation set once:
* two cases, FEAT_BTI off and on; with BTI on, a `test` on `btiFault` whose branch is the branch-target
  exception (which never returns normally, `ae_bte`);
* `step`, `sat`, `covers`, `reads_ok`.
A family supplies `ExecSpec` (its execute, as a program, with a read footprint containing `btiReads`).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
namespace IsaWitness.Std.BtiStep

theorem see_frames (see : Int) : seeFootprint.Frames (Register.SEE.set see) := by
  intro r
  simp only [seeFootprint, Footprint.restore, List.foldl, Loc.copy, Register.SEE, Regs.ref_Int,
    RegMap.set_set_same, regmap_set_self]

theorem run_bumps (ks : List Nat) (p : Prog) (s : State) : (bumps ks p).run s = p.run (bumpsState ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => simp only [bumps, List.foldr, Prog.run_bump]; exact ih _

theorem bumpsState_regs (ks : List Nat) (s : State) : (bumpsState ks s).regs = s.regs := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih _

theorem bumps_reads {ls : List Loc} (ks : List Nat) (p : Prog) (hp : p.Reads ls) : (bumps ks p).Reads ls := by
  induction ks with
  | nil => exact hp
  | cons k ks ih => exact .bump ih

@[expose]
def decodePrefix (see : Int) (ks : List Nat) (p : Prog) : Prog :=
  .setRegs (fun _ => Register.SEE.set see) seeFootprint (fun _ => see_frames see) <| bumps ks p

variable {F : Type}

@[expose]
def caseOff (E : ExecSpec F) (see : Int) (ks : List Nat) : Case F where
  ctx := [.feature .FEAT_BTI false]
  prog _ _ x := decodePrefix see ks (E.prog x)

@[expose]
def caseOn (E : ExecSpec F) (see : Int) (ks : List Nat) : Case F where
  ctx := [.feature .FEAT_BTI true]
  prog _ _ x := decodePrefix see ks <|
    .test btiFault (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ => E.prog x) (E.prog x)

@[expose]
def cases (E : ExecSpec F) (see : Int) (ks : List Nat) : List (Case F) := [caseOff E see ks, caseOn E see ks]

theorem ready_see (f : Form) (s : State) (ready : UserReady f s) : (Register.SEE.get s.regs <b f.seeIndex) = true :=
  decide_eq_true ready.seeLt

theorem step_off {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F} {ks : List Nat}
    (hdec : DecodeEq enc body f.seeIndex ks) (hexec : ExecEq body E) (real : Type) [SailReal real] (x : F) (pc : Int) (s : State)
    (ready : UserReady f s) (h : (caseOff E f.seeIndex ks).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s = ((caseOff E f.seeIndex ks).prog real x).run s := by
  have hbti : featureAt s.regs .FEAT_BTI = false := by
    have := h _ (List.Mem.head _); simpa [Atom.holds] using this
  rw [hdec real x pc s (ready_see f s ready)]
  simp only [caseOff, decodePrefix, Prog.run_setRegs, run_bumps]
  generalize hs2 : bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2
  have el0 : s2.regs.PSTATE.EL = 0#2 := by rw [← hs2, bumpsState_regs]; exact ready.el0
  have hb2 : featureAt s2.regs .FEAT_BTI = false := by rw [← hs2, bumpsState_regs]; exact hbti
  simp only [EStateM.bind, eod_off s2 hb2]
  exact hexec x _ el0

theorem step_on {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F} {ks : List Nat}
    (hdec : DecodeEq enc body f.seeIndex ks) (hexec : ExecEq body E) (real : Type) [SailReal real] (x : F) (pc : Int) (s : State)
    (ready : UserReady f s) (h : (caseOn E f.seeIndex ks).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s = ((caseOn E f.seeIndex ks).prog real x).run s := by
  have hbti : featureAt s.regs .FEAT_BTI = true := by
    have := h _ (List.Mem.head _); simpa [Atom.holds] using this
  rw [hdec real x pc s (ready_see f s ready)]
  simp only [caseOn, decodePrefix, Prog.run_setRegs, run_bumps, Prog.run_test]
  generalize hs2 : bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2
  have el0 : s2.regs.PSTATE.EL = 0#2 := by rw [← hs2, bumpsState_regs]; exact ready.el0
  have hb2 : featureAt s2.regs .FEAT_BTI = true := by rw [← hs2, bumpsState_regs]; exact hbti
  have nrw : s2.regs.PSTATE.nRW = 0#1 := by rw [← hs2, bumpsState_regs]; exact ready.aarch64
  have aa : featureAt s2.regs .FEAT_AA64EL0 = true := by rw [← hs2, bumpsState_regs]; exact ready.aa64el0
  simp only [EStateM.bind, eod_on_btc s2 hb2 nrw aa, btc_run s2 hb2 nrw aa]
  cases hb : btiFault s2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hexec x _ el0
  · simp only [↓reduceIte, Prog.run_call, Call.run, Exc.run, bteAt_run]
    obtain ⟨e, s', he⟩ := (ae_bte (pcBits s2)).err s2
    rw [he]

theorem step {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F} {ks : List Nat}
    (hdec : DecodeEq enc body f.seeIndex ks) (hexec : ExecEq body E) :
    ∀ c ∈ cases E f.seeIndex ks, ∀ (real : Type) [SailReal real] (x : F) (pc : Int) (s : State),
      UserReady f s → c.ctx.Holds s.regs → __DecodeA64 (real := real) pc (enc x) s = (c.prog real x).run s := by
  intro c hc real _ x pc s ready hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · exact step_off hdec hexec real x pc s ready hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · exact step_on hdec hexec real x pc s ready hctx
  cases hc

theorem featVec_get (bti : Bool) (f : Feature) (hf : Sail.Int.toNatChecked (num_of_Feature f) < 259) :
    (featVec bti)[Sail.Int.toNatChecked (num_of_Feature f)]! =
      if Sail.Int.toNatChecked (num_of_Feature f) = Sail.Int.toNatChecked (num_of_Feature .FEAT_BTI) then bti
      else !aa32Above (Sail.Int.toNatChecked (num_of_Feature f)) := by
  rw [getElem!_pos (featVec bti) _ hf]
  simp only [featVec, Vector.getElem_ofFn]

theorem readyState_bti (bti : Bool) : featureAt (readyState bti).regs .FEAT_BTI = bti := by
  show (featVec bti)[Sail.Int.toNatChecked (num_of_Feature .FEAT_BTI)]! = bti
  rw [featVec_get bti _ (by decide)]
  simp

theorem readyState_aa64 (bti : Bool) : featureAt (readyState bti).regs .FEAT_AA64EL0 = true := by
  show (featVec bti)[Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL0)]! = true
  rw [featVec_get bti _ (by decide)]
  rw [if_neg (by decide)]
  decide

theorem readyState_off (bti : Bool) (f : Feature) (hf : Sail.Int.toNatChecked (num_of_Feature f) < 259)
    (h : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_BTI) ∧
      aa32Above (Sail.Int.toNatChecked (num_of_Feature f)) = true) :
    featureAt (readyState bti).regs f = false := by
  show (featVec bti)[Sail.Int.toNatChecked (num_of_Feature f)]! = false
  rw [featVec_get bti _ hf, if_neg h.1, h.2]
  rfl

theorem readyState_on (bti : Bool) (f : Feature) (hf : Sail.Int.toNatChecked (num_of_Feature f) < 259)
    (h : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_BTI) ∧
      aa32Above (Sail.Int.toNatChecked (num_of_Feature f)) = false) :
    featureAt (readyState bti).regs f = true := by
  show (featVec bti)[Sail.Int.toNatChecked (num_of_Feature f)]! = true
  rw [featVec_get bti _ hf, if_neg h.1, h.2]
  rfl

theorem readyState_securityEncoding (bti : Bool) : SecurityEncodingValid (readyState bti).regs := by
  intro _
  have h3 : featureAt (readyState bti).regs .FEAT_AA64EL3 = true := readyState_on bti _ (by decide) (by decide)
  have hs : featureAt (readyState bti).regs .FEAT_SEL2 = true := readyState_on bti _ (by decide) (by decide)
  have hscr : Register.SCR_EL3.get (readyState bti).regs = Register.SCR_EL3.get (default : Regs) := rfl
  simp only [effectiveSCR_EL3_NS, rmeEL3, h3, hs, hscr, Bool.true_or, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Bool.and_false]
  right; right
  constructor <;> first | trivial | rfl | decide

theorem readyState_implementationParameters (bti : Bool) :
    ImplementationParametersWellFormed (readyState bti).regs := by
  have hm : Register.__max_implemented_smeveclen.get (readyState bti).regs = 128 := by
    simp [readyState, readyRegs, Register.SEE, Register.__max_implemented_smeveclen, Regs.ref_Int, RegMap.set]
  have hv : Register.__max_implemented_sveveclen.get (readyState bti).regs = 128 := by
    simp [readyState, readyRegs, Register.SEE, Register.__max_implemented_sveveclen, Regs.ref_Int, RegMap.set]
  change (readyState bti).regs.bank_Int .__max_implemented_smeveclen = 128 at hm
  change (readyState bti).regs.bank_Int .__max_implemented_sveveclen = 128 at hv
  by_cases h : featureAt (readyState bti).regs .FEAT_SME_FA64 = true <;>
    simp [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, hm, hv,
      ValidImplementedVectorLength, h]

/-- (v2.4) The ready state meets the census readiness atoms. -/
theorem readyState_census (bti : Bool) : CensusReady (readyState bti).regs := by
  have on : ∀ f : Feature, Sail.Int.toNatChecked (num_of_Feature f) < 259 →
      (Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_BTI) ∧
        aa32Above (Sail.Int.toNatChecked (num_of_Feature f)) = false) → featureAt (readyState bti).regs f = true :=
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
    simp (config := { decide := true }) only [DebugResourcesWellFormed, DebugCountOk, PmuCountersWellFormed,
      PAMaxWellFormed, ZeroBlockWellFormed, BrbeRecordsWellFormed, RmeDependencies,
      Res0WalkWellFormed, MairEncodingsWellFormed, MairByteOk, mairByte, GptConfigWellFormed, RealmEL2,
      hLSE, hHAF, hDF, hSEL2, hMTE2, hEL2, hLPA2, hD128, hMTX, hXS, Bool.true_eq_false, false_implies,
      implies_true, true_implies, and_true, true_and, and_self]
  all_goals
    simp (config := { decide := true }) [readyState, readyRegs, Register.SEE, Register.NUM_BREAKPOINTS,
      Register.NUM_WATCHPOINTS, Register.__num_ctx_breakpoints, Register.NUM_PMU_COUNTERS,
      Register.__supported_pa_size, Register.DCZID_EL0, Register.BRBIDR0_EL1, Register.MAIR_EL1,
      Register.MAIR_EL2, Register.MAIR_EL3, Regs.ref_Int, Regs.ref_BitVec_64, RegMap.set,
      _get_DCZID_EL0_Type_BS, _get_BRBIDR0_EL1_Type_NUMREC, MAX_ZERO_BLOCK_SIZE, TAG_GRANULE, debugCountLimit]

/-- (v2.4) The ready state, with any decode latch, meets the census readiness atoms. -/
theorem readyState_census_see (bti : Bool) (see : Int) :
    CensusReady (Register.SEE.set see (readyState bti).regs) := by
  have on : ∀ f : Feature, Sail.Int.toNatChecked (num_of_Feature f) < 259 →
      (Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_BTI) ∧
        aa32Above (Sail.Int.toNatChecked (num_of_Feature f)) = false) → featureAt (readyState bti).regs f = true :=
    fun f h1 h2 => (readyState_on bti f h1 h2 : featureAt (readyState bti).regs f = true)
  have hfe : ∀ f, featureAt (Register.SEE.set see (readyState bti).regs) f = featureAt (readyState bti).regs f :=
    fun _ => rfl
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
    simp (config := { decide := true }) only [DebugResourcesWellFormed, DebugCountOk, PmuCountersWellFormed,
      PAMaxWellFormed, ZeroBlockWellFormed, BrbeRecordsWellFormed, RmeDependencies, hfe,
      Res0WalkWellFormed, MairEncodingsWellFormed, MairByteOk, mairByte, GptConfigWellFormed, RealmEL2,
      hLSE, hHAF, hDF, hSEL2, hMTE2, hEL2, hLPA2, hD128, hMTX, hXS, Bool.true_eq_false, false_implies,
      implies_true, true_implies, and_true, true_and, and_self]
  all_goals
    simp (config := { decide := true }) [readyState, readyRegs, Register.SEE, Register.NUM_BREAKPOINTS,
      Register.NUM_WATCHPOINTS, Register.__num_ctx_breakpoints, Register.NUM_PMU_COUNTERS,
      Register.__supported_pa_size, Register.DCZID_EL0, Register.BRBIDR0_EL1, Register.MAIR_EL1,
      Register.MAIR_EL2, Register.MAIR_EL3, Regs.ref_Int, Regs.ref_BitVec_64, RegMap.set,
      _get_DCZID_EL0_Type_BS, _get_BRBIDR0_EL1_Type_NUMREC, MAX_ZERO_BLOCK_SIZE, TAG_GRANULE, debugCountLimit]

theorem readyState_ready (f : Form) (hidx : -1 < f.seeIndex) (hfl : f.seeFloor = none) (bti : Bool) :
    UserReady f (readyState bti) where
  el0 := rfl
  aarch64 := rfl
  aa64el0 := readyState_aa64 bti
  seeLt := by
    show Register.SEE.get (Register.SEE.set (-1) _) < f.seeIndex
    simp only [Register.SEE, Regs.ref_Int, RegMap.set_same]
    exact hidx
  seeGe := by intro k hk; rw [hfl] at hk; cases hk
  noAArch32Above := ⟨readyState_off bti _ (by decide) (by decide), readyState_off bti _ (by decide) (by decide),
    readyState_off bti _ (by decide) (by decide)⟩
  implementationParameters := readyState_implementationParameters bti
  securityEncoding := readyState_securityEncoding bti
  census := readyState_census bti

theorem sat (f : Form) (hidx : -1 < f.seeIndex) (hfl : f.seeFloor = none) (E : ExecSpec F) (see : Int) (ks : List Nat) :
    ∀ c ∈ cases E see ks, ∃ s : State, UserReady f s ∧ c.ctx.Holds s.regs := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · refine ⟨readyState false, readyState_ready f hidx hfl false, ?_⟩
    intro a ha; simp only [caseOff, List.mem_singleton] at ha; subst ha
    simp [Atom.holds, readyState_bti]
  rcases List.mem_cons.1 hc with rfl | hc
  · refine ⟨readyState true, readyState_ready f hidx hfl true, ?_⟩
    intro a ha; simp only [caseOn, List.mem_singleton] at ha; subst ha
    simp [Atom.holds, readyState_bti]
  cases hc

theorem covers (f : Form) (E : ExecSpec F) (see : Int) (ks : List Nat) (s : State) (_ : UserReady f s) :
    ∃ c ∈ cases E see ks, c.ctx.Holds s.regs := by
  cases hb : featureAt s.regs .FEAT_BTI
  · refine ⟨caseOff E see ks, by simp [cases], ?_⟩
    intro a ha; simp only [caseOff, List.mem_singleton] at ha; subst ha; simp [Atom.holds, hb]
  · refine ⟨caseOn E see ks, by simp [cases], ?_⟩
    intro a ha; simp only [caseOn, List.mem_singleton] at ha; subst ha; simp [Atom.holds, hb]

/-! ## Read footprint -/

theorem see_agree (see : Int) (r r' : Regs) :
    Agree seeFootprint (Register.SEE.set see r) (Register.SEE.set see r') := by
  intro l hl
  simp only [seeFootprint, List.mem_singleton] at hl; subst hl
  simp [Loc.copy, Register.SEE, Regs.ref_Int]

theorem edscr_get (r : Regs) : Register._EDSCR.get r = r.bank_BitVec_32 ._EDSCR := rfl
theorem mdccsr_get (r : Regs) : Register.MDCCSR_EL0.get r = r.bank_BitVec_64 .MDCCSR_EL0 := rfl

theorem btiFault_agree {ls : List Loc} (hl : ∀ l ∈ btiReads, l ∈ ls) (s s' : State) (h : Agree ls s.regs s'.regs) :
    btiFault s = btiFault s' := by
  have h1 := agree_bBool h .InGuardedPage (hl _ (by simp [btiReads]))
  have h2 := agree_BTYPE h (hl _ (by simp [btiReads]))
  have h3 := agree_BTC h (hl _ (by simp [btiReads]))
  have h4 := agree_b32 h ._EDSCR (hl _ (by simp [btiReads]))
  have h5 := agree_b64 h .MDCCSR_EL0 (hl _ (by simp [btiReads]))
  simp only [btiFault, haltedAt, igp_get, btc_get, edscr_get, mdccsr_get, h1, h2, h3, h4, h5]

theorem pcBits_agree {ls : List Loc} (hl : ∀ l ∈ btiReads, l ∈ ls) (s s' : State) (h : Agree ls s.regs s'.regs) :
    pcBits s = pcBits s' := by
  simp only [pcBits, agree_PC h (hl _ (by simp [btiReads]))]

theorem prefix_reads {ls : List Loc} (see : Int) (ks : List Nat) (p : Prog) (hp : p.Reads ls) :
    (decodePrefix see ks p).Reads ls :=
  .setRegs (fun _ _ r r' _ _ => see_agree see r r') (bumps_reads ks p hp)

theorem reads_ok (E : ExecSpec F) (see : Int) (ks : List Nat) :
    ∀ c ∈ cases E see ks, ∀ (real : Type) [SailReal real] (x : F), (c.prog real x).Reads E.reads := by
  intro c hc real _ x
  rcases List.mem_cons.1 hc with rfl | hc
  · exact prefix_reads _ _ _ (E.prog_reads x)
  rcases List.mem_cons.1 hc with rfl | hc
  · exact prefix_reads _ _ _ (.test (fun s s' h => btiFault_agree E.bti_reads s s' h)
      (.call (fun s s' h => by simp only [pcBits_agree E.bti_reads s s' h]) (fun _ => E.prog_reads x))
      (E.prog_reads x))
  cases hc

/-- The FormSpec of a form in this shape. -/
@[expose]
noncomputable def spec {f : Form} (E : ExecSpec F) (ks : List Nat) (enc : F → BitVec 32)
    (encode_mask : ∀ x, enc x &&& f.mask = f.value) (encode_inj : Function.Injective enc)
    (encode_onto : ∀ w, w &&& f.mask = f.value → (∀ c ∈ f.reserved, w &&& c.1 ≠ c.2) → ∃ x, enc x = w)
    (hidx : -1 < f.seeIndex) (hfl : f.seeFloor = none) : FormSpec f where
  Fields := F
  encode := enc
  encode_mask := encode_mask
  encode_inj := encode_inj
  encode_onto := encode_onto
  cases := cases E f.seeIndex ks
  sat := sat f hidx hfl E f.seeIndex ks
  covers := covers f E f.seeIndex ks
  reads := E.reads
  reads_ok := reads_ok E f.seeIndex ks

theorem spec_step {f : Form} {E : ExecSpec F} {ks : List Nat} {enc : F → BitVec 32} {em ei eo hidx hfl}
    {body : F → SailM Unit} (hdec : DecodeEq enc body f.seeIndex ks) (hexec : ExecEq body E) :
    StepTheorem (spec (f := f) E ks enc em ei eo hidx hfl) :=
  step hdec hexec


end IsaWitness.Std.BtiStep
