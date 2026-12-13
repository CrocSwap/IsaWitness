module
public import IsaWitness.ModelIface.Decode.Raise.Ctx
public import IsaWitness.ModelIface.Decode.Raise.R22
public import IsaWitness.ModelIface.Decode.FixedBits

/-! S7c: hand proofs for the special clauses that `gen_special.py` does not generate. -/
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode
set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Raise

variable [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [hVl : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [hBs : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [hRg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
include hEod hAe hVl hBs hRg

public theorem special_26 {real : Type} [SailReal real] (pc : Int) (w : BitVec 32) (s : State) (c :
    Ctx w s) :
    ArmEnds w s ⟨⟨.both (.slice 22 10 582#10) (.slice 14 2 0#2), 26⟩, if ((((BitVec.setWidth 1
      (BitVec.join1 [(BitVec.access w 14)])) != 0#1) || ((BitVec.setWidth 1 (BitVec.join1
      [(BitVec.access w 15)])) != 0#1)) : Bool) then sailThrow ((.Error_ConstrainedUnpredictable
      ())) else (do (decode_addg_aarch64_instrs_integer_tags_mcaddtag (fld w 0 5) (fld w 5 5) (fld w
      10 4) (fld w 14 2) (fld w 16 6)))⟩ := by
  intro test
  have pat := pat_of (.both (.slice 22 10 582#10) (.slice 14 2 0#2)) 0xFFC0C000#32 0x91800000#32 (by
    decide +kernel) (by decide +kernel) test
  have h14 : BitVec.access w 14 = 0#1 := by
    have := congrArg (fun x => BitVec.access x 14) pat
    simpa [BitVec.access] using this
  have h15 : BitVec.access w 15 = 0#1 := by
    have := congrArg (fun x => BitVec.access x 15) pat
    simpa [BitVec.access] using this
  have off := disabled_of_scope c.scope nonInventoryRoots17[75]
    (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
      (List.mem_append.2 (Or.inr (List.getElem_mem (l := nonInventoryRoots17) (n := 75) (by
      decide)))))))))) pat rfl
  simp only [NonInvRoot.enabled, show nonInventoryRoots17[75].guard = guard28 from rfl, guard28,
    List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at off
  have hcond : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access w 14]) != 0#1 ||
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access w 15]) != 0#1) = false := by
    rw [h14, h15]
    decide
  refine Ends.congr (fun x t he => ?_) (raise_26 _ (c.ready.see 26) off (fld w 0 5) (fld w 5 5) (fld
    w 10 4) (fld w 14 2) (fld w 16 6))
  rw [← he]
  split
  · rename_i h
    rw [hcond] at h
    exact absurd h (by decide)
  · rfl

public theorem special_990 {real : Type} [SailReal real] (pc : Int) (w : BitVec 32) (s : State) (c :
    Ctx w s) :
    ArmEnds w s ⟨⟨.both (.slice 22 10 838#10) (.slice 14 2 0#2), 990⟩, if ((((BitVec.setWidth 1
      (BitVec.join1 [(BitVec.access w 14)])) != 0#1) || ((BitVec.setWidth 1 (BitVec.join1
      [(BitVec.access w 15)])) != 0#1)) : Bool) then sailThrow ((.Error_ConstrainedUnpredictable
      ())) else (do (decode_subg_aarch64_instrs_integer_tags_mcsubtag (fld w 0 5) (fld w 5 5) (fld w
      10 4) (fld w 14 2) (fld w 16 6)))⟩ := by
  intro test
  have pat := pat_of (.both (.slice 22 10 838#10) (.slice 14 2 0#2)) 0xFFC0C000#32 0xD1800000#32 (by
    decide +kernel) (by decide +kernel) test
  have h14 : BitVec.access w 14 = 0#1 := by
    have := congrArg (fun x => BitVec.access x 14) pat
    simpa [BitVec.access] using this
  have h15 : BitVec.access w 15 = 0#1 := by
    have := congrArg (fun x => BitVec.access x 15) pat
    simpa [BitVec.access] using this
  have off := disabled_of_scope c.scope nonInventoryRoots17[78]
    (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
      (List.mem_append.2 (Or.inr (List.getElem_mem (l := nonInventoryRoots17) (n := 78) (by
      decide)))))))))) pat rfl
  simp only [NonInvRoot.enabled, show nonInventoryRoots17[78].guard = guard28 from rfl, guard28,
    List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at off
  have hcond : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access w 14]) != 0#1 ||
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access w 15]) != 0#1) = false := by
    rw [h14, h15]
    decide
  refine Ends.congr (fun x t he => ?_) (raise_990 _ (c.ready.see 990) off (fld w 0 5) (fld w 5 5)
    (fld w 10 4) (fld w 14 2) (fld w 16 6))
  rw [← he]
  split
  · rename_i h
    rw [hcond] at h
    exact absurd h (by decide)
  · rfl

/-- `decode_FMMLA_Z_ZZZ_S` raises `Error_Undefined` when SVE and F32MM are off. -/
public theorem raise_1179 {real : Type} [SailReal real] (s : State) (hr : DecodeReady s)
    (off0 : featureAt s.regs .FEAT_SVE = false) (off1 : featureAt s.regs .FEAT_F32MM = false)
    (Zm Zn Zda : BitVec 5) :
    Ends (decode_FMMLA_Z_ZZZ_S (real := real) Zm Zn Zda) s := by
  nonInvEnds decode_FMMLA_Z_ZZZ_S [HaveSVE, HaveSVEFP32MatMulExt, off0, off1]

public theorem special_1179 {real : Type} [SailReal real] (pc : Int) (w : BitVec 32) (s : State) (c
    : Ctx w s) :
    ArmEnds w s ⟨⟨.both (.slice 21 11 805#11) (.slice 10 6 57#6), 1179⟩, decode_FMMLA_Z_ZZZ_S (fld w
      16 5) (fld w 5 5) (fld w 0 5)⟩ := by
  intro test
  have pat := pat_of (.both (.slice 21 11 805#11) (.slice 10 6 57#6)) 0xFFE0FC00#32 0x64A0E400#32
    (by decide +kernel) (by decide +kernel) test
  have off := disabled_of_scope c.scope nonInventoryRoots7[58]
    (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.getElem_mem (l :=
      nonInventoryRoots7) (n := 58) (by decide)))))))))))))))))))))))))))))) pat rfl
  simp only [NonInvRoot.enabled, show nonInventoryRoots7[58].guard = guard14 from rfl, guard14,
    List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at off
  exact raise_1179 (real := real) _ (c.ready.see 1179) off.1 off.2
    (fld w 16 5) (fld w 5 5) (fld w 0 5)

public theorem special_275 {real : Type} [SailReal real] (pc : Int) (w : BitVec 32) (s : State) (c :
    Ctx w s) :
    ArmEnds w s ⟨⟨.both (.slice 24 8 30#8) (.both (.slice 17 5 17#5) (.slice 10 5 16#5)), 275⟩,
      decode_fcvt_float_aarch64_instrs_float_convert_fp (fld w 0 5) (fld w 5 5) (fld w 15 2) (fld w
      22 2)⟩ := by
  intro test
  have pat := pat_of (.both (.slice 24 8 30#8) (.both (.slice 17 5 17#5) (.slice 10 5 16#5)))
    0xFF3E7C00#32 0x1E224000#32 (by decide +kernel) (by decide +kernel) test
  by_cases cube0 : w &&& 0xFFFFFC00#32 = 0x1E634000#32
  · have hopc : fld w 15 2 = 2#2 :=
      (sliceOfMask (lo := 15) (len := 2) cube0 (by decide)).trans (by decide)
    have hft : fld w 22 2 = 1#2 :=
      (sliceOfMask (lo := 22) (len := 2) cube0 (by decide)).trans (by decide)
    have hr := c.ready.see 275
    cases hq : (btiFault ({ s with regs := Register.SEE.set 275 s.regs } : State) &&
        featureAt (Register.SEE.set 275 s.regs) .FEAT_BTI)
    · have e0 := eod_quiet _ hr.aarch64 hr.aa64el0 hq
      refine Or.inl ⟨.Error_Undefined (), ?_⟩
      unfold decode_fcvt_float_aarch64_instrs_float_convert_fp
      simp only [hopc, hft, show (1#2 == 2#2) = false from by decide, Bool.false_eq_true,
        ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, e0]
      exact ⟨_, rfl, rfl⟩
    · obtain ⟨x0, t0, e0, b0⟩ := eod_bte _ hr.aarch64 hr.aa64el0 hq
      have hb : btiFault s = true := by
        simp only [Bool.and_eq_true] at hq
        exact hq.1
      refine Or.inr ⟨hb, _, latched_self _, x0, t0, ?_, b0⟩
      unfold decode_fcvt_float_aarch64_instrs_float_convert_fp
      simp only [hopc, hft, show (1#2 == 2#2) = false from by decide, Bool.false_eq_true,
        ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, e0]
  have r0 : (Form.reserved .«fcvt_float_aarch64_instrs_float_convert_fp»).all
      (fun c => w &&& c.1 != c.2) = true := by
    rw [show Form.reserved .«fcvt_float_aarch64_instrs_float_convert_fp» = [(0xFFFFFC00#32,
        0x1E634000#32)] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact cube0
  exact (form_contra_res c.none IsaWitness.Std.Form.«fcvt_float_aarch64_instrs_float_convert_fp»
    (List.mem_of_getElem? (i := 172) (by rfl)) pat r0).elim

end IsaWitness.ModelIface.Decode.Raise
