/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Base.Decode.SimdSegments
public import IsaWitness.Std.Forms.ScalarFP.FmovGenValue
public import IsaWitness.Std.Forms.ScalarFP.ToIntForms
public import IsaWitness.Std.Forms.ScalarFP.FmovGenForm.Defs
import all IsaWitness.Std.Forms.ScalarFP.FmovGenForm.Defs

@[expose] public section

/-! Exact FMOV (general): `FMOV <Wd|Xd>, <Hn|Sn|Dn|Vn.D[1]>` and back. The accepted shapes are W/S, X/D, W/H and X/H
(FEAT_FP16) and X with the upper doubleword of a vector; every other `sf:ftype:rmode<0>` is UNDEFINED. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.ScalarFP.FmovGen

def invalid (bti : Bool) : Prog :=
  EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))

private theorem invalid_reads (bti : Bool) : (invalid bti).Reads Convert.reads :=
  EodCases.eodW_reads Convert.btiReads bti (.raise (fun _ _ _ => rfl))

private theorem invalid_run (bti : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (invalid bti).run s = (do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ()) : SailM Unit) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm

private theorem field_sf (x : Fields) : (encode x).extractLsb' 31 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_ftype (x : Fields) : (encode x).extractLsb' 22 2 = x.ftype := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rmode (x : Fields) : (encode x).extractLsb' 19 2 = 0#1 +++ x.r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opcode (x : Fields) : (encode x).extractLsb' 16 3 = 3#2 +++ x.o := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_r (x : Fields) : (encode x).extractLsb' 19 1 = x.r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_o (x : Fields) : (encode x).extractLsb' 16 1 = x.o := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : (encode x).extractLsb' 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rd (x : Fields) : (encode x).extractLsb' 0 5 = x.rd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0x7F36FC00#32 = 0x1E260000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_sf := field_sf x
  rw [h, field_sf] at h_sf
  have h_ftype := field_ftype x
  rw [h, field_ftype] at h_ftype
  have h_r := field_r x
  rw [h, field_r] at h_r
  have h_o := field_o x
  rw [h, field_o] at h_o
  have h_rn := field_rn x
  rw [h, field_rn] at h_rn
  have h_rd := field_rd x
  rw [h, field_rd] at h_rd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 31 1, word.extractLsb' 22 2, word.extractLsb' 19 1, word.extractLsb' 16 1,
    word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0x7F36FC00#32 = 0x1E260000#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

theorem binding (x : Fields) : RealBinding (encode x) 295 (fun real _ =>
    decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real) x.rd x.rn (3#2 +++ x.o) (0#1 +++ x.r)
      x.ftype x.sf) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0x7F36FC00#32 = 0x1E260000#32 := encode_mask x
  let segments := blocks (real := real) pc (encode x)
  have segmentIndex : 3 < segments.length := by
    change 3 < 16
    decide
  let arm := List.get segments[3] ⟨41, by change 41 < 43; decide⟩
  have winner : segments[3].find? (fun entry => entry.route.see == 295) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 3 0x7F36FC00#32 0x1E260000#32 none 295 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 3 segmentIndex none 295 arm pinned
    (restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  rw [exactCall]
  change decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real) (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 16 3) (Sail.BitVec.slice (encode x) 19 2) (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 31 1) { s with regs := Register.SEE.set 295 s.regs } = _
  simp only [Sail.BitVec.slice, field_rd, field_rn, field_opcode, field_rmode, field_ftype, field_sf]

noncomputable def valid (bti : Bool) (k : Kind) (x : Fields) : Prog :=
  EodCases.eodW bti (program k (x.o == 1#1) x.rd x.rn)

/-- The decode's shape check: `ftype` picks the float size, `rmode<0>` the upper-half move. -/
noncomputable def tail (bti : Bool) (x : Fields) : Prog :=
  if x.r == 0#1 then
    if x.ftype == 0#2 then (if x.sf == 0#1 then valid bti .single x else invalid bti)
    else if x.ftype == 1#2 then (if x.sf == 1#1 then valid bti .double x else invalid bti)
    else if x.ftype == 2#2 then invalid bti
    else testRegs (fun r => featureAt r .FEAT_FP16)
      (valid bti (if x.sf == 1#1 then .halfX else .halfW) x) (invalid bti)
  else if x.ftype == 2#2 && x.sf == 1#1 then valid bti .top x else invalid bti

noncomputable def body (real : Type) [SailReal real] (bti : Bool) (x : Fields) : Prog :=
  (Case.ofLawful [] (fun _ _ _ x => BtiStep.bumps sites (tail bti x)) .done).prog real x

private theorem tail_reads (bti : Bool) (x : Fields) : (tail bti x).Reads Convert.reads := by
  have accepted (k : Kind) : (valid bti k x).Reads Convert.reads :=
    EodCases.eodW_reads Convert.btiReads bti (program_reads k _ x.rd x.rn)
  have rejected := invalid_reads bti
  unfold tail
  repeat' split
  all_goals first
    | exact accepted _
    | exact rejected
    | (apply testRegs_reads _ (accepted _) rejected
       exact fun _ _ h => FeatureGate.feature_agree .FEAT_FP16 h
        (Convert.access _ (by decide : Loc.field .FeatureImpl ∈ accessReads)))

theorem body_reads (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    (body real bti x).Reads Convert.reads := by
  classical
  by_cases lawful : SailReal.Laws real
  · letI := lawful
    rw [body, Case.ofLawful_prog]
    exact BtiStep.bumps_reads _ _ (tail_reads bti x)
  · simpa only [body, Case.ofLawful, dite_eq_right lawful] using
      (Prog.Reads.done : (.done : Prog).Reads Convert.reads)

private theorem valid_run (bti : Bool) (k : Kind) (x : Fields) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (valid bti k x).run s = EStateM.bind (__ArmCertEndOfDecode ())
      (fun _ => if (x.o == 1#1) then modelI k x.rd x.rn else modelF k x.rd x.rn) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 (model_run k _ x.rd x.rn s cfg)).symm

section exec
variable {real : Type} [SailReal real] (rd rn : BitVec 5) (mode : FPRounding) (u : Bool)
private theorem exS0 : execute_aarch64_instrs_float_convert_int (real := real) rd.toNat 32 32 rn.toNat
    .FPConvOp_MOV_FtoI 0 mode u = modelF .single rd rn := execute_eq .single false rd rn mode u
private theorem exS1 : execute_aarch64_instrs_float_convert_int (real := real) rd.toNat 32 32 rn.toNat
    .FPConvOp_MOV_ItoF 0 mode u = modelI .single rd rn := execute_eq .single true rd rn mode u
private theorem exD0 : execute_aarch64_instrs_float_convert_int (real := real) rd.toNat 64 64 rn.toNat
    .FPConvOp_MOV_FtoI 0 mode u = modelF .double rd rn := execute_eq .double false rd rn mode u
private theorem exD1 : execute_aarch64_instrs_float_convert_int (real := real) rd.toNat 64 64 rn.toNat
    .FPConvOp_MOV_ItoF 0 mode u = modelI .double rd rn := execute_eq .double true rd rn mode u
private theorem exHW0 : execute_aarch64_instrs_float_convert_int (real := real) rd.toNat 16 32 rn.toNat
    .FPConvOp_MOV_FtoI 0 mode u = modelF .halfW rd rn := execute_eq .halfW false rd rn mode u
private theorem exHW1 : execute_aarch64_instrs_float_convert_int (real := real) rd.toNat 16 32 rn.toNat
    .FPConvOp_MOV_ItoF 0 mode u = modelI .halfW rd rn := execute_eq .halfW true rd rn mode u
private theorem exHX0 : execute_aarch64_instrs_float_convert_int (real := real) rd.toNat 16 64 rn.toNat
    .FPConvOp_MOV_FtoI 0 mode u = modelF .halfX rd rn := execute_eq .halfX false rd rn mode u
private theorem exHX1 : execute_aarch64_instrs_float_convert_int (real := real) rd.toNat 16 64 rn.toNat
    .FPConvOp_MOV_ItoF 0 mode u = modelI .halfX rd rn := execute_eq .halfX true rd rn mode u
private theorem exT0 : execute_aarch64_instrs_float_convert_int (real := real) rd.toNat 64 64 rn.toNat
    .FPConvOp_MOV_FtoI 1 mode u = modelF .top rd rn := execute_eq .top false rd rn mode u
private theorem exT1 : execute_aarch64_instrs_float_convert_int (real := real) rd.toNat 64 64 rn.toNat
    .FPConvOp_MOV_ItoF 1 mode u = modelI .top rd rn := execute_eq .top true rd rn mode u
end exec

private theorem iteB {α β : Type} (c : Prop) [Decidable c] (a b : SailM α) (k : α → SailM β) :
    ((if c then a else b) >>= k) = (if c then a >>= k else b >>= k) := by
  split <;> rfl

private theorem throwB {α β : Type} (e : exception) (k : α → SailM β) :
    ((sailThrow e : SailM α) >>= k) = sailThrow e := by
  funext u; rfl

private theorem fp16 : HaveFP16Ext () = (fun u => EStateM.Result.ok (featureAt u.regs .FEAT_FP16) u : SailM Bool) :=
  funext (feature_run .FEAT_FP16)

private theorem decode_0_0 (real : Type) [SailReal real] (bti : Bool) (r o : BitVec 1) (rn rd : BitVec 5)
    (s : State) (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real) rd rn (3#2 +++ o) (0#1 +++ r) 0#2 0#1 s =
      (BtiStep.bumps sites (tail bti ⟨0#1, 0#2, r, o, rn, rd⟩)).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have sel00 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel10 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel01 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have sel11 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have bit0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 0#1 : BitVec 3) 0]) == 1#1) = false := by
    decide
  have bit1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 1#1 : BitVec 3) 0]) == 1#1) = true := by
    decide
  rw [BtiStep.run_bumps]
  let t := BtiStep.bumpsState sites s
  have ht : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (tail bti _).run t
  rcases AddSubImm.bit1_cases r with rfl | rfl <;>
  rcases AddSubImm.bit1_cases o with rfl | rfl <;>
  cases hp : featureAt t.regs .FEAT_FP16 <;>
    simp (config := {decide := true}) only [tail, testRegs, Prog.run_test, hp, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run _ _ _ _ hbT cfgT] | rw [invalid_run _ _ hbT cfgT]
  all_goals
    unfold decode_fmov_float_gen_aarch64_instrs_float_convert_int
    simp (config := {decide := true}) only [sel00, sel01, sel10, sel11, bit0, bit1, Sail.BitVec.castWidth_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [bind, EStateM.bind, PreSail.occLabel,
      undefined_FPConvOp, undefined_FPRounding, PreSail.internal_pick_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      beq_self_eq_true, ite_true]
    simp (config := {decide := true}) only [nat, Sail.Int.toNatChecked, Int.reduceToNat, Bool.false_eq_true,
      Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte, exS0, exS1, exD0, exD1, exHW0, exHW1, exHX0, exHX1, exT0, exT1]
    try rfl
  all_goals
    simp only [HaveFP16Ext, IsFeatureImplemented, featureAt, bind, EStateM.bind, PreSail.readReg_apply, pure,
      EStateM.pure]
    first
    | have hpS : (Register.FeatureImpl.get s.regs)[(num_of_Feature Feature.FEAT_FP16).toNat]! = true := by
        rw [← ht]; exact hp
      simp (config := {decide := true}) only [hpS, EStateM.bind, EStateM.pure, Bool.true_eq,
        Bool.false_eq_true, ↓reduceIte, nat, Sail.Int.toNatChecked, Int.reduceToNat, Int.natCast_nonneg,
        Int.toNat_natCast, exHW0, exHW1, exHX0, exHX1]
    | have hpS : (Register.FeatureImpl.get s.regs)[(num_of_Feature Feature.FEAT_FP16).toNat]! = false := by
        rw [← ht]; exact hp
      simp (config := {decide := true}) only [hpS, EStateM.bind, EStateM.pure, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, nat, Sail.Int.toNatChecked, Int.reduceToNat, Int.natCast_nonneg,
      Int.toNat_natCast, exHW0, exHW1, exHX0, exHX1]
    try rfl
  all_goals
    rcases hE : __ArmCertEndOfDecode () t with ⟨a, s'⟩ | ⟨e, s'⟩ <;> erw [hE] <;> rfl

private theorem decode_0_1 (real : Type) [SailReal real] (bti : Bool) (r o : BitVec 1) (rn rd : BitVec 5)
    (s : State) (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real) rd rn (3#2 +++ o) (0#1 +++ r) 1#2 0#1 s =
      (BtiStep.bumps sites (tail bti ⟨0#1, 1#2, r, o, rn, rd⟩)).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have sel00 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel10 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel01 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have sel11 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have bit0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 0#1 : BitVec 3) 0]) == 1#1) = false := by
    decide
  have bit1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 1#1 : BitVec 3) 0]) == 1#1) = true := by
    decide
  rw [BtiStep.run_bumps]
  let t := BtiStep.bumpsState sites s
  have ht : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (tail bti _).run t
  rcases AddSubImm.bit1_cases r with rfl | rfl <;>
  rcases AddSubImm.bit1_cases o with rfl | rfl <;>
  cases hp : featureAt t.regs .FEAT_FP16 <;>
    simp (config := {decide := true}) only [tail, testRegs, Prog.run_test, hp, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run _ _ _ _ hbT cfgT] | rw [invalid_run _ _ hbT cfgT]
  all_goals
    unfold decode_fmov_float_gen_aarch64_instrs_float_convert_int
    simp (config := {decide := true}) only [sel00, sel01, sel10, sel11, bit0, bit1, Sail.BitVec.castWidth_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [bind, EStateM.bind, PreSail.occLabel,
      undefined_FPConvOp, undefined_FPRounding, PreSail.internal_pick_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      beq_self_eq_true, ite_true]
    simp (config := {decide := true}) only [nat, Sail.Int.toNatChecked, Int.reduceToNat, Bool.false_eq_true,
      Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte, exS0, exS1, exD0, exD1, exHW0, exHW1, exHX0, exHX1, exT0, exT1]
    try rfl
  all_goals
    simp only [HaveFP16Ext, IsFeatureImplemented, featureAt, bind, EStateM.bind, PreSail.readReg_apply, pure,
      EStateM.pure]
    first
    | have hpS : (Register.FeatureImpl.get s.regs)[(num_of_Feature Feature.FEAT_FP16).toNat]! = true := by
        rw [← ht]; exact hp
      simp (config := {decide := true}) only [hpS, EStateM.bind, EStateM.pure, Bool.true_eq,
        Bool.false_eq_true, ↓reduceIte, nat, Sail.Int.toNatChecked, Int.reduceToNat, Int.natCast_nonneg,
        Int.toNat_natCast, exHW0, exHW1, exHX0, exHX1]
    | have hpS : (Register.FeatureImpl.get s.regs)[(num_of_Feature Feature.FEAT_FP16).toNat]! = false := by
        rw [← ht]; exact hp
      simp (config := {decide := true}) only [hpS, EStateM.bind, EStateM.pure, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, nat, Sail.Int.toNatChecked, Int.reduceToNat, Int.natCast_nonneg,
      Int.toNat_natCast, exHW0, exHW1, exHX0, exHX1]
    try rfl
  all_goals
    rcases hE : __ArmCertEndOfDecode () t with ⟨a, s'⟩ | ⟨e, s'⟩ <;> erw [hE] <;> rfl

private theorem decode_0_2 (real : Type) [SailReal real] (bti : Bool) (r o : BitVec 1) (rn rd : BitVec 5)
    (s : State) (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real) rd rn (3#2 +++ o) (0#1 +++ r) 2#2 0#1 s =
      (BtiStep.bumps sites (tail bti ⟨0#1, 2#2, r, o, rn, rd⟩)).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have sel00 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel10 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel01 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have sel11 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have bit0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 0#1 : BitVec 3) 0]) == 1#1) = false := by
    decide
  have bit1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 1#1 : BitVec 3) 0]) == 1#1) = true := by
    decide
  rw [BtiStep.run_bumps]
  let t := BtiStep.bumpsState sites s
  have ht : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (tail bti _).run t
  rcases AddSubImm.bit1_cases r with rfl | rfl <;>
  rcases AddSubImm.bit1_cases o with rfl | rfl <;>
  cases hp : featureAt t.regs .FEAT_FP16 <;>
    simp (config := {decide := true}) only [tail, testRegs, Prog.run_test, hp, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run _ _ _ _ hbT cfgT] | rw [invalid_run _ _ hbT cfgT]
  all_goals
    unfold decode_fmov_float_gen_aarch64_instrs_float_convert_int
    simp (config := {decide := true}) only [sel00, sel01, sel10, sel11, bit0, bit1, Sail.BitVec.castWidth_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [bind, EStateM.bind, PreSail.occLabel,
      undefined_FPConvOp, undefined_FPRounding, PreSail.internal_pick_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      beq_self_eq_true, ite_true]
    simp (config := {decide := true}) only [nat, Sail.Int.toNatChecked, Int.reduceToNat, Bool.false_eq_true,
      Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte, exS0, exS1, exD0, exD1, exHW0, exHW1, exHX0, exHX1, exT0, exT1]
    try rfl
  all_goals
    simp only [HaveFP16Ext, IsFeatureImplemented, featureAt, bind, EStateM.bind, PreSail.readReg_apply, pure,
      EStateM.pure]
    first
    | have hpS : (Register.FeatureImpl.get s.regs)[(num_of_Feature Feature.FEAT_FP16).toNat]! = true := by
        rw [← ht]; exact hp
      simp (config := {decide := true}) only [hpS, EStateM.bind, EStateM.pure, Bool.true_eq,
        Bool.false_eq_true, ↓reduceIte, nat, Sail.Int.toNatChecked, Int.reduceToNat, Int.natCast_nonneg,
        Int.toNat_natCast, exHW0, exHW1, exHX0, exHX1]
    | have hpS : (Register.FeatureImpl.get s.regs)[(num_of_Feature Feature.FEAT_FP16).toNat]! = false := by
        rw [← ht]; exact hp
      simp (config := {decide := true}) only [hpS, EStateM.bind, EStateM.pure, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, nat, Sail.Int.toNatChecked, Int.reduceToNat, Int.natCast_nonneg,
      Int.toNat_natCast, exHW0, exHW1, exHX0, exHX1]
    try rfl
  all_goals
    rcases hE : __ArmCertEndOfDecode () t with ⟨a, s'⟩ | ⟨e, s'⟩ <;> erw [hE] <;> rfl

private theorem decode_0_3 (real : Type) [SailReal real] (bti : Bool) (r o : BitVec 1) (rn rd : BitVec 5)
    (s : State) (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real) rd rn (3#2 +++ o) (0#1 +++ r) 3#2 0#1 s =
      (BtiStep.bumps sites (tail bti ⟨0#1, 3#2, r, o, rn, rd⟩)).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have sel00 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel10 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel01 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have sel11 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have bit0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 0#1 : BitVec 3) 0]) == 1#1) = false := by
    decide
  have bit1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 1#1 : BitVec 3) 0]) == 1#1) = true := by
    decide
  rw [BtiStep.run_bumps]
  let t := BtiStep.bumpsState sites s
  have ht : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (tail bti _).run t
  rcases AddSubImm.bit1_cases r with rfl | rfl <;>
  rcases AddSubImm.bit1_cases o with rfl | rfl <;>
  cases hp : featureAt t.regs .FEAT_FP16 <;>
    simp (config := {decide := true}) only [tail, testRegs, Prog.run_test, hp, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run _ _ _ _ hbT cfgT] | rw [invalid_run _ _ hbT cfgT]
  all_goals
    unfold decode_fmov_float_gen_aarch64_instrs_float_convert_int
    simp (config := {decide := true}) only [sel00, sel01, sel10, sel11, bit0, bit1, Sail.BitVec.castWidth_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp (config := {decide := true}) only [iteB, throwB, bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
    have hpS : featureAt s.regs .FEAT_FP16 = _ := ht ▸ hp
    simp only [fp16, hpS, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, PreSail.occLabel,
      undefined_FPConvOp, undefined_FPRounding, PreSail.internal_pick_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      beq_self_eq_true, ite_true]
    try simp (config := {decide := true}) only [nat, Sail.Int.toNatChecked, Int.reduceToNat, Bool.false_eq_true, Bool.true_eq,
      Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte, exHW0, exHW1, exHX0, exHX1]
    all_goals first
    | done
    | rfl
    | (rcases hE : __ArmCertEndOfDecode () t with ⟨a, s'⟩ | ⟨e, s'⟩ <;> simp only [hE] <;> rfl)

private theorem decode_1_0 (real : Type) [SailReal real] (bti : Bool) (r o : BitVec 1) (rn rd : BitVec 5)
    (s : State) (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real) rd rn (3#2 +++ o) (0#1 +++ r) 0#2 1#1 s =
      (BtiStep.bumps sites (tail bti ⟨1#1, 0#2, r, o, rn, rd⟩)).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have sel00 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel10 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel01 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have sel11 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have bit0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 0#1 : BitVec 3) 0]) == 1#1) = false := by
    decide
  have bit1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 1#1 : BitVec 3) 0]) == 1#1) = true := by
    decide
  rw [BtiStep.run_bumps]
  let t := BtiStep.bumpsState sites s
  have ht : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (tail bti _).run t
  rcases AddSubImm.bit1_cases r with rfl | rfl <;>
  rcases AddSubImm.bit1_cases o with rfl | rfl <;>
  cases hp : featureAt t.regs .FEAT_FP16 <;>
    simp (config := {decide := true}) only [tail, testRegs, Prog.run_test, hp, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run _ _ _ _ hbT cfgT] | rw [invalid_run _ _ hbT cfgT]
  all_goals
    unfold decode_fmov_float_gen_aarch64_instrs_float_convert_int
    simp (config := {decide := true}) only [sel00, sel01, sel10, sel11, bit0, bit1, Sail.BitVec.castWidth_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [bind, EStateM.bind, PreSail.occLabel,
      undefined_FPConvOp, undefined_FPRounding, PreSail.internal_pick_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      beq_self_eq_true, ite_true]
    simp (config := {decide := true}) only [nat, Sail.Int.toNatChecked, Int.reduceToNat, Bool.false_eq_true,
      Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte, exS0, exS1, exD0, exD1, exHW0, exHW1, exHX0, exHX1, exT0, exT1]
    try rfl
  all_goals
    simp only [HaveFP16Ext, IsFeatureImplemented, featureAt, bind, EStateM.bind, PreSail.readReg_apply, pure,
      EStateM.pure]
    first
    | have hpS : (Register.FeatureImpl.get s.regs)[(num_of_Feature Feature.FEAT_FP16).toNat]! = true := by
        rw [← ht]; exact hp
      simp (config := {decide := true}) only [hpS, EStateM.bind, EStateM.pure, Bool.true_eq,
        Bool.false_eq_true, ↓reduceIte, nat, Sail.Int.toNatChecked, Int.reduceToNat, Int.natCast_nonneg,
        Int.toNat_natCast, exHW0, exHW1, exHX0, exHX1]
    | have hpS : (Register.FeatureImpl.get s.regs)[(num_of_Feature Feature.FEAT_FP16).toNat]! = false := by
        rw [← ht]; exact hp
      simp (config := {decide := true}) only [hpS, EStateM.bind, EStateM.pure, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, nat, Sail.Int.toNatChecked, Int.reduceToNat, Int.natCast_nonneg,
      Int.toNat_natCast, exHW0, exHW1, exHX0, exHX1]
    try rfl
  all_goals
    rcases hE : __ArmCertEndOfDecode () t with ⟨a, s'⟩ | ⟨e, s'⟩ <;> erw [hE] <;> rfl

private theorem decode_1_1 (real : Type) [SailReal real] (bti : Bool) (r o : BitVec 1) (rn rd : BitVec 5)
    (s : State) (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real) rd rn (3#2 +++ o) (0#1 +++ r) 1#2 1#1 s =
      (BtiStep.bumps sites (tail bti ⟨1#1, 1#2, r, o, rn, rd⟩)).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have sel00 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel10 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel01 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have sel11 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have bit0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 0#1 : BitVec 3) 0]) == 1#1) = false := by
    decide
  have bit1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 1#1 : BitVec 3) 0]) == 1#1) = true := by
    decide
  rw [BtiStep.run_bumps]
  let t := BtiStep.bumpsState sites s
  have ht : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (tail bti _).run t
  rcases AddSubImm.bit1_cases r with rfl | rfl <;>
  rcases AddSubImm.bit1_cases o with rfl | rfl <;>
  cases hp : featureAt t.regs .FEAT_FP16 <;>
    simp (config := {decide := true}) only [tail, testRegs, Prog.run_test, hp, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run _ _ _ _ hbT cfgT] | rw [invalid_run _ _ hbT cfgT]
  all_goals
    unfold decode_fmov_float_gen_aarch64_instrs_float_convert_int
    simp (config := {decide := true}) only [sel00, sel01, sel10, sel11, bit0, bit1, Sail.BitVec.castWidth_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [bind, EStateM.bind, PreSail.occLabel,
      undefined_FPConvOp, undefined_FPRounding, PreSail.internal_pick_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      beq_self_eq_true, ite_true]
    simp (config := {decide := true}) only [nat, Sail.Int.toNatChecked, Int.reduceToNat, Bool.false_eq_true,
      Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte, exS0, exS1, exD0, exD1, exHW0, exHW1, exHX0, exHX1, exT0, exT1]
    try rfl
  all_goals
    simp only [HaveFP16Ext, IsFeatureImplemented, featureAt, bind, EStateM.bind, PreSail.readReg_apply, pure,
      EStateM.pure]
    first
    | have hpS : (Register.FeatureImpl.get s.regs)[(num_of_Feature Feature.FEAT_FP16).toNat]! = true := by
        rw [← ht]; exact hp
      simp (config := {decide := true}) only [hpS, EStateM.bind, EStateM.pure, Bool.true_eq,
        Bool.false_eq_true, ↓reduceIte, nat, Sail.Int.toNatChecked, Int.reduceToNat, Int.natCast_nonneg,
        Int.toNat_natCast, exHW0, exHW1, exHX0, exHX1]
    | have hpS : (Register.FeatureImpl.get s.regs)[(num_of_Feature Feature.FEAT_FP16).toNat]! = false := by
        rw [← ht]; exact hp
      simp (config := {decide := true}) only [hpS, EStateM.bind, EStateM.pure, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, nat, Sail.Int.toNatChecked, Int.reduceToNat, Int.natCast_nonneg,
      Int.toNat_natCast, exHW0, exHW1, exHX0, exHX1]
    try rfl
  all_goals
    rcases hE : __ArmCertEndOfDecode () t with ⟨a, s'⟩ | ⟨e, s'⟩ <;> erw [hE] <;> rfl

private theorem decode_1_2 (real : Type) [SailReal real] (bti : Bool) (r o : BitVec 1) (rn rd : BitVec 5)
    (s : State) (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real) rd rn (3#2 +++ o) (0#1 +++ r) 2#2 1#1 s =
      (BtiStep.bumps sites (tail bti ⟨1#1, 2#2, r, o, rn, rd⟩)).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have sel00 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel10 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel01 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have sel11 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have bit0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 0#1 : BitVec 3) 0]) == 1#1) = false := by
    decide
  have bit1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 1#1 : BitVec 3) 0]) == 1#1) = true := by
    decide
  rw [BtiStep.run_bumps]
  let t := BtiStep.bumpsState sites s
  have ht : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (tail bti _).run t
  rcases AddSubImm.bit1_cases r with rfl | rfl <;>
  rcases AddSubImm.bit1_cases o with rfl | rfl <;>
  cases hp : featureAt t.regs .FEAT_FP16 <;>
    simp (config := {decide := true}) only [tail, testRegs, Prog.run_test, hp, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run _ _ _ _ hbT cfgT] | rw [invalid_run _ _ hbT cfgT]
  all_goals
    unfold decode_fmov_float_gen_aarch64_instrs_float_convert_int
    simp (config := {decide := true}) only [sel00, sel01, sel10, sel11, bit0, bit1, Sail.BitVec.castWidth_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [bind, EStateM.bind, PreSail.occLabel,
      undefined_FPConvOp, undefined_FPRounding, PreSail.internal_pick_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      beq_self_eq_true, ite_true]
    simp (config := {decide := true}) only [nat, Sail.Int.toNatChecked, Int.reduceToNat, Bool.false_eq_true,
      Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte, exS0, exS1, exD0, exD1, exHW0, exHW1, exHX0, exHX1, exT0, exT1]
    try rfl
  all_goals
    simp only [HaveFP16Ext, IsFeatureImplemented, featureAt, bind, EStateM.bind, PreSail.readReg_apply, pure,
      EStateM.pure]
    first
    | have hpS : (Register.FeatureImpl.get s.regs)[(num_of_Feature Feature.FEAT_FP16).toNat]! = true := by
        rw [← ht]; exact hp
      simp (config := {decide := true}) only [hpS, EStateM.bind, EStateM.pure, Bool.true_eq,
        Bool.false_eq_true, ↓reduceIte, nat, Sail.Int.toNatChecked, Int.reduceToNat, Int.natCast_nonneg,
        Int.toNat_natCast, exHW0, exHW1, exHX0, exHX1]
    | have hpS : (Register.FeatureImpl.get s.regs)[(num_of_Feature Feature.FEAT_FP16).toNat]! = false := by
        rw [← ht]; exact hp
      simp (config := {decide := true}) only [hpS, EStateM.bind, EStateM.pure, Bool.true_eq,
      Bool.false_eq_true, ↓reduceIte, nat, Sail.Int.toNatChecked, Int.reduceToNat, Int.natCast_nonneg,
      Int.toNat_natCast, exHW0, exHW1, exHX0, exHX1]
    try rfl
  all_goals
    rcases hE : __ArmCertEndOfDecode () t with ⟨a, s'⟩ | ⟨e, s'⟩ <;> erw [hE] <;> rfl

private theorem decode_1_3 (real : Type) [SailReal real] (bti : Bool) (r o : BitVec 1) (rn rd : BitVec 5)
    (s : State) (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real) rd rn (3#2 +++ o) (0#1 +++ r) 3#2 1#1 s =
      (BtiStep.bumps sites (tail bti ⟨1#1, 3#2, r, o, rn, rd⟩)).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have sel00 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel10 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel01 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have sel11 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++ (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have bit0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 0#1 : BitVec 3) 0]) == 1#1) = false := by
    decide
  have bit1 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2 +++ 1#1 : BitVec 3) 0]) == 1#1) = true := by
    decide
  rw [BtiStep.run_bumps]
  let t := BtiStep.bumpsState sites s
  have ht : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (tail bti _).run t
  rcases AddSubImm.bit1_cases r with rfl | rfl <;>
  rcases AddSubImm.bit1_cases o with rfl | rfl <;>
  cases hp : featureAt t.regs .FEAT_FP16 <;>
    simp (config := {decide := true}) only [tail, testRegs, Prog.run_test, hp, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run _ _ _ _ hbT cfgT] | rw [invalid_run _ _ hbT cfgT]
  all_goals
    unfold decode_fmov_float_gen_aarch64_instrs_float_convert_int
    simp (config := {decide := true}) only [sel00, sel01, sel10, sel11, bit0, bit1, Sail.BitVec.castWidth_eq,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp (config := {decide := true}) only [iteB, throwB, bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
    have hpS : featureAt s.regs .FEAT_FP16 = _ := ht ▸ hp
    simp only [fp16, hpS, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, PreSail.occLabel,
      undefined_FPConvOp, undefined_FPRounding, PreSail.internal_pick_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      beq_self_eq_true, ite_true]
    try simp (config := {decide := true}) only [nat, Sail.Int.toNatChecked, Int.reduceToNat, Bool.false_eq_true, Bool.true_eq,
      Int.natCast_nonneg, Int.toNat_natCast, ↓reduceIte, exHW0, exHW1, exHX0, exHX1]
    all_goals first
    | done
    | rfl
    | (rcases hE : __ArmCertEndOfDecode () t with ⟨a, s'⟩ | ⟨e, s'⟩ <;> simp only [hE] <;> rfl)

private theorem decode_run (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (x : Fields) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real) x.rd x.rn (3#2 +++ x.o) (0#1 +++ x.r)
      x.ftype x.sf s = (body real bti x).run s := by
  rw [body, Case.ofLawful_prog]
  rcases x with ⟨sf, ftype, r, o, rn, rd⟩
  rcases AddSubImm.bit1_cases sf with rfl | rfl <;>
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  · exact decode_0_0 real bti r o rn rd s hb cfg
  · exact decode_0_1 real bti r o rn rd s hb cfg
  · exact decode_0_2 real bti r o rn rd s hb cfg
  · exact decode_0_3 real bti r o rn rd s hb cfg
  · exact decode_1_0 real bti r o rn rd s hb cfg
  · exact decode_1_1 real bti r o rn rd s hb cfg
  · exact decode_1_2 real bti r o rn rd s hb cfg
  · exact decode_1_3 real bti r o rn rd s hb cfg

noncomputable def spec : FormSpec form :=
  { Sign.RealEndOfDecode.spec body Convert.reads body_reads encode encode_mask encode_inj
       (fun w h _ => encode_onto w h) (by decide) rfl with
    lawful := true
    lawful_fp := fun _ => rfl }

theorem step : spec.Step := by
  change StepTheoremLawful spec
  intro c hc real _ _ x pc s ready hctx
  have exactDecode (bti : Bool) (hb : featureAt s.regs .FEAT_BTI = bti) :
      __DecodeA64 (real := real) pc (encode x) s =
        ((Sign.RealEndOfDecode.caseB body 295 bti).prog real x).run s := by
    rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
    exact decode_run real bti x _ hb (ReadyBtiStep.preparedConfig ready 295 [])
  change c ∈ [Sign.RealEndOfDecode.caseB body 295 false,
    Sign.RealEndOfDecode.caseB body 295 true] at hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact exactDecode false (by simpa [Atom.holds] using hctx _ (List.Mem.head _))
  · have same := List.mem_singleton.mp hc
    subst c
    exact exactDecode true (by simpa [Atom.holds] using hctx _ (List.Mem.head _))

private theorem tail_effects (bti : Bool) (x : Fields) : ToInt.EffectsOf (tail bti x) := by
  have accepted (k : Kind) : ToInt.EffectsOf (valid bti k x) :=
    ToInt.eod_effects bti (program_effects k _ x.rd x.rn)
  have rejected : ToInt.EffectsOf (invalid bti) := ToInt.eod_effects bti (.raise _)
  unfold tail
  repeat' split
  all_goals first
    | exact accepted _
    | exact rejected
    | exact .test (accepted _) rejected

private theorem body_effects (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    ToInt.EffectsOf (body real bti x) := by
  classical
  by_cases lawful : SailReal.Laws real
  · letI := lawful
    rw [body, Case.ofLawful_prog]
    exact .bumps sites (tail_effects bti x)
  · simpa only [body, Case.ofLawful, dite_eq_right lawful] using
      (ProgramEffects.done : ToInt.EffectsOf .done)

theorem case_effects (c : Case Fields) (hc : c ∈ spec.cases)
    (real : Type) [SailReal real] (x : Fields) : ToInt.EffectsOf (c.prog real x) :=
  ToInt.cases_effects body form.seeIndex body_effects c hc real x

noncomputable def effects : FormEffects spec where
  writes := ToInt.writes
  writes_ok c hc real _ x := (case_effects c hc real x).writes
  calls := ScalarFP.calls
  calls_ok c hc real _ x := (case_effects c hc real x).calls
  choices := ScalarFP.choices
  choices_ok c hc real _ x := (case_effects c hc real x).choices
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec

end IsaWitness.Std.Forms.ScalarFP.FmovGen
