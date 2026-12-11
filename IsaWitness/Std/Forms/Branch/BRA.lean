/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Kit.EodCases
public import IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Std.Forms.Branch.AuthCore
public import IsaWitness.Std.Forms.AddSubImm.Core

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
namespace IsaWitness.Std.Forms.Branch.BRA
abbrev form : Form := .«bra_aarch64_instrs_branch_unconditional_register»

structure Fields where
  Z : BitVec 1
  M : BitVec 1
  Rn : BitVec 5
  Rm : BitVec 5

def encode (x : Fields) : BitVec 32 := 107#7 +++ x.Z +++ 993#13 +++ x.M +++ x.Rn +++ x.Rm

private theorem field_Z (x : Fields) :
    (encode x).extractLsb' 24 1 = x.Z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_M (x : Fields) :
    (encode x).extractLsb' 10 1 = x.M := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rn (x : Fields) :
    (encode x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_Rm (x : Fields) :
    (encode x).extractLsb' 0 5 = x.Rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xfefff800#32 = 0xd61f0800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_Z := field_Z x
  rw [h, field_Z] at h_Z
  have h_M := field_M x
  rw [h, field_M] at h_M
  have h_Rn := field_Rn x
  rw [h, field_Rn] at h_Rn
  have h_Rm := field_Rm x
  rw [h, field_Rm] at h_Rm
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 24 1, word.extractLsb' 10 1, word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xfefff800#32 = 0xd61f0800#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

private theorem binding (x : Fields) :
    Binding (encode x) 93 (decode_bra_aarch64_instrs_branch_unconditional_register x.Rm x.Rn x.M 1#1 0#2 x.Z) := by
  constructor
  intro real _ pc s ready
  have tag_25_4 :
      (Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb (encode x) 28 25)) =
        11#4 := sliceOfMask (lo := 25) (len := 4) (encode_mask x) (by decide)
  have tag_26_3 :
      (Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb (encode x) 28 26)) =
        5#3 := sliceOfMask (lo := 26) (len := 3) (encode_mask x) (by decide)
  have tag_25_3 :
      (Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb (encode x) 27 25)) =
        3#3 := sliceOfMask (lo := 25) (len := 3) (encode_mask x) (by decide)
  have tag_25_1 :
      (Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb (encode x) 25 25)) =
        1#1 := sliceOfMask (lo := 25) (len := 1) (encode_mask x) (by decide)
  have tag_27_1 :
      (Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb (encode x) 27 27)) =
        0#1 := sliceOfMask (lo := 27) (len := 1) (encode_mask x) (by decide)
  have tag_31_1 :
      (Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb (encode x) 31 31)) =
        1#1 := sliceOfMask (lo := 31) (len := 1) (encode_mask x) (by decide)
  rw [ArmFull.Functions.__DecodeA64]
  simp (config := {decide := true}) only [tag_25_4, tag_26_3, tag_25_3, tag_25_1, tag_27_1, tag_31_1,
    BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have slice_11_1 : (encode x).extractLsb' 11 1 = 1#1 := by
    exact sliceOfMask (lo := 11) (len := 1) (encode_mask x) (by decide)
  have slice_11_13 : (encode x).extractLsb' 11 13 = 993#13 := by
    exact sliceOfMask (lo := 11) (len := 13) (encode_mask x) (by decide)
  have slice_21_2 : (encode x).extractLsb' 21 2 = 0#2 := by
    exact sliceOfMask (lo := 21) (len := 2) (encode_mask x) (by decide)
  have slice_25_7 : (encode x).extractLsb' 25 7 = 107#7 := by
    exact sliceOfMask (lo := 25) (len := 7) (encode_mask x) (by decide)
  have slice_26_6 : (encode x).extractLsb' 26 6 = 53#6 := by
    exact sliceOfMask (lo := 26) (len := 6) (encode_mask x) (by decide)
  have reject_10_22_3489992 : ((encode x).extractLsb' 10 22 == 3489992#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 11) (3489992#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3508160 : ((encode x).extractLsb' 10 22 == 3508160#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 11) (3508160#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3510208 : ((encode x).extractLsb' 10 22 == 3510208#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 11) (3510208#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_24_8_84 : ((encode x).extractLsb' 24 8 == 84#8) = false := by
    exact rejectMaskedSlice (lo := 24) (hi := 31) (bit := 25) (84#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have bit_11 :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (encode x) 11])) = BitVec.ofBool true := by
    rw [singletonAccess _ _ (by decide), bitOfMask (encode_mask x) (by decide)]
    rfl
  have reject_word_0 : (encode x == 3573563487#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; have hm := encode_mask x; rw [h] at hm; exact absurd hm (by decide)
  rw [ArmFull.Functions.__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [
    ArmFull.Functions.__DecodeA64_BranchExcSys,
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    slice_11_1, slice_11_13, slice_21_2, slice_25_7, slice_26_6, reject_10_22_3489992, reject_10_22_3508160, reject_10_22_3510208, reject_24_8_84, bit_11, field_M, field_Z, field_Rn, field_Rm,
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure, pure_bind,
    EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, reject_word_0, ready]
  all_goals first | rfl | cases decode_bra_aarch64_instrs_branch_unconditional_register x.Rm x.Rn x.M 1#1 0#2 x.Z _ <;> rfl

def valid (x : Fields) : Bool := (x.Z == 1#1) || ((x.Rm.toNat : Int) == 31)

private def execute (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_branch_unconditional_register .BranchType_INDIR x.Rm.toNat x.Rn.toNat true (x.Z == 1#1 && (x.Rm.toNat : Int) == 31) (x.M == 0#1)

def undef : Prog := .raise (fun _ => .Error_Undefined ())

def body (E : Fields → Prog) (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_PAuth && valid x)
    (EodCases.eodW bti (E x)) (EodCases.eodW bti undef)

private theorem decode_eq_of_exec (E : Fields → Prog)
    (hexe : ∀ x (s : State), ReadyBtiStep.ExecutionConfig s.regs → execute x s = (E x).run s) :
    EodCases.DecodeEq form encode (body E) [4008] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t := bumpState 4008 { s with regs := Register.SEE.set 93 s.regs }
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready 93 [4008]
  have hit := EodCases.eod_bind bti (execute x) (E x) t hb cfgT.aarch64 cfgT.aa64el0 (hexe x t cfgT)
  have miss := EodCases.eod_bind bti (sailThrow (.Error_Undefined ()) : SailM Unit) undef t
    hb cfgT.aarch64 cfgT.aa64el0 rfl
  simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs, Prog.run_bump, body,
    Prog.run_test]
  change _ = if featureAt t.regs .FEAT_PAuth && valid x then
    (EodCases.eodW bti (E x)).run t else (EodCases.eodW bti undef).run t
  rw [← hit, ← miss]
  have rmCast : ((x.Rm.toNat : Int) = 31) ↔ x.Rm.toNat = 31 := by omega
  have rmBEq : ((x.Rm.toNat : Int) == 31) = (x.Rm.toNat == 31) := by
    by_cases rm : x.Rm.toNat = 31
    · simp [rm]
    · have hInt : (x.Rm.toNat : Int) ≠ 31 := by omega
      rw [beq_eq_false_iff_ne.mpr hInt, beq_eq_false_iff_ne.mpr rm]
  rcases AddSubImm.bit1_cases x.Z with hz | hz <;>
    by_cases hm : x.Rm.toNat = 31 <;>
  cases hf : featureAt t.regs .FEAT_PAuth
  all_goals
    have hfBefore : featureAt (Register.SEE.set 93 s.regs) .FEAT_PAuth = _ := hf
    simp (config := {decide := true}) only [valid, execute, hz, hm, rmCast, rmBEq, ne_eq, beq_iff_eq, bne_iff_ne, hf, hfBefore, decode_bra_aarch64_instrs_branch_unconditional_register,
      HavePACExt, feature_run, Regime.bump_regs, undefined_BranchType, internal_pick_at,
      PreSail.internal_pick_at, occLabel_run, bind, EStateM.bind, Sail.Int.toNatChecked,
      Int.natCast_nonneg, Int.toNat_natCast, get, getThe, MonadStateOf.get, EStateM.get,
      PreSail.chooseAt, pure, EStateM.pure, BitVec.reduceBEq, Nat.reduceBEq, bne_self_eq_false, Bool.not_eq_true, bne_eq_false_iff_eq,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
      Bool.not_true, Bool.not_false, ↓reduceIte] <;>
      cases heod : __ArmCertEndOfDecode () t <;> simp only [heod] <;> rfl

def executeProg (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64)) (x : Fields) : Prog :=
  PAuth.program op .jump x.Rn x.Rm (x.Z == 1#1 && ((x.Rm.toNat : Int) == 31)) (x.M == 0#1)

theorem body_reads (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64))
    (bti : Bool) (x : Fields) : (body (executeProg op) bti x).Reads PAuth.reads := by
  apply Prog.Reads.test
  · intro s t h
    simp only [featureAt_congr (SimdAccess.agree_features h (by decide))]
  · exact EodCases.eodW_reads PAuth.bti_reads bti
      (PAuth.program_reads op .jump x.Rn x.Rm (x.Z == 1#1 && ((x.Rm.toNat : Int) == 31)) (x.M == 0#1))
  · exact EodCases.eodW_reads PAuth.bti_reads bti (.raise (fun _ _ _ => rfl))

noncomputable def specWithAuth (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64)) : FormSpec form :=
  EodCases.spec (body (executeProg op)) [4008] PAuth.reads (body_reads op) encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

/-- Exact step for a typed call implementing the frozen authentication run equation. -/
theorem stepWithAuth (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64))
    (hop : ∀ key ptr mod s, (op key ptr mod).run s = PAuth.authModel key ptr mod s) :
    StepTheorem (specWithAuth op) :=
  EodCases.spec_step (decode_eq_of_exec (executeProg op) fun x s cfg =>
    PAuth.execute_run op hop .jump x.Rn x.Rm (x.Z == 1#1 && ((x.Rm.toNat : Int) == 31)) (x.M == 0#1) s cfg)


noncomputable def spec : FormSpec form :=
  specWithAuth PAuth.authCall

theorem step : StepTheorem spec :=
  stepWithAuth PAuth.authCall PAuth.authCall_run

#isaw_lint spec
end IsaWitness.Std.Forms.Branch.BRA
