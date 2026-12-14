/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpFmovGenValue

/-!
# `FormsStep` for `FMOV` (general-purpose <-> FP register) (form 130/130, D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpSimdPrecisionValue
open IsaWitness.ModelIface.Decode.FormsStep.FpFmovGenValue
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.ScalarFpFmovGen0

private theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have hlt := b.isLt
  rcases (by omega : b.toNat = 0 ∨ b.toNat = 1) with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

def sites : List Nat := [4232, 4233, 4234]

def valid (bti : Bool) (k : Kind) (o : BitVec 1) (rn rd : BitVec 5) : Prog :=
  EodCases.eodW bti (program k (o == 1#1) rd rn)

def tail (bti : Bool) (sf : BitVec 1) (ftype : BitVec 2) (r o : BitVec 1)
    (rn rd : BitVec 5) : Prog :=
  if r == 0#1 then
    if ftype == 0#2 then (if sf == 0#1 then valid bti .single o rn rd else eodInvalid bti)
    else if ftype == 1#2 then (if sf == 1#1 then valid bti .double o rn rd else eodInvalid bti)
    else if ftype == 2#2 then eodInvalid bti
    else testRegs (fun reg => featureAt reg .FEAT_FP16)
      (valid bti (if sf == 1#1 then .halfX else .halfW) o rn rd) (eodInvalid bti)
  else if ftype == 2#2 && sf == 1#1 then valid bti .top o rn rd else eodInvalid bti

def body (bti : Bool) (sf : BitVec 1) (ftype : BitVec 2) (r o : BitVec 1)
    (rn rd : BitVec 5) : Prog :=
  BtiStep.bumps sites (tail bti sf ftype r o rn rd)

section
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]

section exec
variable {real : Type} [SailReal real] (rd rn : BitVec 5) (mode : FPRounding) (u : Bool)
private theorem exS0 : execute_aarch64_instrs_float_convert_int (real := real)
    rd.toNat 32 32 rn.toNat .FPConvOp_MOV_FtoI 0 mode u = modelF .single rd rn :=
  execute_eq .single false rd rn mode u
private theorem exS1 : execute_aarch64_instrs_float_convert_int (real := real)
    rd.toNat 32 32 rn.toNat .FPConvOp_MOV_ItoF 0 mode u = modelI .single rd rn :=
  execute_eq .single true rd rn mode u
private theorem exD0 : execute_aarch64_instrs_float_convert_int (real := real)
    rd.toNat 64 64 rn.toNat .FPConvOp_MOV_FtoI 0 mode u = modelF .double rd rn :=
  execute_eq .double false rd rn mode u
private theorem exD1 : execute_aarch64_instrs_float_convert_int (real := real)
    rd.toNat 64 64 rn.toNat .FPConvOp_MOV_ItoF 0 mode u = modelI .double rd rn :=
  execute_eq .double true rd rn mode u
private theorem exHW0 : execute_aarch64_instrs_float_convert_int (real := real)
    rd.toNat 16 32 rn.toNat .FPConvOp_MOV_FtoI 0 mode u = modelF .halfW rd rn :=
  execute_eq .halfW false rd rn mode u
private theorem exHW1 : execute_aarch64_instrs_float_convert_int (real := real)
    rd.toNat 16 32 rn.toNat .FPConvOp_MOV_ItoF 0 mode u = modelI .halfW rd rn :=
  execute_eq .halfW true rd rn mode u
private theorem exHX0 : execute_aarch64_instrs_float_convert_int (real := real)
    rd.toNat 16 64 rn.toNat .FPConvOp_MOV_FtoI 0 mode u = modelF .halfX rd rn :=
  execute_eq .halfX false rd rn mode u
private theorem exHX1 : execute_aarch64_instrs_float_convert_int (real := real)
    rd.toNat 16 64 rn.toNat .FPConvOp_MOV_ItoF 0 mode u = modelI .halfX rd rn :=
  execute_eq .halfX true rd rn mode u
private theorem exT0 : execute_aarch64_instrs_float_convert_int (real := real)
    rd.toNat 64 64 rn.toNat .FPConvOp_MOV_FtoI 1 mode u = modelF .top rd rn :=
  execute_eq .top false rd rn mode u
private theorem exT1 : execute_aarch64_instrs_float_convert_int (real := real)
    rd.toNat 64 64 rn.toNat .FPConvOp_MOV_ItoF 1 mode u = modelI .top rd rn :=
  execute_eq .top true rd rn mode u
end exec

private theorem match_err_bind {α β γ : Type} (e : Error exception)
    (x : EStateM.Result (Error exception) State γ)
    (tail : α → State → EStateM.Result (Error exception) State β) :
    (match (match x with
      | .ok _ s' => EStateM.Result.error e s'
      | .error e' s' => EStateM.Result.error e' s') with
     | .ok a s' => tail a s'
     | .error e' s' => EStateM.Result.error e' s') =
    (match x with
     | .ok _ s' => EStateM.Result.error e s'
     | .error e' s' => EStateM.Result.error e' s') := by
  cases x <;> rfl

private theorem bind_occ {α : Type} (id : Nat) (k : ChoiceLabel → SailM α) (s : State) :
    (PreSail.occLabel id >>= k) s = k (nextLabel id s) (bumpState id s) := by
  simp [bind, EStateM.bind, occLabel_run]

private theorem bind_undefOp {α : Type} (l : ChoiceLabel) (k : FPConvOp → SailM α) (s : State) :
    ∃ v, (undefined_FPConvOp l () >>= k) s = k v s := by
  simp only [undefined_FPConvOp, PreSail.internal_pick_at, PreSail.chooseAt, bind, EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  exact ⟨_, rfl⟩

private theorem bind_undefRnd {α : Type} (l : ChoiceLabel) (k : FPRounding → SailM α) (s : State) :
    ∃ v, (undefined_FPRounding l () >>= k) s = k v s := by
  simp only [undefined_FPRounding, PreSail.internal_pick_at, PreSail.chooseAt, bind, EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  exact ⟨_, rfl⟩

private theorem bind_undefBool {α : Type} (l : ChoiceLabel) (k : Bool → SailM α) (s : State) :
    ∃ v, (PreSail.undefined_bool_at l () >>= k) s = k v s := by
  simp only [PreSail.undefined_bool_at, PreSail.chooseAt, bind, EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  exact ⟨_, rfl⟩

private theorem bind_haveFP16 {α : Type} (k : Bool → SailM α) (s : State) :
    (HaveFP16Ext () >>= k) s = k (featureAt s.regs .FEAT_FP16) s := by
  simp [HaveFP16Ext, bind, EStateM.bind, feature_run]

private theorem bind_throw {α β : Type} (e : exception) (k : α → SailM β) (s : State) :
    (ArmFull.sailThrow e >>= k) s = ArmFull.sailThrow e s := by
  simp [ArmFull.sailThrow, PreSail.sailThrow, bind, EStateM.bind, EStateM.throw]

private theorem valid_run (bti : Bool) (k : Kind) (o : BitVec 1) (rn rd : BitVec 5) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (valid bti k o rn rd).run s = EStateM.bind (__ArmCertEndOfDecode ())
      (fun _ => if (o == 1#1) then modelI k rd rn else modelF k rd rn) s :=
  (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 (model_run k _ rd rn s cfg)).symm

theorem decode_0_0 (real : Type) [SailReal real] (bti : Bool) (r o : BitVec 1)
    (rn rd : BitVec 5) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real)
      rd rn (3#2 +++ o) (0#1 +++ r) 0#2 0#1 s =
      (body bti 0#1 0#2 r o rn rd).run s := by
  have nat (x : BitVec 5) : Sail.Int.toNatChecked (x.toNat : Int) = x.toNat := by simp
  have z0 : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
  have z16 : Sail.Int.toNatChecked (16 : Int) = 16 := rfl
  have z32 : Sail.Int.toNatChecked (32 : Int) = 32 := rfl
  have z64 : Sail.Int.toNatChecked (64 : Int) = 64 := rfl
  have sel00 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++
      (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel10 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++
      (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel01 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++
      (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have sel11 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++
      (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have bit0 : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (3#2 +++ 0#1 : BitVec 3) 0]) == 1#1) = false := by decide
  have bit1 : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (3#2 +++ 1#1 : BitVec 3) 0]) == 1#1) = true := by decide
  rw [body, bumps_run]
  let t := BtiStep.bumpsState sites s
  have ht_exp : bumpState 4234 (bumpState 4233 (bumpState 4232 s)) = t := rfl
  have ht : t.regs = s.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (tail bti 0#1 0#2 r o rn rd).run t
  rcases bit1_cases r with rfl | rfl <;>
  rcases bit1_cases o with rfl | rfl
  all_goals
  simp (config := { decide := true }) only [tail, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run _ _ _ _ _ _ hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
  all_goals
    unfold decode_fmov_float_gen_aarch64_instrs_float_convert_int
    simp (config := { decide := true }) only [sel00, sel01, sel10, sel11, bit0, bit1,
      Sail.BitVec.castWidth_eq, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [bind, EStateM.bind, occLabel_run, ht_exp, undefined_FPConvOp,
      undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    simp (config := { decide := true }) only [nat, z0, z16, z32, z64,
      Bool.false_eq_true, ↓reduceIte,
      exS0, exS1, exD0, exD1, exHW0, exHW1, exHX0, exHX1, exT0, exT1]
  all_goals
    simp only [ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw, match_err_bind]

theorem decode_0_1 (real : Type) [SailReal real] (bti : Bool) (r o : BitVec 1)
    (rn rd : BitVec 5) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real)
      rd rn (3#2 +++ o) (0#1 +++ r) 1#2 0#1 s =
      (body bti 0#1 1#2 r o rn rd).run s := by
  have nat (x : BitVec 5) : Sail.Int.toNatChecked (x.toNat : Int) = x.toNat := by simp
  have z0 : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
  have z16 : Sail.Int.toNatChecked (16 : Int) = 16 := rfl
  have z32 : Sail.Int.toNatChecked (32 : Int) = 32 := rfl
  have z64 : Sail.Int.toNatChecked (64 : Int) = 64 := rfl
  have sel00 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++
      (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel10 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++
      (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel01 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++
      (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have sel11 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++
      (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have bit0 : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (3#2 +++ 0#1 : BitVec 3) 0]) == 1#1) = false := by decide
  have bit1 : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (3#2 +++ 1#1 : BitVec 3) 0]) == 1#1) = true := by decide
  rw [body, bumps_run]
  let t := BtiStep.bumpsState sites s
  have ht_exp : bumpState 4234 (bumpState 4233 (bumpState 4232 s)) = t := rfl
  have ht : t.regs = s.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (tail bti 0#1 1#2 r o rn rd).run t
  rcases bit1_cases r with rfl | rfl <;>
  rcases bit1_cases o with rfl | rfl
  all_goals
  simp (config := { decide := true }) only [tail, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run _ _ _ _ _ _ hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
  all_goals
    unfold decode_fmov_float_gen_aarch64_instrs_float_convert_int
    simp (config := { decide := true }) only [sel00, sel01, sel10, sel11, bit0, bit1,
      Sail.BitVec.castWidth_eq, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [bind, EStateM.bind, occLabel_run, ht_exp, undefined_FPConvOp,
      undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    simp (config := { decide := true }) only [nat, z0, z16, z32, z64,
      Bool.false_eq_true, ↓reduceIte,
      exS0, exS1, exD0, exD1, exHW0, exHW1, exHX0, exHX1, exT0, exT1]
  all_goals
    simp only [ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw, match_err_bind]

theorem decode_0_2 (real : Type) [SailReal real] (bti : Bool) (r o : BitVec 1)
    (rn rd : BitVec 5) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real)
      rd rn (3#2 +++ o) (0#1 +++ r) 2#2 0#1 s =
      (body bti 0#1 2#2 r o rn rd).run s := by
  have nat (x : BitVec 5) : Sail.Int.toNatChecked (x.toNat : Int) = x.toNat := by simp
  have z0 : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
  have z16 : Sail.Int.toNatChecked (16 : Int) = 16 := rfl
  have z32 : Sail.Int.toNatChecked (32 : Int) = 32 := rfl
  have z64 : Sail.Int.toNatChecked (64 : Int) = 64 := rfl
  have sel00 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++
      (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel10 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++
      (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel01 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++
      (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have sel11 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++
      (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have bit0 : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (3#2 +++ 0#1 : BitVec 3) 0]) == 1#1) = false := by decide
  have bit1 : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (3#2 +++ 1#1 : BitVec 3) 0]) == 1#1) = true := by decide
  rw [body, bumps_run]
  let t := BtiStep.bumpsState sites s
  have ht_exp : bumpState 4234 (bumpState 4233 (bumpState 4232 s)) = t := rfl
  have ht : t.regs = s.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (tail bti 0#1 2#2 r o rn rd).run t
  rcases bit1_cases r with rfl | rfl <;>
  rcases bit1_cases o with rfl | rfl
  all_goals
  simp (config := { decide := true }) only [tail, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run _ _ _ _ _ _ hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
  all_goals
    unfold decode_fmov_float_gen_aarch64_instrs_float_convert_int
    simp (config := { decide := true }) only [sel00, sel01, sel10, sel11, bit0, bit1,
      Sail.BitVec.castWidth_eq, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    simp only [bind, EStateM.bind, occLabel_run, ht_exp, undefined_FPConvOp,
      undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    simp (config := { decide := true }) only [nat, z0, z16, z32, z64,
      Bool.false_eq_true, ↓reduceIte,
      exS0, exS1, exD0, exD1, exHW0, exHW1, exHX0, exHX1, exT0, exT1]
  all_goals
    simp only [ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw, match_err_bind]

theorem decode_0_3 (real : Type) [SailReal real] (bti : Bool) (r o : BitVec 1)
    (rn rd : BitVec 5) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_fmov_float_gen_aarch64_instrs_float_convert_int (real := real)
      rd rn (3#2 +++ o) (0#1 +++ r) 3#2 0#1 s =
      (body bti 0#1 3#2 r o rn rd).run s := by
  have nat (x : BitVec 5) : Sail.Int.toNatChecked (x.toNat : Int) = x.toNat := by simp
  have z0 : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
  have z16 : Sail.Int.toNatChecked (16 : Int) = 16 := rfl
  have z32 : Sail.Int.toNatChecked (32 : Int) = 32 := rfl
  have z64 : Sail.Int.toNatChecked (64 : Int) = 64 := rfl
  have sel00 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++
      (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel10 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++
      (0#1 +++ 0#1 : BitVec 2) = 12#4 := by decide
  have sel01 : Sail.BitVec.extractLsb (3#2 +++ 0#1 : BitVec 3) 2 1 +++
      (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have sel11 : Sail.BitVec.extractLsb (3#2 +++ 1#1 : BitVec 3) 2 1 +++
      (0#1 +++ 1#1 : BitVec 2) = 13#4 := by decide
  have bit0 : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (3#2 +++ 0#1 : BitVec 3) 0]) == 1#1) = false := by decide
  have bit1 : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (3#2 +++ 1#1 : BitVec 3) 0]) == 1#1) = true := by decide
  rw [body, bumps_run]
  let t := BtiStep.bumpsState sites s
  have ht_exp : bumpState 4234 (bumpState 4233 (bumpState 4232 s)) = t := rfl
  have ht : t.regs = s.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (tail bti 0#1 3#2 r o rn rd).run t
  rcases bit1_cases r with rfl | rfl <;>
  rcases bit1_cases o with rfl | rfl <;>
  cases hp : featureAt t.regs .FEAT_FP16 <;>
    simp (config := { decide := true }) only [tail, testRegs_run, hp, Bool.false_eq_true,
      ↓reduceIte]
  all_goals
    first | rw [valid_run _ _ _ _ _ _ hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
  all_goals
    unfold decode_fmov_float_gen_aarch64_instrs_float_convert_int
    simp (config := { decide := true }) only [sel00, sel01, sel10, sel11, bit0, bit1,
      Sail.BitVec.castWidth_eq, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    rw [bind_occ]
    obtain ⟨_, h1⟩ := bind_undefOp (nextLabel 4232 s) _ (bumpState 4232 s); rw [h1]
    rw [bind_occ]
    obtain ⟨_, h2⟩ := bind_undefRnd (nextLabel 4233 _) _ _; rw [h2]
    rw [bind_occ]
    obtain ⟨_, h3⟩ := bind_undefBool (nextLabel 4234 _) _ _; rw [h3]
    rw [ht_exp, bind_haveFP16, hp]
    simp (config := { decide := true }) only [Bool.false_eq_true, ↓reduceIte, bind_assoc,
      pure_bind, nat, z0, z16, z32, z64, exHW0, exHW1, exHX0, exHX1]
  all_goals
    first
    | rfl
    | simp only [bind, EStateM.bind, ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw,
        match_err_bind]

end
end IsaWitness.ModelIface.Decode.FormsStep.ScalarFpFmovGen0
