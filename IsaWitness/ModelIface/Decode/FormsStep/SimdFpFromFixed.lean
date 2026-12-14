/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpSimdFromFixedValue

/-!
# `FormsStep` for SIMD Int/Fixed-to-FP forms: `SCVTF`, `UCVTF` (12 forms, D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpack
open IsaWitness.ModelIface.Decode.FormsStep.FpSimdToFixedValue (Geometry)
open IsaWitness.ModelIface.Decode.FormsStep.FpSimdFromFixedValue
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdFpFromFixed

variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]

private theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have hlt := b.isLt
  rcases (by omega : b.toNat = 0 ∨ b.toNat = 1) with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

private theorem highCases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  have bound := x.isLt
  have values :
      x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨
      x.toNat = 4 ∨ x.toNat = 5 ∨ x.toNat = 6 ∨ x.toNat = 7 ∨
      x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 11 ∨
      x.toNat = 12 ∨ x.toNat = 13 ∨ x.toNat = 14 ∨ x.toNat = 15 := by omega
  simpa only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow] using values

theorem immediate (hi : BitVec 4) (lo : BitVec 3) :
    (hi +++ lo).toNat = 8 * hi.toNat + lo.toNat := by
  have low := lo.isLt
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq]
  omega

def fraction (fmt : Format) (hi : BitVec 4) (lo : BitVec 3)
    (lower : fmt.bits ≤ 8 * hi.toNat) (upper : 8 * hi.toNat + 7 < 2 * fmt.bits) :
    Fraction fmt :=
  ⟨2 * fmt.bits - (hi +++ lo).toNat, by
    have low : lo.toNat < 8 := lo.isLt
    rw [immediate]
    omega⟩

private theorem decodedFraction (fmt : Format) (hi : BitVec 4) (lo : BitVec 3)
    (lower : fmt.bits ≤ 8 * hi.toNat) (upper : 8 * hi.toNat + 7 < 2 * fmt.bits) :
    ((fraction fmt hi lo lower upper).val : Int) =
      ((fmt.bits : Int) * 2) - ((hi +++ lo).toNat : Int) := by
  have low : lo.toNat < 8 := lo.isLt
  simp only [fraction, immediate]
  omega

def selection (hi : BitVec 4) (lo : BitVec 3) : Option (Σ f : Format, Fraction f) :=
  have bound : hi.toNat < 16 := hi.isLt
  if small : hi.toNat < 2 then none
  else if half : hi.toNat < 4 then
    some ⟨.half, fraction .half hi lo (by simp only [Format.bits]; omega)
      (by simp only [Format.bits]; omega)⟩
  else if single : hi.toNat < 8 then
    some ⟨.single, fraction .single hi lo (by simp only [Format.bits]; omega)
      (by simp only [Format.bits]; omega)⟩
  else
    some ⟨.double, fraction .double hi lo (by simp only [Format.bits]; omega)
      (by simp only [Format.bits]; omega)⟩

def unscaledAccept (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    {fmt : Format} {w : Nat} (g : Geometry fmt w) (unsigned : Bool) (d n : Fin 32) : Prog :=
  EodCases.eodW bti (unscaledProgram (real := real) fmt g unsigned d n)

private theorem unscaledAccept_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    {fmt : Format} {w : Nat} (g : Geometry fmt w) (unsigned : Bool) (d n : Fin 32)
    (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (unscaledAccept real bti g unsigned d n).run s = EStateM.bind (__ArmCertEndOfDecode ())
      (fun _ => unscaledModel (real := real) fmt g unsigned d n) s :=
  (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (unscaledModel_run fmt g unsigned d n s cfg)).symm

def unscaledByFormat (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (fmt : Format) : Prog :=
  if vector then
    match fmt with
    | .half => unscaledAccept real bti (.vectorHalf wide) unsigned d n
    | .single => unscaledAccept real bti (.vectorSingle wide) unsigned d n
    | .double => if wide then unscaledAccept real bti .vectorDouble unsigned d n else eodInvalid bti
  else unscaledAccept real bti (.scalar fmt) unsigned d n

def unscaledBody (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (fmt : Format) : Prog :=
  match fmt with
  | .half => testRegs (fun r => featureAt r .FEAT_FP16)
      (unscaledByFormat real bti vector wide unsigned d n .half) (eodInvalid bti)
  | .single => unscaledByFormat real bti vector wide unsigned d n .single
  | .double => unscaledByFormat real bti vector wide unsigned d n .double

def scaledAccept (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    {fmt : Format} {w : Nat} (g : Geometry fmt w) (frac : Fraction fmt)
    (unsigned : Bool) (d n : Fin 32) : Prog :=
  EodCases.eodW bti (program (real := real) fmt g frac unsigned d n)

private theorem scaledAccept_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    {fmt : Format} {w : Nat} (g : Geometry fmt w) (frac : Fraction fmt)
    (unsigned : Bool) (d n : Fin 32) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (scaledAccept real bti g frac unsigned d n).run s = EStateM.bind (__ArmCertEndOfDecode ())
      (fun _ => model (real := real) fmt g frac unsigned d n (rounding (fpcrAt s.regs))) s :=
  (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (model_run fmt g frac unsigned d n s cfg)).symm

def scaledByFormat (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (fmt : Format) (frac : Fraction fmt) : Prog :=
  if vector then
    match fmt with
    | .half => scaledAccept real bti (.vectorHalf wide) frac unsigned d n
    | .single => scaledAccept real bti (.vectorSingle wide) frac unsigned d n
    | .double =>
      if wide then scaledAccept real bti .vectorDouble frac unsigned d n else eodInvalid bti
  else scaledAccept real bti (.scalar fmt) frac unsigned d n

def scaledBody (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (hi : BitVec 4) (lo : BitVec 3) : Prog :=
  if vector && hi == 0#4 then .raise (fun _ => .Error_See "asimdimm")
  else
    match selection hi lo with
    | none => eodInvalid bti
    | some ⟨.half, f⟩ => testRegs (fun r => featureAt r .FEAT_FP16)
        (scaledByFormat real bti vector wide unsigned d n .half f) (eodInvalid bti)
    | some ⟨.single, f⟩ => scaledByFormat real bti vector wide unsigned d n .single f
    | some ⟨.double, f⟩ => scaledByFormat real bti vector wide unsigned d n .double f

theorem step_scvtf_sisd_half
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd.mask =
      Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd.value)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd.seeIndex
    r) [.bInt .SEE]
        (unscaledBody real bti false false false
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ .half)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨27, by change 27 < 36; decide⟩
  have hp : word &&& 0xfffffc00#32 = 0x5e79d800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 773 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedU : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 29 1) _ = _
  rw [hrd, hrn, fixedU]
  let t : State := { s with regs := Register.SEE.set 773 s.regs }
  change decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd
    (real := real) rd rn 0#1 t =
    (unscaledBody real bti false false false
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ .half).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 773 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  all_goals
    simp (config := { decide := true }) only [unscaledBody, unscaledByFormat,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [unscaledAccept_run real _ _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg] | skip
  all_goals
    unfold decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd
    simp (config := { decide := true }) only [unscaledModel, Geometry.lanes, Format.bits,
      nat, HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq, Bool.not_false,
      Bool.not_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run]
  all_goals
    try simp only [hp16, Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true,
      ↓reduceIte]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_scvtf_sisd_float
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (rn rd : BitVec 5) (sz : BitVec 1) (s : State)
    (ready : UserReady
      Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd.mask =
      Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd.value)
    (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd.seeIndex
    r) [.bInt .SEE]
        (unscaledBody real bti false false false
  ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ (if sz == 0#1 then .single else .double))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨28, by change 28 < 36; decide⟩
  have hp : word &&& 0xffbffc00#32 = 0x5e21d800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 774 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedU : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 22 1) (fld word 29 1) _ = _
  rw [hrd, hrn, hsz, fixedU]
  let t : State := { s with regs := Register.SEE.set 774 s.regs }
  change decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd
    (real := real) rd rn sz 0#1 t =
    (unscaledBody real bti false false false
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ (if sz == 0#1 then .single else .double)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 774 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  all_goals rcases bit1_cases sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [unscaledBody, unscaledByFormat,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [unscaledAccept_run real _ _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg] | skip
  all_goals
    unfold decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd
    simp (config := { decide := true }) only [unscaledModel, Geometry.lanes, Format.bits,
      nat, HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq, Bool.not_false,
      Bool.not_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run]
  all_goals
    try simp only [hp16, Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true,
      ↓reduceIte]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_scvtf_simd_half
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (rn rd : BitVec 5) (q : BitVec 1) (s : State)
    (ready : UserReady
      Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd.mask =
      Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd.value)
    (hq : fld word 30 1 = q)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd.seeIndex
    r) [.bInt .SEE]
        (unscaledBody real bti true (q == 1#1) false
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ .half)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨29, by change 29 < 36; decide⟩
  have hp : word &&& 0xbffffc00#32 = 0x0e79d800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 775 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedU : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, fixedU, hq]
  let t : State := { s with regs := Register.SEE.set 775 s.regs }
  change decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd
    (real := real) rd rn 0#1 q t =
    (unscaledBody real bti true (q == 1#1) false
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ .half).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 775 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [unscaledBody, unscaledByFormat,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [unscaledAccept_run real _ _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg] | skip
  all_goals
    unfold decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd
    simp (config := { decide := true }) only [unscaledModel, Geometry.lanes, Format.bits,
      nat, HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq, Bool.not_false,
      Bool.not_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run]
  all_goals
    try simp only [hp16, Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true,
      ↓reduceIte]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_scvtf_simd_float
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (rn rd : BitVec 5) (sz : BitVec 1) (q : BitVec 1) (s : State)
    (ready : UserReady
      Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd.mask =
      Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd.value)
    (hsz : fld word 22 1 = sz) (hq : fld word 30 1 = q)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd.seeIndex
    r) [.bInt .SEE]
        (unscaledBody real bti true (q == 1#1) false
  ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ (if sz == 0#1 then .single else .double))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨30, by change 30 < 36; decide⟩
  have hp : word &&& 0xbfbffc00#32 = 0x0e21d800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 776 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedU : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd
    (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 22 1) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, fixedU, hq]
  let t : State := { s with regs := Register.SEE.set 776 s.regs }
  change decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd
    (real := real) rd rn sz 0#1 q t =
    (unscaledBody real bti true (q == 1#1) false
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ (if sz == 0#1 then .single else .double)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 776 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  all_goals rcases bit1_cases sz with rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [unscaledBody, unscaledByFormat,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [unscaledAccept_run real _ _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg] | skip
  all_goals
    unfold decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd
    simp (config := { decide := true }) only [unscaledModel, Geometry.lanes, Format.bits,
      nat, HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq, Bool.not_false,
      Bool.not_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run]
  all_goals
    try simp only [hp16, Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true,
      ↓reduceIte]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_ucvtf_sisd_half
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd.mask =
      Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd.value)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd.seeIndex
    r) [.bInt .SEE]
        (unscaledBody real bti false false true
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ .half)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨31, by change 31 < 36; decide⟩
  have hp : word &&& 0xfffffc00#32 = 0x7e79d800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 777 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedU : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 29 1) _ = _
  rw [hrd, hrn, fixedU]
  let t : State := { s with regs := Register.SEE.set 777 s.regs }
  change decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd
    (real := real) rd rn 1#1 t =
    (unscaledBody real bti false false true
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ .half).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 777 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  all_goals
    simp (config := { decide := true }) only [unscaledBody, unscaledByFormat,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [unscaledAccept_run real _ _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg] | skip
  all_goals
    unfold decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd
    simp (config := { decide := true }) only [unscaledModel, Geometry.lanes, Format.bits,
      nat, HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq, Bool.not_false,
      Bool.not_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run]
  all_goals
    try simp only [hp16, Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true,
      ↓reduceIte]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_ucvtf_sisd_float
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (rn rd : BitVec 5) (sz : BitVec 1) (s : State)
    (ready : UserReady
      Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd.mask =
      Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd.value)
    (hsz : fld word 22 1 = sz)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd.seeIndex
    r) [.bInt .SEE]
        (unscaledBody real bti false false true
  ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ (if sz == 0#1 then .single else .double))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨32, by change 32 < 36; decide⟩
  have hp : word &&& 0xffbffc00#32 = 0x7e21d800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 778 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedU : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 22 1) (fld word 29 1) _ = _
  rw [hrd, hrn, hsz, fixedU]
  let t : State := { s with regs := Register.SEE.set 778 s.regs }
  change decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd
    (real := real) rd rn sz 1#1 t =
    (unscaledBody real bti false false true
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ (if sz == 0#1 then .single else .double)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 778 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  all_goals rcases bit1_cases sz with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [unscaledBody, unscaledByFormat,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [unscaledAccept_run real _ _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg] | skip
  all_goals
    unfold decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd
    simp (config := { decide := true }) only [unscaledModel, Geometry.lanes, Format.bits,
      nat, HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq, Bool.not_false,
      Bool.not_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run]
  all_goals
    try simp only [hp16, Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true,
      ↓reduceIte]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_ucvtf_simd_half
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (rn rd : BitVec 5) (q : BitVec 1) (s : State)
    (ready : UserReady
      Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd.mask =
      Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd.value)
    (hq : fld word 30 1 = q)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd.seeIndex
    r) [.bInt .SEE]
        (unscaledBody real bti true (q == 1#1) true
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ .half)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨33, by change 33 < 36; decide⟩
  have hp : word &&& 0xbffffc00#32 = 0x2e79d800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 779 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedU : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, fixedU, hq]
  let t : State := { s with regs := Register.SEE.set 779 s.regs }
  change decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd
    (real := real) rd rn 1#1 q t =
    (unscaledBody real bti true (q == 1#1) true
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ .half).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 779 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [unscaledBody, unscaledByFormat,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [unscaledAccept_run real _ _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg] | skip
  all_goals
    unfold decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd
    simp (config := { decide := true }) only [unscaledModel, Geometry.lanes, Format.bits,
      nat, HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq, Bool.not_false,
      Bool.not_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run]
  all_goals
    try simp only [hp16, Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true,
      ↓reduceIte]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_ucvtf_simd_float
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (rn rd : BitVec 5) (sz : BitVec 1) (q : BitVec 1) (s : State)
    (ready : UserReady
      Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd.mask =
      Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd.value)
    (hsz : fld word 22 1 = sz) (hq : fld word 30 1 = q)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
  Form.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd.seeIndex
    r) [.bInt .SEE]
        (unscaledBody real bti true (q == 1#1) true
  ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ (if sz == 0#1 then .single else .double))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨34, by change 34 < 36; decide⟩
  have hp : word &&& 0xbfbffc00#32 = 0x2e21d800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 780 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedU : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd
    (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 22 1) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, fixedU, hq]
  let t : State := { s with regs := Register.SEE.set 780 s.regs }
  change decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd
    (real := real) rd rn sz 1#1 q t =
    (unscaledBody real bti true (q == 1#1) true
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ (if sz == 0#1 then .single else .double)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 780 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  all_goals rcases bit1_cases sz with rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [unscaledBody, unscaledByFormat,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [unscaledAccept_run real _ _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg] | skip
  all_goals
    unfold decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd
    simp (config := { decide := true }) only [unscaledModel, Geometry.lanes, Format.bits,
      nat, HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq, Bool.not_false,
      Bool.not_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run]
  all_goals
    try simp only [hp16, Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true,
      ↓reduceIte]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

private def earlierMovi : Guard :=
  .both (.slice 31 1 0#1) (.both (.slice 19 10 480#10) (.slice 10 2 1#2))

private def earlierMvni : Guard :=
  .both (.slice 31 1 0#1) (.both (.slice 19 11 1504#11) (.slice 10 2 1#2))

private theorem rejectMovi {word : BitVec 32} (h : fld word 19 4 ≠ 0#4) :
    earlierMovi.test word = false := by
  apply Bool.eq_false_iff.mpr
  intro m
  simp only [earlierMovi, Guard.test, Bool.and_eq_true, beq_iff_eq] at m
  apply h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have f := congrArg (fun w => w.getLsbD i) m.2.1
  simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb'] at f ⊢
  iterate 4 (rcases i with _ | i; · simpa using f)
  omega

private theorem rejectMvni {word : BitVec 32} (h : fld word 19 4 ≠ 0#4) :
    earlierMvni.test word = false := by
  apply Bool.eq_false_iff.mpr
  intro m
  simp only [earlierMvni, Guard.test, Bool.and_eq_true, beq_iff_eq] at m
  apply h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have f := congrArg (fun w => w.getLsbD i) m.2.1
  simp only [fld, BitVec.slice, BitVec.getLsbD_extractLsb'] at f ⊢
  iterate 4 (rcases i with _ | i; · simpa using f)
  omega

theorem step_scvtf_fix_sisd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd.mask =
      Form.scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd.value)
    (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd.seeIndex r) [.bInt .SEE]
        (scaledBody real bti false false false
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh immb)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨23, by change 23 < 36; decide⟩
  have hp : word &&& 0xff80fc00#32 = 0x5f00e400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 769 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedU : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd
    (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) (fld word 29 1) _ = _
  rw [hrd, hrn, himmb, himmh, fixedU]
  let t : State := { s with regs := Register.SEE.set 769 s.regs }
  change decode_scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd
    (real := real) rd rn immb immh 0#1 t =
    (scaledBody real bti false false false
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh immb).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 769 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases highCases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := { decide := true }) only [scaledBody, selection, scaledByFormat,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [scaledAccept_run real _ _ _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg] | skip
  all_goals
    unfold decode_scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd
    simp (config := { decide := true }) only [model, decodedFraction, Geometry.lanes,
      SimdFpRoundIntN.dataSize, fpcr_read_run, rounding_run, Format.bits, nat,
      HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true,
      ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run]
  all_goals
    try simp (config := { decide := true }) only [hp16, fpcr_read_run, rounding_run,
      SimdFpRoundIntN.dataSize, Bind.bind, EStateM.bind, pure, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true, ↓reduceIte]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_scvtf_fix_simd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5) (q : BitVec 1) (s : State)
    (ready : UserReady
      Form.scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd.mask =
      Form.scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd.value)
    (himmh : fld word 19 4 = immh) (himmh_ne : immh ≠ 0#4)
    (himmb : fld word 16 3 = immb) (hq : fld word 30 1 = q)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd.seeIndex r) [.bInt .SEE]
        (scaledBody real bti true (q == 1#1) false
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh immb)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨24, by change 24 < 36; decide⟩
  have hp : word &&& 0xbf80fc00#32 = 0x0f00e400#32 := pinned
  have hrej : Rejects word [earlierMovi] := by
    intro g hg
    rcases List.mem_singleton.mp hg with rfl
    exact rejectMovi (himmh ▸ himmh_ne)
  have hroute := decodeCertifiedWith (real := real) pc s 9 hseg none 770 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    [earlierMovi] hrej (by decide +kernel) rfl
  have fixedU : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd
    (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4)
    (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, himmb, himmh, fixedU, hq]
  let t : State := { s with regs := Register.SEE.set 770 s.regs }
  change decode_scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd
    (real := real) rd rn immb immh 0#1 q t =
    (scaledBody real bti true (q == 1#1) false
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh immb).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 770 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases highCases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [scaledBody, selection, scaledByFormat,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [scaledAccept_run real _ _ _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg] | skip
  all_goals
    unfold decode_scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd
    simp (config := { decide := true }) only [model, decodedFraction, Geometry.lanes,
      SimdFpRoundIntN.dataSize, fpcr_read_run, rounding_run, Format.bits, nat,
      HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true,
      ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run]
  all_goals
    try simp (config := { decide := true }) only [hp16, fpcr_read_run, rounding_run,
      SimdFpRoundIntN.dataSize, Bind.bind, EStateM.bind, pure, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true, ↓reduceIte]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_ucvtf_fix_sisd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd.mask =
      Form.ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd.value)
    (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd.seeIndex r) [.bInt .SEE]
        (scaledBody real bti false false true
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh immb)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨25, by change 25 < 36; decide⟩
  have hp : word &&& 0xff80fc00#32 = 0x7f00e400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 771 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedU : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd
    (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) (fld word 29 1) _ = _
  rw [hrd, hrn, himmb, himmh, fixedU]
  let t : State := { s with regs := Register.SEE.set 771 s.regs }
  change decode_ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd
    (real := real) rd rn immb immh 1#1 t =
    (scaledBody real bti false false true
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh immb).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 771 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases highCases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := { decide := true }) only [scaledBody, selection, scaledByFormat,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [scaledAccept_run real _ _ _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg] | skip
  all_goals
    unfold decode_ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd
    simp (config := { decide := true }) only [model, decodedFraction, Geometry.lanes,
      SimdFpRoundIntN.dataSize, fpcr_read_run, rounding_run, Format.bits, nat,
      HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true,
      ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run]
  all_goals
    try simp (config := { decide := true }) only [hp16, fpcr_read_run, rounding_run,
      SimdFpRoundIntN.dataSize, Bind.bind, EStateM.bind, pure, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true, ↓reduceIte]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_ucvtf_fix_simd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5) (q : BitVec 1) (s : State)
    (ready : UserReady
      Form.ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd.mask =
      Form.ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd.value)
    (himmh : fld word 19 4 = immh) (himmh_ne : immh ≠ 0#4)
    (himmb : fld word 16 3 = immb) (hq : fld word 30 1 = q)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd.seeIndex r) [.bInt .SEE]
        (scaledBody real bti true (q == 1#1) true
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh immb)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨26, by change 26 < 36; decide⟩
  have hp : word &&& 0xbf80fc00#32 = 0x2f00e400#32 := pinned
  have hrej : Rejects word [earlierMovi, earlierMvni] := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact rejectMovi (himmh ▸ himmh_ne)
    · rcases List.mem_singleton.mp hg with rfl
      exact rejectMvni (himmh ▸ himmh_ne)
  have hroute := decodeCertifiedWith (real := real) pc s 9 hseg none 772 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    [earlierMovi, earlierMvni] hrej (by decide +kernel) rfl
  have fixedU : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd
    (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4)
    (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, himmb, himmh, fixedU, hq]
  let t : State := { s with regs := Register.SEE.set 772 s.regs }
  change decode_ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd
    (real := real) rd rn immb immh 1#1 q t =
    (scaledBody real bti true (q == 1#1) true
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh immb).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 772 []
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases highCases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [scaledBody, selection, scaledByFormat,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [scaledAccept_run real _ _ _ _ _ _ t hb cfg] | rw [eodInvalid_run _ _ hb cfg] | skip
  all_goals
    unfold decode_ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd
    simp (config := { decide := true }) only [model, decodedFraction, Geometry.lanes,
      SimdFpRoundIntN.dataSize, fpcr_read_run, rounding_run, Format.bits, nat,
      HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true,
      ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run]
  all_goals
    try simp (config := { decide := true }) only [hp16, fpcr_read_run, rounding_run,
      SimdFpRoundIntN.dataSize, Bind.bind, EStateM.bind, pure, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true, ↓reduceIte]
  all_goals first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.SimdFpFromFixed
