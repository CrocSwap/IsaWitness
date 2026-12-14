/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpSimdToFixedValue

/-!
# `FormsStep` for SIMD scaled FP-to-fixed: `FCVTZS`/`FCVTZU` (fix, SISD/SIMD, 4 forms, D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpException
open IsaWitness.ModelIface.Decode.FormsStep.FpEffects
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpack
open IsaWitness.ModelIface.Decode.FormsStep.FpSpecial
open IsaWitness.ModelIface.Decode.FormsStep.FpRealLaws
open IsaWitness.ModelIface.Decode.FormsStep.FpBounds
open IsaWitness.ModelIface.Decode.FormsStep.FpRound
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpackBounds
open IsaWitness.ModelIface.Decode.FormsStep.FpRoundIntegralValue
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntN
open IsaWitness.ModelIface.Decode.FormsStep.FpFixedPointValue
open IsaWitness.ModelIface.Decode.FormsStep.FpSimdToFixedValue
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdFpScaledToFixed
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]

private theorem highCases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  have bound := x.isLt
  have values : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨ x.toNat = 4 ∨
    x.toNat = 5 ∨ x.toNat = 6 ∨ x.toNat = 7 ∨ x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨
    x.toNat = 11 ∨ x.toNat = 12 ∨ x.toNat = 13 ∨ x.toNat = 14 ∨ x.toNat = 15 := by omega
  simpa only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow] using values

theorem immediate (hi : BitVec 4) (lo : BitVec 3) :
    (hi +++ lo).toNat = 8 * hi.toNat + lo.toNat := by
  have low := lo.isLt
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq]
  omega

def fraction (fmt : Format) (hi : BitVec 4) (lo : BitVec 3)
    (lower : fmt.bits ≤ 8 * hi.toNat) (upper : 8 * hi.toNat + 7 < 2 * fmt.bits) :
    Fraction fmt :=
  ⟨2 * fmt.bits - (hi +++ lo).toNat - 1, by
    have low : lo.toNat < 8 := lo.isLt
    rw [immediate]; omega⟩

private theorem decodedFraction (fmt : Format) (hi : BitVec 4) (lo : BitVec 3)
    (lower : fmt.bits ≤ 8 * hi.toNat) (upper : 8 * hi.toNat + 7 < 2 * fmt.bits) :
    (fracBits (fraction fmt hi lo lower upper) : Int) =
      ((fmt.bits : Int) * 2) - ((hi +++ lo).toNat : Int) := by
  have low : lo.toNat < 8 := lo.isLt
  simp only [fracBits, fraction, immediate]; omega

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

def accepted (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    {fmt : Format} {w : Nat} (g : Geometry fmt w) (frac : Fraction fmt)
    (unsigned : Bool) (d n : Fin 32) : Prog :=
  EodCases.eodW bti (scaledProgram (real := real) fmt g frac unsigned d n)

private theorem accept_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    {fmt : Format} {w : Nat} (g : Geometry fmt w) (frac : Fraction fmt)
    (unsigned : Bool) (d n : Fin 32) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (accepted real bti g frac unsigned d n).run s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => scaledModel (real := real) fmt g frac unsigned d n) s :=
  (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (scaledModel_run fmt g frac unsigned d n s cfg)).symm

def byFormat (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (fmt : Format) (frac : Fraction fmt) : Prog :=
  if vector then
    match fmt with
    | .half => accepted real bti (.vectorHalf wide) frac unsigned d n
    | .single => accepted real bti (.vectorSingle wide) frac unsigned d n
    | .double => if wide then accepted real bti .vectorDouble frac unsigned d n else eodInvalid bti
  else accepted real bti (.scalar fmt) frac unsigned d n

def converted (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (hi : BitVec 4) (lo : BitVec 3) : Prog :=
  if vector && hi == 0#4 then .raise (fun _ => .Error_See "asimdimm")
  else
    match selection hi lo with
    | none => eodInvalid bti
    | some ⟨.half, f⟩ => testRegs (fun r => featureAt r .FEAT_FP16)
        (byFormat real bti vector wide unsigned d n .half f) (eodInvalid bti)
    | some ⟨.single, f⟩ => byFormat real bti vector wide unsigned d n .single f
    | some ⟨.double, f⟩ => byFormat real bti vector wide unsigned d n .double f

theorem step_fcvtzs_fix_sisd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd.mask =
      Form.fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd.value)
    (hhi : fld word 19 4 = immh) (hlo : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd.seeIndex
        r) [.bInt .SEE]
        (converted real bti false false false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh
          immb)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 5 < segs.length := by change 5 < 16; decide
  let arm := segs[5].get ⟨0, by change 0 < 37; decide⟩
  have hp : word &&& 0xFF80FC00#32 = 0x5F00FC00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 5 hseg none 338 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed29 : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) (fld word 29 1) _
      = _
  rw [hrd, hrn, hlo, hhi, fixed29]
  let t : State := { s with regs := Register.SEE.set 338 s.regs }
  change decode_fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd
    (real := real) rd rn immb immh 0#1 t =
    (converted real bti false false false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh immb).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 338 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases highCases immh with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := { decide := true }) only [converted, selection, byFormat, BitVec.toNat_ofNat,
      Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq, Bool.false_eq_true,
      Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [accept_run real _ _ _ _ _ _ t hb cfg] | rw [invRun] | skip
  all_goals
    unfold decode_fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd
    simp (config := { decide := true }) only [scaledModel, decodedFraction, Geometry.lanes,
      Format.bits, dataSize, nat, HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq,
      Bool.not_false, Bool.not_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run,
      get, getThe, MonadStateOf.get, EStateM.get]
  all_goals first | rfl | (try simp only [hp16, ↓reduceIte]; rfl) |
    (cases __ArmCertEndOfDecode () t <;> rfl)

theorem step_fcvtzs_fix_simd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd.mask =
      Form.fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd.value)
    (hq : fld word 30 1 = q) (hhi : fld word 19 4 = immh)
    (hlo : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd.seeIndex
        r) [.bInt .SEE]
        (converted real bti true (q == 1#1) false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh
          immb)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 5 < segs.length := by change 5 < 16; decide
  let arm := segs[5].get ⟨1, by change 1 < 37; decide⟩
  have hp : word &&& 0xBF80FC00#32 = 0x0F00FC00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 5 hseg none 339 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed29 : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) (fld word 29 1)
      (fld word 30 1) _ = _
  rw [hrd, hrn, hlo, hhi, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 339 s.regs }
  change decode_fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd
    (real := real) rd rn immb immh 0#1 q t =
    (converted real bti true (q == 1#1) false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh
      immb).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 339 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl
  all_goals rcases highCases immh with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := { decide := true }) only [converted, selection, byFormat, BitVec.toNat_ofNat,
      Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq, Bool.false_eq_true,
      Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [accept_run real _ _ _ _ _ _ t hb cfg] | rw [invRun] | skip
  all_goals
    unfold decode_fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd
    simp (config := { decide := true }) only [scaledModel, decodedFraction, Geometry.lanes,
      Format.bits, dataSize, nat, HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq,
      Bool.not_false, Bool.not_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run,
      get, getThe, MonadStateOf.get, EStateM.get]
  all_goals first | rfl | (try simp only [hp16, ↓reduceIte]; rfl) |
    (cases __ArmCertEndOfDecode () t <;> rfl)

theorem step_fcvtzu_fix_sisd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd.mask =
      Form.fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd.value)
    (hhi : fld word 19 4 = immh) (hlo : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd.seeIndex
        r) [.bInt .SEE]
        (converted real bti false false true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh
          immb)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 5 < segs.length := by change 5 < 16; decide
  let arm := segs[5].get ⟨2, by change 2 < 37; decide⟩
  have hp : word &&& 0xFF80FC00#32 = 0x7F00FC00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 5 hseg none 340 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed29 : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) (fld word 29 1) _
      = _
  rw [hrd, hrn, hlo, hhi, fixed29]
  let t : State := { s with regs := Register.SEE.set 340 s.regs }
  change decode_fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd
    (real := real) rd rn immb immh 1#1 t =
    (converted real bti false false true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh immb).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 340 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases highCases immh with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := { decide := true }) only [converted, selection, byFormat, BitVec.toNat_ofNat,
      Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq, Bool.false_eq_true,
      Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [accept_run real _ _ _ _ _ _ t hb cfg] | rw [invRun] | skip
  all_goals
    unfold decode_fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd
    simp (config := { decide := true }) only [scaledModel, decodedFraction, Geometry.lanes,
      Format.bits, dataSize, nat, HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq,
      Bool.not_false, Bool.not_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run,
      get, getThe, MonadStateOf.get, EStateM.get]
  all_goals first | rfl | (try simp only [hp16, ↓reduceIte]; rfl) |
    (cases __ArmCertEndOfDecode () t <;> rfl)

theorem step_fcvtzu_fix_simd
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5) (s : State)
    (ready : UserReady
      Form.fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd.mask =
      Form.fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd.value)
    (hq : fld word 30 1 = q) (hhi : fld word 19 4 = immh)
    (hlo : fld word 16 3 = immb) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd.seeIndex
        r) [.bInt .SEE]
        (converted real bti true (q == 1#1) true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh
          immb)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 5 < segs.length := by change 5 < 16; decide
  let arm := segs[5].get ⟨3, by change 3 < 37; decide⟩
  have hp : word &&& 0xBF80FC00#32 = 0x2F00FC00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 5 hseg none 341 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed29 : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  rw [hroute]
  change decode_fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd
    (real := real) (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 4) (fld word 29 1)
      (fld word 30 1) _ = _
  rw [hrd, hrn, hlo, hhi, fixed29, hq]
  let t : State := { s with regs := Register.SEE.set 341 s.regs }
  change decode_fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd
    (real := real) rd rn immb immh 1#1 q t =
    (converted real bti true (q == 1#1) true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ immh immb).run
      t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 341 []
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  have b1 (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
    have hlt := v.isLt
    rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases b1 q with rfl | rfl
  all_goals rcases highCases immh with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := { decide := true }) only [converted, selection, byFormat, BitVec.toNat_ofNat,
      Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq, Bool.false_eq_true,
      Bool.true_eq, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp only [testRegs_run, hp16, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [accept_run real _ _ _ _ _ _ t hb cfg] | rw [invRun] | skip
  all_goals
    unfold decode_fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd
    simp (config := { decide := true }) only [scaledModel, decodedFraction, Geometry.lanes,
      Format.bits, dataSize, nat, HaveFP16Ext, feature_run, Bool.false_eq_true, Bool.true_eq,
      Bool.not_false, Bool.not_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Prog.run,
      get, getThe, MonadStateOf.get, EStateM.get]
  all_goals first | rfl | (try simp only [hp16, ↓reduceIte]; rfl) |
    (cases __ArmCertEndOfDecode () t <;> rfl)

end IsaWitness.ModelIface.Decode.FormsStep.SimdFpScaledToFixed
