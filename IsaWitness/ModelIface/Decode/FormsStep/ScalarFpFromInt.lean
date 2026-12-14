/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpConvertValue

/-!
# `FormsStep` for scalar Int/Fixed-to-FP forms: `SCVTF`, `UCVTF` (4 forms, D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpack
open IsaWitness.ModelIface.Decode.FormsStep.FpToIntValue (IntSize)
open IsaWitness.ModelIface.Decode.FormsStep.FpToIntValue.FixedImmediate
open IsaWitness.ModelIface.Decode.FormsStep.FpConvertValue
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.ScalarFpFromInt

variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]

private theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have hlt := b.isLt
  rcases (by omega : b.toNat = 0 ∨ b.toNat = 1) with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

def intSize (sf : BitVec 1) : IntSize :=
  if sf == 1#1 then .doubleword else .word

def unscaledTail (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (unsigned : Bool) (sf : BitVec 1) (ftype : BitVec 2) (rn rd : BitVec 5) : Prog :=
  match Format.select ftype with
  | none => eodInvalid bti
  | some .half =>
    testRegs (fun r => featureAt r .FEAT_FP16)
      (EodCases.eodW bti (program (real := real) .half (intSize sf)
        ⟨rd.toNat, rd.isLt⟩ rn unsigned))
      (eodInvalid bti)
  | some .single =>
    EodCases.eodW bti (program (real := real) .single (intSize sf)
      ⟨rd.toNat, rd.isLt⟩ rn unsigned)
  | some .double =>
    EodCases.eodW bti (program (real := real) .double (intSize sf)
      ⟨rd.toNat, rd.isLt⟩ rn unsigned)

def unscaledBody (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (sites : List Nat) (unsigned : Bool) (sf : BitVec 1) (ftype : BitVec 2)
    (rn rd : BitVec 5) : Prog :=
  BtiStep.bumps sites (unscaledTail real bti unsigned sf ftype rn rd)

private theorem unscaledValid_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (fmt : Format) (unsigned : Bool) (sf : BitVec 1) (rn rd : BitVec 5)
    (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (EodCases.eodW bti (program (real := real) fmt (intSize sf)
      ⟨rd.toNat, rd.isLt⟩ rn unsigned)).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ =>
        execute (real := real) fmt (intSize sf) ⟨rd.toNat, rd.isLt⟩ rn unsigned
          (rounding (fpcrAt s.regs))) s :=
  (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (execute_run fmt (intSize sf) ⟨rd.toNat, rd.isLt⟩ rn unsigned s cfg)).symm

private theorem rejectSequence {α : Type} (tail : α → SailM Unit) (s : State) :
    EStateM.bind (EStateM.bind (__ArmCertEndOfDecode ())
      (fun _ => sailThrow (.Error_Undefined ()))) tail s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s := by
  simp only [EStateM.bind]
  cases h : __ArmCertEndOfDecode () s <;>
    simp only [h, ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw] <;> rfl

def scaledAccept (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (fmt : Format) (unsigned : Bool) (d : Fin 32) (n : BitVec 5)
    (size : IntSize) (fraction : Fin size.bits) : Prog :=
  EodCases.eodW bti (programScaled (real := real) fmt size d n unsigned fraction)

def scaledByWidth (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (fmt : Format) (unsigned : Bool) (d : Fin 32) (n : BitVec 5)
    (sf : BitVec 1) (scale : BitVec 6) : Prog :=
  if sf == 1#1 then scaledAccept real bti fmt unsigned d n .doubleword (doubleFraction scale)
  else if legal : scale.msb then
    scaledAccept real bti fmt unsigned d n .word (wordFraction scale legal)
  else eodInvalid bti

def scaledTail (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (unsigned : Bool) (sf : BitVec 1) (ftype : BitVec 2) (scale : BitVec 6)
    (rn rd : BitVec 5) : Prog :=
  match Format.select ftype with
  | none => eodInvalid bti
  | some .half =>
    testRegs (fun r => featureAt r .FEAT_FP16)
      (scaledByWidth real bti .half unsigned ⟨rd.toNat, rd.isLt⟩ rn sf scale)
      (eodInvalid bti)
  | some .single => scaledByWidth real bti .single unsigned ⟨rd.toNat, rd.isLt⟩ rn sf scale
  | some .double => scaledByWidth real bti .double unsigned ⟨rd.toNat, rd.isLt⟩ rn sf scale

def scaledBody (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (sites : List Nat) (unsigned : Bool) (sf : BitVec 1) (ftype : BitVec 2)
    (scale : BitVec 6) (rn rd : BitVec 5) : Prog :=
  BtiStep.bumps sites (scaledTail real bti unsigned sf ftype scale rn rd)

private noncomputable def rawWidth {real : Type} [SailReal real] (fmt : Format) (unsigned : Bool)
    (d : Fin 32) (n : BitVec 5) (sf : BitVec 1) (scale : BitVec 6) : SailM Unit := do
  if (sf == 0#1) && ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access scale 5])) == 0#1) then
    __ArmCertEndOfDecode ()
    sailThrow (.Error_Undefined ())
  else
    let fpcr ← FPCR_read ()
    let rm ← FPRoundingMode fpcr
    __ArmCertEndOfDecode ()
    execute_aarch64_instrs_float_convert_fix (real := real) d.val fmt.bits
      (Sail.Int.toNatChecked (64 -i (BitVec.toNat scale)))
      (Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int))
      n.toNat .FPConvOp_CVT_ItoF rm unsigned

private theorem scaledByWidth_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (fmt : Format) (unsigned : Bool) (d : Fin 32) (n : BitVec 5)
    (sf : BitVec 1) (scale : BitVec 6) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (scaledByWidth real bti fmt unsigned d n sf scale).run s =
      rawWidth (real := real) fmt unsigned d n sf scale s := by
  have acceptedRun (size : IntSize) (fraction : Fin size.bits) :
      (scaledAccept real bti fmt unsigned d n size fraction).run s =
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => executeScaled (real := real) fmt size d n unsigned fraction
            (rounding (fpcrAt s.regs))) s :=
    (hEod.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
      (executeScaled_run fmt size d n unsigned fraction s cfg)).symm
  rcases bit1_cases sf with rfl | rfl <;>
    cases h : scale.msb <;>
    simp (config := { decide := true }) only [scaledByWidth, rawWidth, scaleMsb, h,
      Bool.not_true, Bool.not_false, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
      Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte,
      Bind.bind, EStateM.bind, fpcr_read_run, rounding_run,
      eodInvalid_run _ _ hb cfg, acceptedRun, executeScaled,
      fracNat, IntSize.bits, wordFraction, doubleFraction] <;> rfl

theorem step_scvtf
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.scvtf_float_int_aarch64_instrs_float_convert_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.scvtf_float_int_aarch64_instrs_float_convert_int.mask =
      Form.scvtf_float_int_aarch64_instrs_float_convert_int.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.scvtf_float_int_aarch64_instrs_float_convert_int.seeIndex r) [.bInt .SEE]
        (unscaledBody real bti [4235, 4236, 4237] false sf ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 3 < segs.length := by change 3 < 16; decide
  let arm := segs[3].get ⟨42, by change 42 < 43; decide⟩
  have hp : word &&& 0x7f3ffc00#32 = 0x1e220000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 3 hseg none 296 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 2#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 0#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_scvtf_float_int_aarch64_instrs_float_convert_int (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 2)
    (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 296 s.regs }
  change decode_scvtf_float_int_aarch64_instrs_float_convert_int (real := real)
    rd rn 2#3 0#2 ftype sf t0 =
    (unscaledBody real bti [4235, 4236, 4237] false sf ftype rn rd).run t0
  have selector : Sail.BitVec.extractLsb (2#3) 2 1 +++ (0#2) = 4#4 := by decide
  have itoF : (Sail.BitVec.castWidth (m := 2)
      (Sail.BitVec.extractLsb (4#4) 3 2) == (0b00#2 : BitVec 2)) = false := by decide
  have unsupported : ((Sail.BitVec.castWidth (m := 4) (4#4)) != 0b1101#4) = true := by decide
  have unsignedBit : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (2#3) 0]) == 1#1) = false := by decide
  have widthRun (sf : BitVec 1) :
      Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int) =
        IntSize.bits (intSize sf) := by
    rcases bit1_cases sf with rfl | rfl <;> rfl
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [unscaledBody, bumps_run]
  let t := BtiStep.bumpsState [4235, 4236, 4237] t0
  have ht : t.regs = t0.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 296 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (unscaledTail real bti false sf ftype rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [unscaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := ht ▸ hp16
    first | rw [unscaledValid_run real _ _ _ _ _ _ t hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_scvtf_float_int_aarch64_instrs_float_convert_int
    simp only [selector, itoF, unsupported, unsignedBit, HaveFP16Ext, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, bind_assoc, pure_bind]
    have zeroRun : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
    simp only [execute, intSize, IntSize.bits, Format.bits, nat, widthRun, zeroRun]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    try simp only [nat, widthRun, zeroRun, fpcr_read_run, rounding_run, EStateM.bind, EStateM.pure]
  all_goals
  all_goals
    first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | exact rejectSequence (α := Int) _ t
    | skip
  all_goals
    let getHalf : SailM Int :=
      EStateM.bind (IsFeatureImplemented .FEAT_FP16) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    try simp only [nat, widthRun, fpcr_read_run, rounding_run, EStateM.bind, EStateM.pure]
  all_goals
    first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | exact rejectSequence (α := Int) _ t

theorem step_ucvtf
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.ucvtf_float_int_aarch64_instrs_float_convert_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.ucvtf_float_int_aarch64_instrs_float_convert_int.mask =
      Form.ucvtf_float_int_aarch64_instrs_float_convert_int.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.ucvtf_float_int_aarch64_instrs_float_convert_int.seeIndex r) [.bInt .SEE]
        (unscaledBody real bti [4238, 4239, 4240] true sf ftype rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨0, by change 0 < 41; decide⟩
  have hp : word &&& 0x7f3ffc00#32 = 0x1e230000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 297 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 3#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 0#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_ucvtf_float_int_aarch64_instrs_float_convert_int (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 16 3) (fld word 19 2)
    (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 297 s.regs }
  change decode_ucvtf_float_int_aarch64_instrs_float_convert_int (real := real)
    rd rn 3#3 0#2 ftype sf t0 =
    (unscaledBody real bti [4238, 4239, 4240] true sf ftype rn rd).run t0
  have selector : Sail.BitVec.extractLsb (3#3) 2 1 +++ (0#2) = 4#4 := by decide
  have itoF : (Sail.BitVec.castWidth (m := 2)
      (Sail.BitVec.extractLsb (4#4) 3 2) == (0b00#2 : BitVec 2)) = false := by decide
  have unsupported : ((Sail.BitVec.castWidth (m := 4) (4#4)) != 0b1101#4) = true := by decide
  have unsignedBit : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (3#3) 0]) == 1#1) = true := by decide
  have widthRun (sf : BitVec 1) :
      Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int) =
        IntSize.bits (intSize sf) := by
    rcases bit1_cases sf with rfl | rfl <;> rfl
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [unscaledBody, bumps_run]
  let t := BtiStep.bumpsState [4238, 4239, 4240] t0
  have ht : t.regs = t0.regs := bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 297 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (unscaledTail real bti true sf ftype rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [unscaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := ht ▸ hp16
    first | rw [unscaledValid_run real _ _ _ _ _ _ t hbT cfgT] | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_ucvtf_float_int_aarch64_instrs_float_convert_int
    simp only [selector, itoF, unsupported, unsignedBit, HaveFP16Ext, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, bind_assoc, pure_bind]
    have zeroRun : Sail.Int.toNatChecked (0 : Int) = 0 := rfl
    simp only [execute, intSize, IntSize.bits, Format.bits, nat, widthRun, zeroRun]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, beq_self_eq_true, ite_true]
    try simp only [nat, widthRun, zeroRun, fpcr_read_run, rounding_run, EStateM.bind, EStateM.pure]
  all_goals
  all_goals
    first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | exact rejectSequence (α := Int) _ t
    | skip
  all_goals
    let getHalf : SailM Int :=
      EStateM.bind (IsFeatureImplemented .FEAT_FP16) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    try simp only [nat, widthRun, fpcr_read_run, rounding_run, EStateM.bind, EStateM.pure]
  all_goals
    first
    | rfl
    | rcases bit1_cases sf with rfl | rfl <;> rfl
    | exact rejectSequence (α := Int) _ t

theorem step_scvtfFix
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (scale : BitVec 6) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.scvtf_float_fix_aarch64_instrs_float_convert_fix s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.scvtf_float_fix_aarch64_instrs_float_convert_fix.mask =
      Form.scvtf_float_fix_aarch64_instrs_float_convert_fix.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hscale : fld word 10 6 = scale) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.scvtf_float_fix_aarch64_instrs_float_convert_fix.seeIndex r) [.bInt .SEE]
        (scaledBody real bti [4252, 4253, 4254] false sf ftype scale rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨39, by change 39 < 41; decide⟩
  have hp : word &&& 0x7f3f0000#32 = 0x1e020000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 336 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 2#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 0#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_scvtf_float_fix_aarch64_instrs_float_convert_fix (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 10 6) (fld word 16 3)
    (fld word 19 2) (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, hscale, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 336 s.regs }
  change decode_scvtf_float_fix_aarch64_instrs_float_convert_fix (real := real)
    rd rn scale 2#3 0#2 ftype sf t0 =
    (scaledBody real bti [4252, 4253, 4254] false sf ftype scale rn rd).run t0
  have selector : BitVec.setWidth 4 (Sail.BitVec.extractLsb 2#3 2 1 +++ 0#2) = 4#4 := by
    decide
  have signed : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access 2#3 0]) == 1#1) = false := by decide
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [scaledBody, bumps_run]
  let t := BtiStep.bumpsState [4252, 4253, 4254] t0
  have keep : t.regs = t0.regs := bumpsState_regs _ _
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 336 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [keep]
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [keep]
  change _ = (scaledTail real bti false sf ftype scale rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [scaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := keep ▸ hp16
    first
    | rw [scaledByWidth_run real _ _ _ _ _ _ _ t hbT cfgT]
    | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_scvtf_float_fix_aarch64_instrs_float_convert_fix
    simp only [selector, signed, HaveFP16Ext, feature_run, hpS, hp16,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, bind_assoc, pure_bind]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, feature_run, hpS, hp16, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte]
    try simp only [rawWidth, Format.bits, nat, fpcr_read_run, rounding_run,
      Bind.bind, EStateM.bind, EStateM.pure]
  all_goals first | rfl | exact rejectSequence (α := Int) _ t | skip
  all_goals
    let getHalf : SailM Int :=
      EStateM.bind (IsFeatureImplemented .FEAT_FP16) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals first | rfl | exact rejectSequence (α := Int) _ t

theorem step_ucvtfFix
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (sf : BitVec 1) (ftype : BitVec 2) (scale : BitVec 6) (rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.ucvtf_float_fix_aarch64_instrs_float_convert_fix s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.ucvtf_float_fix_aarch64_instrs_float_convert_fix.mask =
      Form.ucvtf_float_fix_aarch64_instrs_float_convert_fix.value)
    (hsf : fld word 31 1 = sf) (hftype : fld word 22 2 = ftype)
    (hscale : fld word 10 6 = scale) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.ucvtf_float_fix_aarch64_instrs_float_convert_fix.seeIndex r) [.bInt .SEE]
        (scaledBody real bti [4255, 4256, 4257] true sf ftype scale rn rd)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 4 < segs.length := by change 4 < 16; decide
  let arm := segs[4].get ⟨40, by change 40 < 41; decide⟩
  have hp : word &&& 0x7f3f0000#32 = 0x1e030000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 4 hseg none 337 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixedOp : fld word 16 3 = 3#3 := sliceOfMask (lo := 16) (len := 3) hp (by decide)
  have fixedRm : fld word 19 2 = 0#2 := sliceOfMask (lo := 19) (len := 2) hp (by decide)
  rw [hroute]
  change decode_ucvtf_float_fix_aarch64_instrs_float_convert_fix (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 10 6) (fld word 16 3)
    (fld word 19 2) (fld word 22 2) (fld word 31 1) _ = _
  rw [hrd, hrn, hscale, fixedOp, fixedRm, hftype, hsf]
  let t0 : State := { s with regs := Register.SEE.set 337 s.regs }
  change decode_ucvtf_float_fix_aarch64_instrs_float_convert_fix (real := real)
    rd rn scale 3#3 0#2 ftype sf t0 =
    (scaledBody real bti [4255, 4256, 4257] true sf ftype scale rn rd).run t0
  have selector : BitVec.setWidth 4 (Sail.BitVec.extractLsb 3#3 2 1 +++ 0#2) = 4#4 := by
    decide
  have signed : (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access 3#3 0]) == 1#1) = true := by decide
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [scaledBody, bumps_run]
  let t := BtiStep.bumpsState [4255, 4256, 4257] t0
  have keep : t.regs = t0.regs := bumpsState_regs _ _
  have cfg0 : ReadyBtiStep.ExecutionConfig t0.regs := hRdy.preparedConfig ready 337 []
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [keep]
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [keep]
  change _ = (scaledTail real bti true sf ftype scale rn rd).run t
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [scaledTail, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    have hpS : featureAt t0.regs .FEAT_FP16 = _ := keep ▸ hp16
    first
    | rw [scaledByWidth_run real _ _ _ _ _ _ _ t hbT cfgT]
    | rw [eodInvalid_run _ _ hbT cfgT]
    unfold decode_ucvtf_float_fix_aarch64_instrs_float_convert_fix
    simp only [selector, signed, HaveFP16Ext, feature_run, hpS, hp16,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, bind_assoc, pure_bind]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, feature_run, hpS, hp16, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte]
    try simp only [rawWidth, Format.bits, nat, fpcr_read_run, rounding_run,
      Bind.bind, EStateM.bind, EStateM.pure]
  all_goals first | rfl | exact rejectSequence (α := Int) _ t | skip
  all_goals
    let getHalf : SailM Int :=
      EStateM.bind (IsFeatureImplemented .FEAT_FP16) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, EStateM.bind, feature_run, hpS, hp16, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals first | rfl | exact rejectSequence (α := Int) _ t

end IsaWitness.ModelIface.Decode.FormsStep.ScalarFpFromInt
