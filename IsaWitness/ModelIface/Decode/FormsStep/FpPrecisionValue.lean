/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpArithValue
public import IsaWitness.ModelIface.Decode.FormsStep.FpUnpackBounds

/-!
# FP precision conversion value and execution model for `ModelIface.Decode.FormsStep` (D963)

Verbatim port of v10 `Std/Forms/ScalarFP/PrecisionValue`.
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpEffects
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpack
open IsaWitness.ModelIface.Decode.FormsStep.FpSpecial
open IsaWitness.ModelIface.Decode.FormsStep.FpRealLaws
open IsaWitness.ModelIface.Decode.FormsStep.FpBounds
open IsaWitness.ModelIface.Decode.FormsStep.FpRound
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpackBounds
open IsaWitness.ModelIface.Decode.FormsStep.FpArithValue
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace IsaWitness.ModelIface.Decode.FormsStep.FpPrecisionValue

def payload (src : Format) (op : BitVec src.bits) : BitVec 51 :=
  match src with
  | .half => Sail.BitVec.extractLsb op 8 0 +++ 0#42
  | .single => Sail.BitVec.extractLsb op 21 0 +++ 0#29
  | .double => Sail.BitVec.extractLsb op 50 0

def rawSign (src : Format) (op : BitVec src.bits) : BitVec 1 :=
  BitVec.setWidth 1 (BitVec.join1 [BitVec.access op (src.bits - 1)])

def quietNaN (src dst : Format) (op : BitVec src.bits) : BitVec dst.bits :=
  let bits := payload src op
  let sign := rawSign src op
  match dst with
  | .half => sign +++ 0x3F#6 +++ Sail.BitVec.extractLsb bits 50 42
  | .single => sign +++ 0x1FF#9 +++ Sail.BitVec.extractLsb bits 50 29
  | .double => sign +++ 0xFFF#12 +++ bits

def clearFZ16 (fpcr : BitVec 64) : BitVec 64 :=
  Sail.BitVec.updateSubrange fpcr 19 19 0#1

def nan (kind : FPType) : Bool := kind == .FPType_SNaN || kind == .FPType_QNaN

def altHalf (dst : Format) (fpcr : BitVec 64) : Bool :=
  dst.bits == 16 && _get_FPCRType_AHP fpcr == 1#1

def altInfinity (dst : Format) (sign : BitVec 1) : BitVec dst.bits :=
  Sail.BitVec.castWidth (sign +++ (BitVec.allOnes (dst.bits - 1)))

inductive Mode where
  | fpcr | odd

def Mode.model : Mode → BitVec 64 → FPRounding
  | .fpcr, bits => rounding bits
  | .odd, _ => .FPRounding_ODD

private theorem width (fmt : Format) :
    ((fmt.bits == 16) || ((fmt.bits == 32) || (fmt.bits == 64))) = true := by
  cases fmt <;> rfl

def convertNaN (src dst : Format) (op : BitVec src.bits) : Effects (BitVec dst.bits) :=
  .bump 963 (.bump 964 (.pure (quietNaN src dst op)))

private theorem convertNaN_sail (src dst : Format) (op : BitVec src.bits) :
    (convertNaN src dst op).sail = FPConvertNaN op dst.bits := by
  unfold convertNaN FPConvertNaN
  simp only [Effects.sail, Sail.BitVec.length, width, ArmFull.assert, PreSail.assert,
    map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq, ↓reduceIte]
  funext s
  simp only [Bind.bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  cases src <;> cases dst <;> rfl

section
variable {real : Type} [SailReal real]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]

noncomputable def execute (src dst : Format) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_float_convert_fp (real := real) d.val dst.bits n.val src.bits

noncomputable def unpackCV (src : Format) (op : BitVec src.bits) (fpcr : BitVec 64) :
    Effects (FPType × BitVec 1 × real) :=
  .bump 965 (.bump 966 (.bump 967
    (unpackBase (real := real) src op (clearFZ16 fpcr) true)))

private theorem unpackCV_sail (src : Format) (op : BitVec src.bits) (fpcr : BitVec 64) :
    (unpackCV (real := real) src op fpcr).sail = FPUnpackCV (real := real) op fpcr := by
  unfold unpackCV FPUnpackCV
  simp only [Effects.sail, unpackBase_sail, clearFZ16, bind_assoc, bind_pure]
  funext s
  simp only [Bind.bind, EStateM.bind, occLabel_run, undefined_FPType, PreSail.internal_pick_at,
    PreSail.undefined_bitvector_at, undefined_real_at, PreSail.undefined_int_at,
    PreSail.undefined_nat_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
    pure, EStateM.pure]
  generalize hu : FPUnpackBase (real := real) op (Sail.BitVec.updateSubrange fpcr 19 19 0#1) true
      (bumpState 967 (bumpState 966 (bumpState 965 s))) = res
  cases res <;> rfl

private theorem denorm_sail
    (fmt : Format) (ty : FPType) (fpcr : BitVec 64) :
    (processDenorms fmt ty .FPType_Zero fpcr).sail = FPProcessDenorm ty fmt.bits fpcr := by
  rw [processDenorms_sail]
  cases fmt <;> simp only [FPProcessDenorms, FPProcessDenorm, Format.bits,
    show (FPType.FPType_Zero == .FPType_Denormal) = false from rfl, Bool.or_false]

variable [SailReal.Laws real]

theorem unpackCV_returns
    (src : Format) (op : BitVec src.bits) (fpcr : BitVec 64) :
    (unpackCV (real := real) src op fpcr).Returns (fun p => checkedOperand (p.1, p.2.2)) :=
  unpackBase_returns src op (clearFZ16 fpcr) true

theorem finite (kind : FPType) (hn : ¬ nan kind = true)
    (hi : ¬ (kind == .FPType_Infinity) = true) : finiteType kind := by
  cases kind <;> simp (config := { decide := true }) [nan, finiteType] at *

theorem notZero (kind : FPType) (h : ¬ (kind == .FPType_Zero) = true) :
    kind ≠ .FPType_Zero := by
  intro e
  subst kind
  exact h rfl

omit [SailReal.Laws real] in
theorem roundInput (kind : FPType) (value : real) (checked : checkedOperand (kind, value))
    (hfinite : finiteType kind) (nonzero : kind ≠ .FPType_Zero) : RoundInput value :=
  ⟨checked.2 hfinite nonzero, by
    obtain ⟨ratio⟩ := checked.1 hfinite
    exact ⟨ratio.widen (by decide)⟩⟩

private theorem altInfinity_sail (dst : Format) (sign : BitVec 1) :
    altInfinity dst sign =
      Sail.BitVec.castWidth
        (sign +++ (Ones (n := Sail.Int.toNatChecked ((dst.bits : Int) -i 1)))) := by
  cases dst <;> rfl

private theorem zero_sail (dst : Format) (sign : BitVec 1) :
    (pure (FpUnpack.zero dst sign) : SailM (BitVec dst.bits)) = FPZero sign dst.bits :=
  funext fun s => (zero_run dst sign s).symm

private theorem infinity_sail (dst : Format) (sign : BitVec 1) :
    (pure (FpUnpack.infinity dst sign) : SailM (BitVec dst.bits)) = FPInfinity sign dst.bits :=
  funext fun s => (infinity_run dst sign s).symm

private theorem Mode.allowed
    (mode : Mode) (fpcr : BitVec 64) :
    mode.model fpcr ≠ .FPRounding_TIEAWAY := by
  cases mode
  · exact rounding_allowed fpcr
  · intro h
    cases h

private theorem roundCV_sail
    (dst : Format) (op : real) (input : RoundInput op) (fpcr : BitVec 64) (mode : Mode) :
    (round dst op input (clearFZ16 fpcr) (mode.model fpcr) true).sail =
      FPRoundCV op fpcr (mode.model fpcr) dst.bits := by
  rw [round_sail _ _ _ _ _ _ (mode.allowed fpcr)]
  simp only [FPRoundCV, clearFZ16, map_eq_pure_bind, Sail.BitVec.castWidth_eq, bind_pure]

noncomputable def afterUnpack (src dst : Format) (op : BitVec src.bits) (fpcr : BitVec 64)
    (mode : Mode) (input : {p : FPType × BitVec 1 × real // checkedOperand (p.1, p.2.2)}) :
    Effects (BitVec dst.bits) := do
  let kind := input.val.1
  let sign := input.val.2.1
  let value := input.val.2.2
  let ahp := altHalf dst fpcr
  if hn : nan kind then
    let result ← if ahp then pure (FpUnpack.zero dst sign)
                 else if _get_FPCRType_DN fpcr == 1#1 then defaultNaN dst fpcr
                 else convertNaN src dst op
    if kind == .FPType_SNaN || ahp then Effects.signal .FPExc_InvalidOp fpcr
    pure result
  else if hi : kind == .FPType_Infinity then
    if ahp then
      Effects.signal .FPExc_InvalidOp fpcr
      pure (altInfinity dst sign)
    else pure (FpUnpack.infinity dst sign)
  else if hz : kind == .FPType_Zero then pure (FpUnpack.zero dst sign)
  else
    let roundArgument := roundInput kind value input.property (finite kind hn hi) (notZero kind hz)
    let result ← round dst value roundArgument (clearFZ16 fpcr) (mode.model fpcr) true
    processDenorms src kind .FPType_Zero fpcr
    pure result

private noncomputable def afterUnpackModel (src dst : Format) (op : BitVec src.bits)
    (fpcr : BitVec 64) (mode : Mode) (input : FPType × BitVec 1 × real) :
    SailM (BitVec dst.bits) := do
  let (kind, sign, value) := input
  let ahp := altHalf dst fpcr
  if nan kind then
    let result ← if ahp then FPZero sign dst.bits
                 else if _get_FPCRType_DN fpcr == 1#1 then FPDefaultNaN__1 fpcr dst.bits
                 else FPConvertNaN op dst.bits
    if kind == .FPType_SNaN || ahp then FPProcessException .FPExc_InvalidOp fpcr
    pure result
  else if kind == .FPType_Infinity then
    if ahp then
      FPProcessException .FPExc_InvalidOp fpcr
      pure (altInfinity dst sign)
    else FPInfinity sign dst.bits
  else if kind == .FPType_Zero then FPZero sign dst.bits
  else
    let result ← FPRoundCV value fpcr (mode.model fpcr) dst.bits
    FPProcessDenorm kind src.bits fpcr
    pure result

private theorem pure_sail {A : Type} (x : A) :
    (pure x : Effects A).sail = (pure x : SailM A) := rfl

private theorem afterUnpack_sail
    (src dst : Format) (op : BitVec src.bits) (fpcr : BitVec 64) (mode : Mode)
    (input : {p : FPType × BitVec 1 × real // checkedOperand (p.1, p.2.2)}) :
    (afterUnpack src dst op fpcr mode input).sail =
      afterUnpackModel src dst op fpcr mode input.val := by
  rcases input with ⟨⟨kind, sign, value⟩, checked⟩
  unfold afterUnpack afterUnpackModel
  cases hn : nan kind <;> cases hi : kind == .FPType_Infinity <;>
    cases hz : kind == .FPType_Zero <;>
    simp only [hn, hi, hz, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, ↓reduceDIte,
      Effects.sail_bind_effect, Effects.sail_pure, pure_sail, Effects.sail_if, Effects.sail_signal,
      zero_sail, infinity_sail, defaultNaN_sail, convertNaN_sail, roundCV_sail, denorm_sail] <;> rfl

noncomputable def convertBody (src dst : Format) (op : BitVec src.bits) (fpcr : BitVec 64)
    (mode : Mode) : Effects (BitVec dst.bits) := do
  let value ← Effects.refineResult (unpackCV (real := real) src op fpcr)
    (unpackCV_returns src op fpcr)
  afterUnpack src dst op fpcr mode value

private theorem convertBody_sail
    (src dst : Format) (op : BitVec src.bits) (fpcr : BitVec 64) (mode : Mode) :
    (convertBody (real := real) src dst op fpcr mode).sail =
      (FPUnpackCV (real := real) op fpcr >>= afterUnpackModel src dst op fpcr mode) := by
  unfold convertBody
  rw [Effects.sail_bind_effect,
    Effects.sail_refineResult_bind _ _ _ _ (afterUnpack_sail src dst op fpcr mode), unpackCV_sail]

noncomputable def convertWithMode (src dst : Format) (op : BitVec src.bits) (fpcr : BitVec 64)
    (mode : Mode) : Effects (BitVec dst.bits) :=
  .bump 968 (.bump 969 (.bump 970 (.bump 971 (convertBody (real := real) src dst op fpcr mode))))

theorem convertWithMode_sail
    (src dst : Format) (op : BitVec src.bits) (fpcr : BitVec 64) (mode : Mode) :
    (convertWithMode (real := real) src dst op fpcr mode).sail =
      FPConvert (real := real) op fpcr (mode.model fpcr) dst.bits := by
  unfold convertWithMode FPConvert
  simp only [Effects.sail, convertBody_sail, Sail.BitVec.length, width, ArmFull.assert,
    PreSail.assert, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq,
    ↓reduceIte]
  funext s
  simp only [Bind.bind, EStateM.bind, occLabel_run, undefined_FPType, PreSail.internal_pick_at,
    PreSail.undefined_bitvector_at, undefined_real_at, PreSail.undefined_int_at,
    PreSail.undefined_nat_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
    pure, EStateM.pure]
  generalize hu : FPUnpackCV (real := real) op fpcr
    (bumpState 971 (bumpState 970 (bumpState 969 (bumpState 968 s)))) = unpacked
  cases unpacked with
  | error e out => rfl
  | ok input out =>
    rcases input with ⟨kind, sign, value⟩
    unfold afterUnpackModel
    by_cases hAlt : (dst.bits == 16 && _get_FPCRType_AHP fpcr == 1#1) = true <;>
      by_cases hDefault : (_get_FPCRType_DN fpcr == 1#1) = true <;>
        simp only [nan, altHalf, hAlt, hDefault, altInfinity_sail,
          Sail.BitVec.castWidth_eq, ↓reduceIte] <;> rfl

noncomputable def convert (src dst : Format) (op : BitVec src.bits) (fpcr : BitVec 64) :
    Effects (BitVec dst.bits) :=
  convertWithMode (real := real) src dst op fpcr .fpcr

theorem convert_sail
    (src dst : Format) (op : BitVec src.bits) (fpcr : BitVec 64) :
    (convert (real := real) src dst op fpcr).sail =
      FPConvert__1 (real := real) op fpcr dst.bits := by
  rw [convert, convertWithMode_sail]
  simp only [FPConvert__1, rounding_model, pure_bind, map_eq_pure_bind,
    Sail.BitVec.castWidth_eq, bind_pure]
  rfl

noncomputable def program (src dst : Format) (d n : Fin 32) : Prog :=
  calculation dst d d (SimdReg.readV n src.bits) (convert (real := real) src dst)

private theorem execute_model
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    (src dst : Format) (d n : Fin 32) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    execute (real := real) src dst d n s =
      calculationModel dst d d (SimdReg.readV n src.bits)
        (fun arg ctrl => FPConvert__1 (real := real) arg ctrl dst.bits) s := by
  unfold execute execute_aarch64_instrs_float_convert_fp calculationModel CheckFPEnabled64
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq]
  cases h : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok checked t =>
    cases checked
    have same := hSA.checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 h
    have cfg : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    simp only [Bind.bind, EStateM.bind, h, fpcr_read_run, readV_run n src.bits src.legal t,
      get, getThe, MonadStateOf.get, EStateM.get]
    rw [accumulate_reuse_fpcr dst d d
      (fun ctrl => FPConvert__1 (real := real) (SimdReg.readV n src.bits t.regs) ctrl dst.bits)
      t cfg]
    cases merge : IsMerging (fpcrAt t.regs) t with
    | error e out => simp only [Bind.bind, EStateM.bind, merge]
    | ok mergeEnabled out =>
      cases mergeEnabled <;>
        simp only [Bind.bind, EStateM.bind, merge, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte, Pure.pure, EStateM.pure]

theorem execute_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    (src dst : Format) (d n : Fin 32) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    execute (real := real) src dst d n s = (program (real := real) src dst d n).run s := by
  rw [execute_model _ _ _ _ _ ready, program, calculation_run _ _ _ _ _ _ ready]
  simp only [convert_sail]

end
end IsaWitness.ModelIface.Decode.FormsStep.FpPrecisionValue
