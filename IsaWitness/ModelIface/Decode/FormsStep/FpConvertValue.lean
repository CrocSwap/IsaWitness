/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpToIntValue
public import IsaWitness.ModelIface.Decode.FormsStep.FpRound

/-!
# Scalar Int/Fixed-to-FP value and execution model for `ModelIface.Decode.FormsStep` (D963)

Verbatim port of v10 `Std/Forms/ScalarFP/ConvertValue`.
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpEffects
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpack
open IsaWitness.ModelIface.Decode.FormsStep.FpRealLaws
open IsaWitness.ModelIface.Decode.FormsStep.FpBounds
open IsaWitness.ModelIface.Decode.FormsStep.FpRound
open IsaWitness.ModelIface.Decode.FormsStep.FpToIntValue
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

namespace IsaWitness.ModelIface.Decode.FormsStep.FpConvertValue

def integer (size : IntSize) (unsigned : Bool) (x : BitVec size.bits) : Int :=
  if unsigned then (x.toNat : Int) else x.toInt

theorem integer_bounded (size : IntSize) (unsigned : Bool) (x : BitVec size.bits) :
    (integer size unsigned x).natAbs < 2 ^ 8192 := by
  have bound : (integer size unsigned x).natAbs < 2 ^ 64 := by
    cases unsigned
    · simp only [integer, Bool.false_eq_true, ↓reduceIte]
      have lo := BitVec.le_toInt x
      have hi := BitVec.toInt_lt (x := x)
      cases size <;> simp [IntSize.bits] at lo hi <;> omega
    · have h := x.isLt
      cases size <;> simp [integer, IntSize.bits] at h ⊢ <;> omega
  have wider : 2 ^ 64 ≤ (2 : Nat) ^ 8192 :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by decide : 64 ≤ 8192)
  exact Nat.lt_of_lt_of_le bound wider

private theorem aslInt_run (size : IntSize) (unsigned : Bool) (x : BitVec size.bits) (s : State) :
    asl_Int x unsigned s = .ok (integer size unsigned x) s := by
  cases size <;> cases unsigned <;> rfl

abbrev Fraction (size : IntSize) := Fin (size.bits + 1)

def zeroFraction (size : IntSize) : Fraction size := ⟨0, by omega⟩

def positiveFraction (size : IntSize) (fraction : Fin size.bits) : Fraction size :=
  ⟨fraction.val + 1, Nat.succ_lt_succ fraction.isLt⟩

def readInt (size : IntSize) (n : BitVec 5) (r : Regs) : BitVec size.bits :=
  match size with
  | .word =>
    if n.toNat = 31 then 0#32 else BitVec.extractLsb 31 0 ((r.gpr[n.toNat]?).getD 0)
  | .doubleword =>
    if n.toNat = 31 then 0#64 else (r.gpr[n.toNat]?).getD 0

def writeback (fmt : Format) (d : Fin 32) (merge : Bool) (seed : BitVec 128)
    (value : BitVec fmt.bits) : Prog :=
  if merge then finish fmt d seed value
  else SimdReg.writeV d (fun _ => VectorLanes.insert (0 : BitVec fmt.bits) 0 fmt.bits value)

def seedAt (d : Fin 32) (merge : Bool) (r : Regs) : BitVec 128 :=
  if merge then SimdReg.readV d 128 r else 0

section
variable {real : Type} [SailReal real] [SailReal.Laws real]

def scaledInteger (fraction : Nat) (n : Int) : real :=
  if fraction = 0 then ofInt n else ratio n (2 ^ fraction : Nat)

noncomputable def execute (fmt : Format) (size : IntSize) (d : Fin 32) (n : BitVec 5)
    (unsigned : Bool) (mode : FPRounding) : SailM Unit :=
  execute_aarch64_instrs_float_convert_int (real := real) d.val fmt.bits size.bits n.toNat
    .FPConvOp_CVT_ItoF 0 mode unsigned

noncomputable def executeScaled (fmt : Format) (size : IntSize) (d : Fin 32) (n : BitVec 5)
    (unsigned : Bool) (fraction : Fin size.bits) (mode : FPRounding) : SailM Unit :=
  execute_aarch64_instrs_float_convert_fix (real := real) d.val fmt.bits (fraction.val + 1)
    size.bits n.toNat .FPConvOp_CVT_ItoF mode unsigned

private theorem scaleZero (n : Int) : div_real (to_real n : real) (real_power 2 0) = ofInt n := by
  have invOne : inv (one : real) = one := by
    calc
      inv (one : real) = mul (inv one) one := (Laws.mul_one _).symm
      _ = mul one (inv one) := Laws.mul_comm _ _
      _ = one := Laws.mul_inv _ (Ne.symm Laws.zero_ne_one)
  simp only [real_power, zpow, npow_eq_spec, realNpowSpec, div_real, SailReal.div,
    invOne, Laws.mul_one]

private theorem powerOfTwo (fraction : Nat) :
    real_power (2 : real) (fraction : Int) = ofInt ((2 ^ fraction : Nat) : Int) := by
  change npow (ofInt 2) fraction = twoPower fraction
  rw [npow_eq_spec]
  induction fraction with
  | zero => rfl
  | succ n ih => rw [realNpowSpec, ih, twoPower_succ]

private theorem scaledInteger_eq (fraction : Nat) (n : Int) :
    div_real (to_real n : real) (real_power 2 (fraction : Int)) = scaledInteger fraction n := by
  cases fraction
  · exact scaleZero n
  · rw [powerOfTwo]
    simp only [scaledInteger, Nat.succ_ne_zero, ↓reduceIte]
    rfl

def scaledBounds (size : IntSize) (unsigned : Bool) (x : BitVec size.bits)
    (fraction : Fraction size) :
    BoundedRatio 8192 (scaledInteger (real := real) fraction.val (integer size unsigned x)) := by
  by_cases zeroFraction : fraction.val = 0
  · rw [scaledInteger, ite_eq_left zeroFraction]
    exact BoundedRatio.integer _ _ (integer_bounded size unsigned x)
  · rw [scaledInteger, ite_eq_right zeroFraction]
    refine ⟨integer size unsigned x, 2 ^ fraction.val, Nat.pow_pos (by decide),
      integer_bounded size unsigned x, Nat.pow_le_pow_right (by decide) ?_, rfl⟩
    have bound : size.bits ≤ 64 := by cases size <;> decide
    exact Nat.le_trans (Nat.lt_succ_iff.mp fraction.isLt) (Nat.le_trans bound (by decide))

noncomputable def integerToFloatAt (fmt : Format) (size : IntSize) (unsigned : Bool)
    (x : BitVec size.bits) (fpcr : BitVec 64) (fraction : Fraction size) :
    Effects (BitVec fmt.bits) :=
  let operand : real := scaledInteger fraction.val (integer size unsigned x)
  .bump 899 <|
    if hz : eq_real operand 0 = true then .pure (FpUnpack.zero fmt 0#1)
    else
      let input : RoundInput operand :=
        ⟨fun h => hz ((Laws.beq_iff _ _).mpr h), ⟨scaledBounds size unsigned x fraction⟩⟩
      round fmt operand input (Sail.BitVec.updateSubrange fpcr 26 26 0#1) (rounding fpcr) true

private theorem zero_run (fmt : Format) :
    FPZero (0#1) fmt.bits = (pure (FpUnpack.zero fmt 0#1) : SailM (BitVec fmt.bits)) := by
  cases fmt <;> rfl

private theorem fpWidth (fmt : Format) :
    ((fmt.bits == 16) || ((fmt.bits == 32) || (fmt.bits == 64))) = true := by
  cases fmt <;> rfl

private theorem intWidth (size : IntSize) (x : BitVec size.bits) :
    ((Sail.BitVec.length x == 16) ||
      ((Sail.BitVec.length x == 32) || (Sail.BitVec.length x == 64))) = true := by
  cases size <;> rfl

theorem integerToFloatAt_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    (fmt : Format) (size : IntSize) (unsigned : Bool)
    (x : BitVec size.bits) (fpcr : BitVec 64) (fraction : Fraction size) :
    (integerToFloatAt (real := real) fmt size unsigned x fpcr fraction).sail =
      FixedToFP (real := real) x (fraction.val : Int) unsigned fpcr (rounding fpcr) fmt.bits := by
  have odd : bne (rounding fpcr) .FPRounding_ODD = true := by
    unfold rounding
    split <;> rfl
  unfold integerToFloatAt FixedToFP
  simp only [Effects.sail, fpWidth, intWidth, ArmFull.assert, PreSail.assert,
    bind_assoc, pure_bind, map_eq_pure_bind, Sail.BitVec.castWidth_eq, bind_pure]
  funext s
  have fractional : ((fraction.val : Int) ≥b 0) = true :=
    decide_eq_true (Int.natCast_nonneg fraction.val)
  simp only [Bind.bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    odd, fractional, aslInt_run, scaledInteger_eq, ite_true, ↓reduceIte]
  by_cases hz :
      eq_real (scaledInteger (real := real) fraction.val (integer size unsigned x)) 0 = true
  · simp only [hz, ↓reduceDIte, ↓reduceIte, Effects.sail_pure, zero_run]
  · simp only [hz, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, round_mode_sail, FPRound__1,
      map_eq_pure_bind, Sail.BitVec.castWidth_eq, bind_pure]

noncomputable def integerToFloat (fmt : Format) (size : IntSize) (unsigned : Bool)
    (x : BitVec size.bits) (fpcr : BitVec 64) : Effects (BitVec fmt.bits) :=
  integerToFloatAt (real := real) fmt size unsigned x fpcr (zeroFraction size)

theorem integerToFloat_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    (fmt : Format) (size : IntSize) (unsigned : Bool)
    (x : BitVec size.bits) (fpcr : BitVec 64) :
    (integerToFloat (real := real) fmt size unsigned x fpcr).sail =
      FixedToFP (real := real) x 0 unsigned fpcr (rounding fpcr) fmt.bits :=
  integerToFloatAt_sail fmt size unsigned x fpcr (zeroFraction size)

private theorem intRead
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (size : IntSize) (n : BitVec 5) (s : State) :
    X_read n.toNat size.bits s = .ok (readInt size n s.regs) s := by
  cases size
  · exact hGprRegs.x_read32_total_spec _ _ n.isLt
  · exact hGprRegs.x_read64_total_spec _ _ n.isLt

private noncomputable def writebackModel (fmt : Format) (d : Fin 32) (merge : Bool)
    (seed : BitVec 128) (value : BitVec fmt.bits) : SailM Unit :=
  if merge then do
    let result ← Elem_set seed 0 fmt.bits value
    V_set d.val 128 result
  else do
    let result ← Elem_set (0 : BitVec fmt.bits) 0 fmt.bits value
    V_set d.val fmt.bits result

private theorem writeback_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    (fmt : Format) (d : Fin 32) (merge : Bool) (seed : BitVec 128)
    (v : BitVec fmt.bits) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (writeback fmt d merge seed v).run s = writebackModel fmt d merge seed v s := by
  cases merge
  · simp only [writeback, writebackModel, Bool.false_eq_true, ↓reduceIte]
    have insertion : Elem_set (0 : BitVec fmt.bits) (0 : Int) fmt.bits v s =
        .ok (VectorLanes.insert (0 : BitVec fmt.bits) 0 fmt.bits v) s :=
      insert_run _ 0 fmt.bits v (by simp) s
    rw [← hVS.writeV_run d fmt.legal _ s cfg]
    simp only [Bind.bind, EStateM.bind, insertion]
  · exact finish_run fmt d seed v s cfg

private def seedModel (d : Fin 32) (merge : Bool) : SailM (BitVec 128) :=
  if merge then V_read d.val 128 else pure 0

private theorem seed_run (d : Fin 32) (merge : Bool) (s : State) :
    seedModel d merge s = .ok (seedAt d merge s.regs) s := by
  cases merge
  · rfl
  · exact readV_run d 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) s

noncomputable def transfer (fmt : Format) (size : IntSize) (d : Fin 32)
    (n : BitVec 5) (unsigned merge : Bool) (fpcr : BitVec 64)
    (first last : Nat) (fraction : Fraction size) : Prog :=
  BtiStep.bumps [first, last] <|
  .peek (readInt size n) fun x =>
  .peek (seedAt d merge) fun seed =>
    (integerToFloatAt (real := real) fmt size unsigned x fpcr fraction).lower
      (writeback fmt d merge seed)

private noncomputable def transferModel (fmt : Format) (size : IntSize) (d : Fin 32)
    (n : BitVec 5) (unsigned merge : Bool) (fpcr : BitVec 64)
    (first last : Nat) (fraction : Fraction size) : SailM Unit := do
  let _ ← occLabel first
  let _ ← occLabel last
  let x ← X_read n.toNat size.bits
  let seed ← seedModel d merge
  let v ← FixedToFP (real := real) x (fraction.val : Int) unsigned fpcr (rounding fpcr) fmt.bits
  writebackModel fmt d merge seed v

private theorem transfer_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (fmt : Format) (size : IntSize) (d : Fin 32)
    (n : BitVec 5) (unsigned merge : Bool) (fpcr : BitVec 64)
    (first last : Nat) (fraction : Fraction size) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (transfer (real := real) fmt size d n unsigned merge fpcr first last fraction).run s =
      transferModel (real := real) fmt size d n unsigned merge fpcr first last fraction s := by
  let t := BtiStep.bumpsState [first, last] s
  have same : t.regs = s.regs := bumpsState_regs _ _
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
  have expansion : BtiStep.bumpsState [first, last] s = bumpState last (bumpState first s) := rfl
  unfold transfer transferModel
  rw [bumps_run]
  simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    occLabel_run, ← expansion, intRead, seed_run]
  rw [Effects.lower_run _ _ _ cfgT]
  let conversion :=
    integerToFloatAt (real := real) fmt size unsigned (readInt size n t.regs) fpcr fraction
  change EStateM.bind conversion.sail _ t = _
  generalize h : conversion.sail t = outcome
  have source : conversion.sail =
      FixedToFP (real := real) (readInt size n t.regs) (fraction.val : Int) unsigned
        fpcr (rounding fpcr) fmt.bits :=
    integerToFloatAt_sail _ _ _ _ _ fraction
  have exactSource : FixedToFP (real := real) (readInt size n t.regs) (fraction.val : Int)
      unsigned fpcr (rounding fpcr) fmt.bits t = outcome := source.symm ▸ h
  dsimp only [t] at exactSource
  cases outcome with
  | error e out => simp only [EStateM.bind, h, exactSource]
  | ok v out =>
    have cfgOut := Effects.ready_of_sail_ok conversion t cfgT v out h
    simp only [EStateM.bind, h, exactSource]
    exact writeback_run fmt d merge (seedAt d merge t.regs) v out cfgOut

noncomputable def programAt (fmt : Format) (size : IntSize) (d : Fin 32) (n : BitVec 5)
    (unsigned : Bool) (first last : Nat) (fraction : Fraction size) : Prog :=
  checkFpen (.peek fpcrAt fun fpcr =>
    askMerging (fun _ => fpcr) (fun merge =>
      transfer (real := real) fmt size d n unsigned merge fpcr first last fraction))

private noncomputable def executeModel (fmt : Format) (size : IntSize) (d : Fin 32) (n : BitVec 5)
    (unsigned : Bool) (first last : Nat) (fraction : Fraction size) : SailM Unit := do
  CheckFPEnabled64 ()
  let fpcr ← FPCR_read ()
  let merge ← IsMerging fpcr
  transferModel (real := real) fmt size d n unsigned merge fpcr first last fraction

private theorem programAt_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (fmt : Format) (size : IntSize) (d : Fin 32) (n : BitVec 5)
    (unsigned : Bool) (first last : Nat) (fraction : Fraction size)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (programAt (real := real) fmt size d n unsigned first last fraction).run s =
      executeModel (real := real) fmt size d n unsigned first last fraction s := by
  rw [programAt, ← hSA.checkFpen_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  unfold executeModel CheckFPEnabled64
  cases h : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok v t =>
    cases v
    have same := hSA.checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 h
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    simp only [Bind.bind, EStateM.bind, h, Prog.run, get, getThe, MonadStateOf.get, EStateM.get,
      fpcr_read_run, askMerging_run, merging_run _ t cfgT]
    have cfgOut : ReadyBtiStep.ExecutionConfig
        (BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t).regs := by
      rwa [bumpsState_regs]
    exact transfer_run _ _ _ _ _ _ _ first last fraction _ cfgOut

noncomputable def program (fmt : Format) (size : IntSize) (d : Fin 32) (n : BitVec 5)
    (unsigned : Bool) : Prog :=
  programAt (real := real) fmt size d n unsigned 4196 4197 (zeroFraction size)

noncomputable def programScaled (fmt : Format) (size : IntSize) (d : Fin 32) (n : BitVec 5)
    (unsigned : Bool) (fraction : Fin size.bits) : Prog :=
  programAt (real := real) fmt size d n unsigned 4244 4245 (positiveFraction size fraction)

theorem execute_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (fmt : Format) (size : IntSize) (d : Fin 32) (n : BitVec 5)
    (unsigned : Bool) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute (real := real) fmt size d n unsigned (rounding (fpcrAt s.regs)) s =
      (program (real := real) fmt size d n unsigned).run s := by
  rw [program, programAt_run _ _ _ _ _ 4196 4197 (zeroFraction size) _ cfg]
  unfold execute executeModel execute_aarch64_instrs_float_convert_int CheckFPEnabled64
  simp only [show (FPConvOp.FPConvOp_CVT_ItoF == .FPConvOp_CVT_FtoI_JS) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind, bind_assoc, pure_bind,
    Sail.BitVec.castWidth_eq, bind_pure]
  cases h : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok v t =>
    cases v
    have same := hSA.checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 h
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    have stable : fpcrAt s.regs = fpcrAt t.regs := congrArg fpcrAt same.symm
    simp only [Bind.bind, EStateM.bind, h, fpcr_read_run, merging_run _ t cfgT, stable]
    let mid := BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t
    generalize hm : (mergePlan (fpcrAt t.regs) t.regs).1 = merge
    unfold transferModel
    simp only [Bind.bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
    cases fmt <;> cases size <;> cases merge <;>
      simp only [Format.bits, IntSize.bits, Bool.false_eq_true, Bool.true_eq, Bool.true_and,
        ↓reduceIte, Sail.Int.toNatChecked, Bool.and_self, fpWidth, intWidth,
        ArmFull.assert, PreSail.assert, seedModel, writebackModel, Bind.bind, EStateM.bind,
        Pure.pure, EStateM.pure, Zeros] <;> rfl

theorem executeScaled_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (fmt : Format) (size : IntSize) (d : Fin 32) (n : BitVec 5)
    (unsigned : Bool) (fraction : Fin size.bits)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    executeScaled (real := real) fmt size d n unsigned fraction (rounding (fpcrAt s.regs)) s =
      (programScaled (real := real) fmt size d n unsigned fraction).run s := by
  rw [programScaled, programAt_run _ _ _ _ _ 4244 4245 (positiveFraction size fraction) _ cfg]
  unfold executeScaled executeModel execute_aarch64_instrs_float_convert_fix CheckFPEnabled64
  simp only [show (FPConvOp.FPConvOp_CVT_ItoF == .FPConvOp_CVT_FtoI_JS) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind, bind_assoc, pure_bind,
    Sail.BitVec.castWidth_eq, bind_pure]
  cases h : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok v t =>
    cases v
    have same := hSA.checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 h
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    have stable : fpcrAt s.regs = fpcrAt t.regs := congrArg fpcrAt same.symm
    simp only [Bind.bind, EStateM.bind, h, fpcr_read_run, merging_run _ t cfgT, stable]
    let mid := BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t
    generalize hm : (mergePlan (fpcrAt t.regs) t.regs).1 = merge
    unfold transferModel
    simp only [Bind.bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
    cases fmt <;> cases size <;> cases merge <;>
      simp only [Format.bits, IntSize.bits, Bool.false_eq_true, Bool.true_eq, Bool.true_and,
        ↓reduceIte, Sail.Int.toNatChecked, Bool.and_self, fpWidth, intWidth,
        ArmFull.assert, PreSail.assert, seedModel, writebackModel, Bind.bind, EStateM.bind,
        Pure.pure, EStateM.pure, Zeros, positiveFraction] <;> rfl

end
end IsaWitness.ModelIface.Decode.FormsStep.FpConvertValue
