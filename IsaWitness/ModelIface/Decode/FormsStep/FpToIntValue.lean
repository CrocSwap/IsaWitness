/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpFixedPointValue
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs

/-!
# Scalar FP-to-Int value and execution model for `ModelIface.Decode.FormsStep` (D963)

Verbatim port of v10 `Std/Forms/ScalarFP/ToIntValue` + `Convert.IntSize` + `FixedImmediate`.
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpEffects
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpFixedPointValue
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

namespace IsaWitness.ModelIface.Decode.FormsStep.FpToIntValue

inductive IntSize where
  | word | doubleword

@[reducible] def IntSize.bits : IntSize → Nat
  | .word => 32
  | .doubleword => 64

namespace FixedImmediate

theorem scaleMsb (scale : BitVec 6) :
    (BitVec.setWidth 1 (BitVec.join1 [BitVec.access scale 5]) == 0#1) = !scale.msb := by
  rw [IsaWitness.ModelIface.Decode.singletonAccess scale 5 (by decide)]
  change (BitVec.ofBool scale.msb == 0#1) = !scale.msb
  cases scale.msb <;> rfl

def wordFraction (scale : BitVec 6) (accepted : scale.msb = true) : Fin IntSize.word.bits :=
  ⟨63 - scale.toNat, by
    have low : 32 ≤ scale.toNat := BitVec.toNat_ge_of_msb_true accepted
    change 63 - scale.toNat < 32
    omega⟩

def doubleFraction (scale : BitVec 6) : Fin IntSize.doubleword.bits :=
  ⟨63 - scale.toNat, by change 63 - scale.toNat < 64; omega⟩

theorem fracNat (scale : BitVec 6) :
    Sail.Int.toNatChecked (64 -i (BitVec.toNat scale)) = (63 - scale.toNat) + 1 := by
  change Sail.Int.toNatChecked ((64 : Int) - (scale.toNat : Int)) = _
  have bound : scale.toNat < 64 := scale.isLt
  rw [Sail.Int.toNatChecked_of_nonneg _ (by omega)]
  omega

end FixedImmediate

def format (size : IntSize) : Format :=
  match size with
  | .word => .single
  | .doubleword => .double

def lowerBound (size : IntSize) (unsigned : Bool) : Int :=
  FpFixedPointValue.lowerBound (format size) unsigned

def upperBound (size : IntSize) (unsigned : Bool) : Int :=
  FpFixedPointValue.upperBound (format size) unsigned

def saturate (size : IntSize) (unsigned : Bool) (i : Int) : BitVec size.bits × Bool :=
  match size with
  | .word => FpFixedPointValue.saturate .single unsigned i
  | .doubleword => FpFixedPointValue.saturate .double unsigned i

abbrev saturationSites := FpFixedPointValue.saturationSites

theorem saturate_run [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    (size : IntSize) (unsigned : Bool) (i : Int) (s : State) :
    SatQ i size.bits unsigned s = .ok (saturate size unsigned i)
      (BtiStep.bumpsState (saturationSites unsigned) s) := by
  cases size
  · exact FpFixedPointValue.saturate_run .single unsigned i s
  · exact FpFixedPointValue.saturate_run .double unsigned i s

def writeback (size : IntSize) (d : BitVec 5) (v : BitVec size.bits) : Prog :=
  GprResult.prog [] d (fun _ => Sail.BitVec.zeroExtend v 64)

abbrev Fraction (size : IntSize) := Fin size.bits

def fracBits {size : IntSize} (fraction : Fraction size) : Nat := fraction.val + 1

section
variable {real : Type} [SailReal real] [SailReal.Laws real]

noncomputable def executeWithRounding (fmt : Format) (size : IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (mode : Rounding) : SailM Unit :=
  execute_aarch64_instrs_float_convert_int (real := real) d.toNat fmt.bits size.bits n.val
    .FPConvOp_CVT_FtoI 0 mode.model unsigned

noncomputable def executeScaled (fmt : Format) (size : IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (fraction : Fraction size) : SailM Unit :=
  execute_aarch64_instrs_float_convert_fix (real := real) d.toNat fmt.bits (fracBits fraction)
    size.bits n.val .FPConvOp_CVT_FtoI .FPRounding_ZERO unsigned

noncomputable def execute (fmt : Format) (size : IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) : SailM Unit :=
  execute_aarch64_instrs_float_convert_int (real := real) d.toNat fmt.bits size.bits n.val
    .FPConvOp_CVT_FtoI 0 .FPRounding_ZERO unsigned

noncomputable def convertAt (fmt : Format) (size : IntSize) (unsigned : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) (mode : Rounding) (fraction : Nat) :
    Effects (BitVec size.bits) :=
  match size with
  | .word => floatToIntegerScaled (real := real) fmt .single fraction mode unsigned op fpcr
  | .doubleword => floatToIntegerScaled (real := real) fmt .double fraction mode unsigned op fpcr

private theorem convertAt_sail [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    (fmt : Format) (size : IntSize) (unsigned : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) (mode : Rounding) (fraction : Nat) :
    (convertAt (real := real) fmt size unsigned op fpcr mode fraction).sail =
      FPToFixed (real := real) op (fraction : Int) unsigned fpcr mode.model size.bits := by
  cases size <;> exact floatToIntegerScaled_sail _ _ fraction mode _ _ _

noncomputable def floatToIntegerWithRounding (fmt : Format) (size : IntSize) (unsigned : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) (mode : Rounding) : Effects (BitVec size.bits) :=
  convertAt (real := real) fmt size unsigned op fpcr mode 0

theorem floatToIntegerWithRounding_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    (fmt : Format) (size : IntSize) (unsigned : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) (mode : Rounding) :
    (floatToIntegerWithRounding (real := real) fmt size unsigned op fpcr mode).sail =
      FPToFixed (real := real) op 0 unsigned fpcr mode.model size.bits :=
  convertAt_sail fmt size unsigned op fpcr mode 0

private theorem writeback_run
    [hGpr : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (size : IntSize) (d : BitVec 5) (v : BitVec size.bits) (s : State) :
    (writeback size d v).run s = X_set d.toNat size.bits v s := by
  rw [writeback, hGpr.run]
  cases size
  · rw [hGprRegs.x_write32_total_spec _ _ _ d.isLt]
    by_cases hd : d.toNat = 31 <;>
      simp only [Forms.AddSubShift.writeX64, hd, ↓reduceIte,
        BtiStep.bumpsState, List.foldl_nil] <;> rfl
  · rw [hGprRegs.x_write64_total_spec _ _ _ d.isLt]
    by_cases hd : d.toNat = 31 <;>
      simp only [Forms.AddSubShift.writeX64, hd, ↓reduceIte, BtiStep.bumpsState, List.foldl_nil,
        Sail.BitVec.zeroExtend, BitVec.setWidth_eq] <;> rfl

noncomputable def transfer (fmt : Format) (size : IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (fpcr : BitVec 64) (mode : Rounding) (first last fraction : Nat) : Prog :=
  BtiStep.bumps [first, last] (.peek (SimdReg.readV n fmt.bits) fun source =>
    (convertAt (real := real) fmt size unsigned source fpcr mode fraction).lower
      (writeback size d))

private noncomputable def transferModel (fmt : Format) (size : IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (fpcr : BitVec 64) (mode : Rounding) (first last fraction : Nat) :
    SailM Unit := do
  let _ ← occLabel first
  let _ ← occLabel last
  let source ← V_read n.val fmt.bits
  let value ← FPToFixed (real := real) source (fraction : Int) unsigned fpcr mode.model size.bits
  X_set d.toNat size.bits value

private theorem transfer_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hGpr : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (fmt : Format) (size : IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (fpcr : BitVec 64) (mode : Rounding) (first last fraction : Nat)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (transfer (real := real) fmt size d n unsigned fpcr mode first last fraction).run s =
      transferModel (real := real) fmt size d n unsigned fpcr mode first last fraction s := by
  let t := BtiStep.bumpsState [first, last] s
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [bumpsState_regs]
  have expansion : BtiStep.bumpsState [first, last] s = bumpState last (bumpState first s) := rfl
  unfold transfer transferModel
  rw [bumps_run]
  simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    occLabel_run, ← expansion,
    readV_run n fmt.bits fmt.legal t]
  rw [Effects.lower_run _ _ _ cfgT, convertAt_sail]
  have read := readV_run n fmt.bits fmt.legal t
  dsimp only [t] at read
  simp only [read]
  dsimp only [t]
  cases verdict : FPToFixed (real := real) (SimdReg.readV n fmt.bits t.regs)
      (fraction : Int) unsigned fpcr mode.model size.bits t <;>
    dsimp only [t] at verdict <;>
    simp only [EStateM.bind, verdict, writeback_run]

noncomputable def programCore (fmt : Format) (size : IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (mode : Rounding) (first last fraction : Nat) : Prog :=
  checkFpen (.peek fpcrAt fun fpcr =>
    askMerging (fun _ => fpcr) (fun _ =>
      transfer (real := real) fmt size d n unsigned fpcr mode first last fraction))

noncomputable def programWithRounding (fmt : Format) (size : IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (mode : Rounding) : Prog :=
  programCore (real := real) fmt size d n unsigned mode 4196 4197 0

noncomputable def programScaled (fmt : Format) (size : IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (fraction : Fraction size) : Prog :=
  programCore (real := real) fmt size d n unsigned .towardZero 4244 4245 (fracBits fraction)

theorem executeWithRounding_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hGpr : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (fmt : Format) (size : IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (mode : Rounding)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    executeWithRounding (real := real) fmt size d n unsigned mode s =
      (programWithRounding (real := real) fmt size d n unsigned mode).run s := by
  rw [programWithRounding, programCore,
    ← hSA.checkFpen_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  unfold executeWithRounding execute_aarch64_instrs_float_convert_int CheckFPEnabled64
  simp only [show (FPConvOp.FPConvOp_CVT_FtoI == .FPConvOp_CVT_FtoI_JS) = false from rfl,
    show (FPConvOp.FPConvOp_CVT_FtoI == .FPConvOp_CVT_ItoF) = false from rfl,
    Bool.false_eq_true, Bool.false_and, ↓reduceIte, map_eq_pure_bind, bind_assoc,
    pure_bind, Sail.BitVec.castWidth_eq, bind_pure]
  cases h : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok v t =>
    cases v
    have same := hSA.checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 h
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    simp only [Bind.bind, EStateM.bind, h, fpcr_read_run, merging_run _ t cfgT,
      Prog.run, get, getThe, MonadStateOf.get, EStateM.get, askMerging_run]
    let mid := BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t
    have cfgM : ReadyBtiStep.ExecutionConfig mid.regs := by rwa [bumpsState_regs]
    rw [transfer_run _ _ _ _ _ _ mode 4196 4197 0 mid cfgM]
    unfold transferModel
    have ftoi : (FPConvOp.FPConvOp_CVT_FtoI == .FPConvOp_CVT_ItoF) = false := rfl
    have width : ((((fmt.bits : Int) == 16) || ((fmt.bits : Int) == 32)) ||
        ((fmt.bits : Int) == 64)) = true := by cases fmt <;> rfl
    have intWidth : (((size.bits == 16) || (size.bits == 32)) || (size.bits == 64)) = true := by
      cases size <;> rfl
    have natWidth : Sail.Int.toNatChecked (fmt.bits : Int) = fmt.bits := by simp
    simp only [Bind.bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, ftoi,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, natWidth, width, intWidth, Bool.true_and,
      ArmFull.assert, PreSail.assert]
    rfl

theorem executeScaled_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hGpr : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (fmt : Format) (size : IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (fraction : Fraction size)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    executeScaled (real := real) fmt size d n unsigned fraction s =
      (programScaled (real := real) fmt size d n unsigned fraction).run s := by
  rw [programScaled, programCore,
    ← hSA.checkFpen_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  unfold executeScaled execute_aarch64_instrs_float_convert_fix CheckFPEnabled64
  simp only [show (FPConvOp.FPConvOp_CVT_FtoI == .FPConvOp_CVT_FtoI_JS) = false from rfl,
    show (FPConvOp.FPConvOp_CVT_FtoI == .FPConvOp_CVT_ItoF) = false from rfl,
    Bool.false_eq_true, Bool.false_and, ↓reduceIte, map_eq_pure_bind, bind_assoc,
    pure_bind, Sail.BitVec.castWidth_eq, bind_pure]
  cases h : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok v t =>
    cases v
    have same := hSA.checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 h
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    simp only [Bind.bind, EStateM.bind, h, fpcr_read_run, merging_run _ t cfgT,
      Prog.run, get, getThe, MonadStateOf.get, EStateM.get, askMerging_run]
    let mid := BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t
    have cfgM : ReadyBtiStep.ExecutionConfig mid.regs := by rwa [bumpsState_regs]
    rw [transfer_run _ _ _ _ _ _ .towardZero 4244 4245 (fracBits fraction) mid cfgM]
    unfold transferModel
    have ftoi : (FPConvOp.FPConvOp_CVT_FtoI == .FPConvOp_CVT_ItoF) = false := rfl
    have width : ((((fmt.bits : Int) == 16) || ((fmt.bits : Int) == 32)) ||
        ((fmt.bits : Int) == 64)) = true := by cases fmt <;> rfl
    have intWidth : (((size.bits == 16) || (size.bits == 32)) || (size.bits == 64)) = true := by
      cases size <;> rfl
    have natWidth : Sail.Int.toNatChecked (fmt.bits : Int) = fmt.bits := by simp
    simp only [Bind.bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, ftoi,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, natWidth, width, intWidth, Bool.true_and,
      ArmFull.assert, PreSail.assert]
    rfl

noncomputable def floatToInteger (fmt : Format) (size : IntSize) (unsigned : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) : Effects (BitVec size.bits) :=
  floatToIntegerWithRounding (real := real) fmt size unsigned op fpcr .towardZero

theorem floatToInteger_sail [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    (fmt : Format) (size : IntSize) (unsigned : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) :
    (floatToInteger (real := real) fmt size unsigned op fpcr).sail =
      FPToFixed (real := real) op 0 unsigned fpcr .FPRounding_ZERO size.bits :=
  floatToIntegerWithRounding_sail fmt size unsigned op fpcr .towardZero

noncomputable def program (fmt : Format) (size : IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) : Prog :=
  programWithRounding (real := real) fmt size d n unsigned .towardZero

theorem execute_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hGpr : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
    [hGprRegs : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
    (fmt : Format) (size : IntSize) (d : BitVec 5) (n : Fin 32) (unsigned : Bool)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute (real := real) fmt size d n unsigned s =
      (program (real := real) fmt size d n unsigned).run s :=
  executeWithRounding_run fmt size d n unsigned .towardZero s cfg

end
end IsaWitness.ModelIface.Decode.FormsStep.FpToIntValue
