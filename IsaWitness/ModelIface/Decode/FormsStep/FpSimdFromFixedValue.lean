/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpSimdToFixedValue
public import IsaWitness.ModelIface.Decode.FormsStep.FpConvertValue

/-!
# SIMD Int/Fixed-to-FP execution model for `ModelIface.Decode.FormsStep` (D963)

Verbatim port of v10 `Std/Forms/ScalarFP/SimdFromFixed`.
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpEffects
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpack
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntN
open IsaWitness.ModelIface.Decode.FormsStep.FpToIntValue (IntSize)
open IsaWitness.ModelIface.Decode.FormsStep.FpSimdToFixedValue (Geometry)
open IsaWitness.ModelIface.Decode.FormsStep.FpConvertValue
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpSimdFromFixedValue

def halfWord (unsigned : Bool) (op : BitVec 16) : BitVec 32 :=
  if unsigned then op.zeroExtend 32 else op.signExtend 32

def size (fmt : Format) : IntSize :=
  match fmt with
  | .half | .single => .word
  | .double => .doubleword

def widened (fmt : Format) (unsigned : Bool) (op : BitVec fmt.bits) : BitVec (size fmt).bits :=
  match fmt with
  | .half => halfWord unsigned op
  | .single => op
  | .double => op

abbrev Fraction (fmt : Format) := Fin (fmt.bits + 1)

def zeroFraction (fmt : Format) : Fraction fmt := ⟨0, Nat.zero_lt_succ _⟩

def widenedFraction (fmt : Format) (frac : Fraction fmt) : FpConvertValue.Fraction (size fmt) :=
  ⟨frac.val, by
    have bound : fmt.bits ≤ (size fmt).bits := by cases fmt <;> decide
    exact Nat.lt_of_lt_of_le frac.isLt (Nat.succ_le_succ bound)⟩

private theorem halfWord_int (unsigned : Bool) (op : BitVec 16) :
    asl_Int (halfWord unsigned op) unsigned = asl_Int op unsigned := by
  have unsignedEq : (op.zeroExtend 32).toNat = op.toNat := by
    simpa only [BitVec.zeroExtend] using
      (BitVec.toNat_setWidth_of_le (b := op) (by decide : 16 ≤ 32))
  have signedEq : (op.signExtend 32).toInt = op.toInt :=
    BitVec.toInt_signExtend_of_le (by decide : 16 ≤ 32)
  cases unsigned <;>
    simp (config := { decide := true }) only [halfWord, asl_Int, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, Sail.BitVec.length, ArmFull.assert, PreSail.assert, bind_assoc, pure_bind,
      bind_pure, unsignedEq, signedEq] <;> rfl

private theorem halfWord_sail {real : Type} [SailReal real] (op : BitVec 16)
    (fraction : Int) (unsigned : Bool) (fpcr : BitVec 64) (rnd : FPRounding) :
    FixedToFP (real := real) (halfWord unsigned op) fraction unsigned fpcr rnd 16 =
      FixedToFP (real := real) op fraction unsigned fpcr rnd 16 := by
  unfold FixedToFP
  simp (config := { decide := true }) only [Sail.BitVec.length, halfWord_int, ArmFull.assert,
    PreSail.assert, Bool.true_eq, ↓reduceIte, bind_assoc, pure_bind, bind_pure]

section
variable {real : Type} [SailReal real] [SailReal.Laws real]
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]

noncomputable def model (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (d n : Fin 32) (rnd : FPRounding) : SailM Unit :=
  execute_aarch64_instrs_vector_shift_conv_int_sisd
    (real := real) d.val w g.lanes fmt.bits (fraction.val : Int) n.val rnd unsigned

noncomputable def unscaledModel (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (unsigned : Bool) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd
    (real := real) d.val w g.lanes fmt.bits n.val unsigned

noncomputable def compute (fmt : Format) (unsigned : Bool) (frac : Fraction fmt)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) : Effects (BitVec fmt.bits) :=
  integerToFloatAt (real := real) fmt (size fmt) unsigned (widened fmt unsigned op)
    fpcr (widenedFraction fmt frac)

theorem compute_sail (fmt : Format) (unsigned : Bool) (frac : Fraction fmt)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) :
    (compute (real := real) fmt unsigned frac op fpcr).sail =
      FixedToFP (real := real) op (frac.val : Int) unsigned fpcr (rounding fpcr) fmt.bits := by
  rw [compute, integerToFloatAt_sail]
  cases fmt
  · exact halfWord_sail op (frac.val : Int) unsigned fpcr (rounding fpcr)
  · rfl
  · rfl

private theorem inputBound {fmt : Format} {w : Nat} (g : Geometry fmt w) (i : Nat)
    (inside : i < g.lanes) : (i + 1) * fmt.bits ≤ w := by
  rw [← g.covers]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt inside)

private abbrev Carry (fmt : Format) := BitVec fmt.bits × BitVec 128

private noncomputable def stepModel (fmt : Format) {w : Nat} (fraction : Fraction fmt)
    (unsigned : Bool) (fpcr : BitVec 64) (operand : BitVec w) (i : Int) (prior : Carry fmt) :
    SailM (Carry fmt) := do
  let source ← Elem_read operand i fmt.bits
  let value ← FixedToFP (real := real) source (fraction.val : Int) unsigned fpcr
    (rounding fpcr) fmt.bits
  let result ← Elem_set prior.2 i fmt.bits value
  pure (source, result)

noncomputable def stepProg (fmt : Format) {w : Nat} (fraction : Fraction fmt)
    (unsigned : Bool) (fpcr : BitVec 64) (operand : BitVec w) (i : Nat)
    (result : BitVec 128) (next : BitVec 128 → Prog) : Prog :=
  (compute (real := real) fmt unsigned fraction (element operand i fmt.bits) fpcr).lower
    (fun v => next (insert result i fmt.bits v))

private theorem step_run (fmt : Format) {w : Nat} (g : Geometry fmt w) (fraction : Fraction fmt)
    (unsigned : Bool) (fpcr : BitVec 64) (operand : BitVec w) (i : Nat) (inside : i < g.lanes)
    (a : Carry fmt) (m : Carry fmt → SailM Unit) (k : BitVec 128 → Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (next : ∀ v t, ReadyBtiStep.ExecutionConfig t.regs → m v t = (k v.2).run t) :
    EStateM.bind (stepModel (real := real) fmt fraction unsigned fpcr operand i a) m s =
      (stepProg (real := real) fmt fraction unsigned fpcr operand i a.2 k).run s := by
  have fit := inputBound g i inside
  have read := element_run operand i fmt.bits fit s
  let op := element operand i fmt.bits
  let computation := compute (real := real) fmt unsigned fraction op fpcr
  unfold stepProg
  change EStateM.bind (stepModel (real := real) fmt fraction unsigned fpcr operand i a) m s =
    (computation.lower (fun v => k (insert a.2 i fmt.bits v))).run s
  rw [Effects.lower_run _ _ _ cfg]
  have calcEq := compute_sail (real := real) fmt unsigned fraction op fpcr
  change computation.sail =
    FixedToFP (real := real) op (fraction.val : Int) unsigned fpcr (rounding fpcr) fmt.bits
    at calcEq
  rw [calcEq]
  simp only [stepModel, bind, EStateM.bind, read]
  simp only [show element operand i fmt.bits = op from rfl]
  cases done :
      FixedToFP (real := real) op (fraction.val : Int) unsigned fpcr (rounding fpcr) fmt.bits s
  with
  | error e t => simp only [done, EStateM.bind]
  | ok v t =>
    have nextCfg := Effects.ready_of_sail_ok computation s cfg v t (by rw [calcEq]; exact done)
    have set := insert_run a.2 i fmt.bits v (Nat.le_trans fit g.fits) t
    simp only [done, EStateM.bind, set, Pure.pure, EStateM.pure]
    exact next (op, insert a.2 i fmt.bits v) t nextCfg

private noncomputable def conversionLoop (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w)
    (init : Carry fmt) : SailM (Carry fmt) :=
  RangeTransfer.model g.lanes
    (fun i a => stepModel (real := real) fmt fraction unsigned fpcr input i a) init

noncomputable def laneProgram (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w)
    (dst : Fin 32) (initial : BitVec 128) : Prog :=
  RangeTransfer.program g.lanes
    (fun i a next => stepProg (real := real) fmt fraction unsigned fpcr input i a next)
    initial (fun final => SimdReg.writeV dst (fun _ => final))

private theorem conversion_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (fpcr : BitVec 64) (operand : BitVec w)
    (d : Fin 32) (seed : Carry fmt) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    EStateM.bind (conversionLoop (real := real) fmt g fraction unsigned fpcr operand seed)
      (fun result => V_set d.val 128 result.2) s =
    (laneProgram (real := real) fmt g fraction unsigned fpcr operand d seed.2).run s := by
  apply hRT.model_run g.lanes _ Prod.snd _ (fun _ t => ReadyBtiStep.ExecutionConfig t.regs)
  · exact step_run (real := real) fmt g fraction unsigned fpcr operand
  · exact cfg
  · intro a t ready
    exact hVS.writeV_run d (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ => a.2) t ready

private noncomputable def frozenLoop {datasize : Nat}
    (elements : Int) (esize : Nat) (fracbits : Int) (rnd : FPRounding)
    (is_unsigned : Bool) (fpcr : BitVec 64)
    (operand : BitVec datasize) (element : BitVec esize) (result : BitVec 128) :
    SailM (BitVec esize × BitVec 128) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element, result) := loop_vars
        loop_vars ← do
          let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) : SailM
            (BitVec esize) )
          let element := (w__2 : (BitVec esize))
          let w__3 ← (( do
            ((Sail.BitVec.castWidth ) <$> (FixedToFP element fracbits is_unsigned fpcr rnd
              esize)) ) : SailM (BitVec esize) )
          let w__4 ← (( do
            ((Sail.BitVec.castWidth ) <$> (Elem_set result e esize (Sail.BitVec.castWidth w__3))) )
            : SailM (BitVec 128) )
          let result := (w__4 : (BitVec 128))
          (pure ((element, result)))
      (pure loop_vars)) ) : SailM ((BitVec esize) × (BitVec 128)) )

omit [SailReal.Laws real] in
private theorem frozenLoop_eq (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (fpcr : BitVec 64) (operand : BitVec w)
    (init : Carry fmt) :
    frozenLoop (real := real) g.lanes fmt.bits (fraction.val : Int) (rounding fpcr)
      unsigned fpcr operand init.1 init.2 =
      conversionLoop (real := real) fmt g fraction unsigned fpcr operand init := by
  obtain ⟨v, result⟩ := init
  cases fmt <;>
    simp only [frozenLoop, conversionLoop, RangeTransfer.model, stepModel, RangeFold.bounds,
      Format.bits, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure,
      Sail.BitVec.castWidth_eq] <;> rfl

private noncomputable def loopModel (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w)
    (dst : Fin 32) (initial : Carry fmt) (rnd : FPRounding) : SailM Unit := do
  let final ← frozenLoop (real := real) g.lanes fmt.bits (fraction.val : Int) rnd
    unsigned fpcr input initial.1 initial.2
  V_set dst.val 128 final.2

private theorem loopModel_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w)
    (dst : Fin 32) (initial : Carry fmt) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    loopModel (real := real) fmt g fraction unsigned fpcr input dst initial (rounding fpcr) s =
      (laneProgram (real := real) fmt g fraction unsigned fpcr input dst initial.2).run s := by
  unfold loopModel
  rw [frozenLoop_eq fmt g fraction unsigned fpcr input initial]
  exact conversion_run fmt g fraction unsigned fpcr input dst initial s cfg

noncomputable def resultProg (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w)
    (dst : Fin 32) (merge : Bool) : Prog :=
  if merge then
    .peek (readV dst 128) (laneProgram (real := real) fmt g fraction unsigned fpcr input dst)
  else laneProgram (real := real) fmt g fraction unsigned fpcr input dst 0#128

private noncomputable def resultModel (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w)
    (dst : Fin 32) (element : BitVec fmt.bits) (merge : Bool) (rnd : FPRounding) : SailM Unit := do
  let seed ← (if merge then V_read dst.val 128 else pure (Zeros (n := 128)) : SailM (BitVec 128))
  loopModel (real := real) fmt g fraction unsigned fpcr input dst (element, seed) rnd

private theorem result_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w)
    (dst : Fin 32) (element : BitVec fmt.bits) (merge : Bool)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    resultModel (real := real) fmt g fraction unsigned fpcr input dst element merge
      (rounding fpcr) s =
      (resultProg (real := real) fmt g fraction unsigned fpcr input dst merge).run s := by
  cases merge <;>
    simp only [resultModel, resultProg, Bool.false_eq_true, ↓reduceIte, pure_bind, Prog.run,
      get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind,
      readV_run dst 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), Zeros] <;>
    exact loopModel_run fmt g fraction unsigned fpcr input dst _ s cfg

noncomputable def mergeProg (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w)
    (dst : Fin 32) : Prog :=
  if ((g.lanes : Int) == 1) then askMerging (fun _ => fpcr)
    (resultProg (real := real) fmt g fraction unsigned fpcr input dst)
  else resultProg (real := real) fmt g fraction unsigned fpcr input dst false

private noncomputable def mergeModel (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w)
    (dst : Fin 32) (element : BitVec fmt.bits) (rnd : FPRounding) : SailM Unit := do
  let merge ← (if ((g.lanes : Int) == 1) then IsMerging fpcr else pure false : SailM Bool)
  resultModel (real := real) fmt g fraction unsigned fpcr input dst element merge rnd

private theorem merge_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w)
    (dst : Fin 32) (element : BitVec fmt.bits) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    mergeModel (real := real) fmt g fraction unsigned fpcr input dst element (rounding fpcr) s =
      (mergeProg (real := real) fmt g fraction unsigned fpcr input dst).run s := by
  unfold mergeModel mergeProg
  split
  · rename_i one
    simp only [one, ↓reduceIte, Bind.bind, EStateM.bind, merging_run fpcr s cfg, askMerging_run]
    let t := BtiStep.bumpsState (mergePlan fpcr s.regs).2 s
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rw [bumpsState_regs]; exact cfg
    exact result_run fmt g fraction unsigned fpcr input dst element _ t cfgT
  · rename_i many
    simp only [many, ite_false, pure_bind]
    exact result_run fmt g fraction unsigned fpcr input dst element false s cfg

noncomputable def programAt (site : Nat) (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (d n : Fin 32) : Prog :=
  checkAdvSimd (.peek (readV n w) (fun operand => .bump site
    (.peek fpcrAt (fun fpcr => mergeProg (real := real) fmt g fraction unsigned fpcr operand d))))

private noncomputable def phases (site : Nat) (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (d n : Fin 32) (rnd : FPRounding) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let operand ← Sail.BitVec.castWidth (m := w) <$> V_read n.val w
  let element ← Sail.BitVec.castWidth (m := fmt.bits) <$>
    undefined_bitvector_at (← occLabel site) (Sail.Int.toNatChecked (fmt.bits : Int))
  let fpcr ← FPCR_read ()
  mergeModel (real := real) fmt g fraction unsigned fpcr operand d element rnd

omit [SailReal.Laws real] in
private theorem model_phases (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (d n : Fin 32) (rnd : FPRounding) :
    model (real := real) fmt g fraction unsigned d n rnd =
      phases (real := real) 4760 fmt g fraction unsigned d n rnd := rfl

private theorem phases_run (site : Nat) (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (d n : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    phases (real := real) site fmt g fraction unsigned d n (rounding (fpcrAt s.regs)) s =
      (programAt (real := real) site fmt g fraction unsigned d n).run s := by
  rw [programAt, ← hSA.checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err t => simp only [phases, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked]
  | ok u t =>
    have kept := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    let out := bumpState site t
    have after : out.regs = s.regs := kept
    have cfgOut : ReadyBtiStep.ExecutionConfig out.regs := by rwa [after]
    have cast : Sail.Int.toNatChecked (fmt.bits : Int) = fmt.bits := by cases fmt <;> rfl
    simp only [phases, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked,
      Functor.map, EStateM.map, readV_run n w g.legal, Sail.BitVec.castWidth_eq,
      cast, occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, fpcr_read_run, Prog.run]
    have sameFPCR : fpcrAt s.regs = fpcrAt out.regs := congrArg fpcrAt after.symm
    rw [sameFPCR]
    exact merge_run fmt g fraction unsigned (fpcrAt out.regs) (readV n w t.regs) d _ out cfgOut

noncomputable def program (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (d n : Fin 32) : Prog :=
  programAt (real := real) 4760 fmt g fraction unsigned d n

theorem model_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (d n : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    model (real := real) fmt g fraction unsigned d n (rounding (fpcrAt s.regs)) s =
      (program (real := real) fmt g fraction unsigned d n).run s := by
  rw [model_phases]
  exact phases_run 4760 fmt g fraction unsigned d n s cfg

noncomputable def unscaledResultProg (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w) (d : Fin 32) (merge : Bool) : Prog :=
  let runLanes seed :=
    Prog.bump 4761 (laneProgram (real := real) fmt g (zeroFraction fmt) unsigned fpcr input d seed)
  if merge then .peek (readV d 128) runLanes else runLanes 0#128

private noncomputable def unscaledResultModel (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w) (d : Fin 32) (merge : Bool) :
    SailM Unit := do
  let seed ← (if merge then V_read d.val 128 else pure (Zeros (n := 128)) : SailM (BitVec 128))
  let rnd ← FPRoundingMode fpcr
  let element ← Sail.BitVec.castWidth (m := fmt.bits) <$>
    undefined_bitvector_at (← occLabel 4761) (Sail.Int.toNatChecked (fmt.bits : Int))
  loopModel (real := real) fmt g (zeroFraction fmt) unsigned fpcr input d (element, seed) rnd

private theorem unscaledResult_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w) (d : Fin 32) (merge : Bool)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    unscaledResultModel (real := real) fmt g unsigned fpcr input d merge s =
      (unscaledResultProg (real := real) fmt g unsigned fpcr input d merge).run s := by
  let out := bumpState 4761 s
  have cfgOut : ReadyBtiStep.ExecutionConfig out.regs := cfg
  have cast : Sail.Int.toNatChecked (fmt.bits : Int) = fmt.bits := by cases fmt <;> rfl
  cases merge <;>
    simp only [unscaledResultModel, unscaledResultProg, Bool.false_eq_true, ↓reduceIte, Prog.run,
      readV_run d 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rounding_run, cast, Zeros,
      Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Bind.bind, EStateM.bind] <;>
    exact loopModel_run fmt g (zeroFraction fmt) unsigned fpcr input d _ out cfgOut

noncomputable def unscaledMergeProg (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w) (d : Fin 32) : Prog :=
  if ((g.lanes : Int) == 1) then
    askMerging (fun _ => fpcr) (unscaledResultProg (real := real) fmt g unsigned fpcr input d)
  else unscaledResultProg (real := real) fmt g unsigned fpcr input d false

private noncomputable def unscaledMergeModel (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w) (d : Fin 32) : SailM Unit := do
  let merge ← (if ((g.lanes : Int) == 1) then IsMerging fpcr else pure false : SailM Bool)
  unscaledResultModel (real := real) fmt g unsigned fpcr input d merge

private theorem unscaledMerge_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (unsigned : Bool) (fpcr : BitVec 64) (input : BitVec w) (d : Fin 32)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    unscaledMergeModel (real := real) fmt g unsigned fpcr input d s =
      (unscaledMergeProg (real := real) fmt g unsigned fpcr input d).run s := by
  unfold unscaledMergeModel unscaledMergeProg
  split
  · rename_i one
    simp only [one, ↓reduceIte, Bind.bind, EStateM.bind, merging_run fpcr s cfg, askMerging_run]
    let t := BtiStep.bumpsState (mergePlan fpcr s.regs).2 s
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rw [bumpsState_regs]; exact cfg
    exact unscaledResult_run fmt g unsigned fpcr input d _ t cfgT
  · rename_i many
    simp only [many, ite_false, pure_bind]
    exact unscaledResult_run fmt g unsigned fpcr input d false s cfg

noncomputable def unscaledProgram (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (unsigned : Bool) (d n : Fin 32) : Prog :=
  checkAdvSimd (.peek (readV n w) (fun input =>
    .peek fpcrAt (fun fpcr => unscaledMergeProg (real := real) fmt g unsigned fpcr input d)))

private noncomputable def unscaledPhases (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (unsigned : Bool) (d n : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let input ← Sail.BitVec.castWidth (m := w) <$> V_read n.val w
  let fpcr ← FPCR_read ()
  unscaledMergeModel (real := real) fmt g unsigned fpcr input d

omit [SailReal.Laws real] in
private theorem unscaledPhases_eq (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (unsigned : Bool) (d n : Fin 32) :
    unscaledModel (real := real) fmt g unsigned d n =
      unscaledPhases (real := real) fmt g unsigned d n := rfl

theorem unscaledModel_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (unsigned : Bool) (d n : Fin 32) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    unscaledModel (real := real) fmt g unsigned d n s =
      (unscaledProgram (real := real) fmt g unsigned d n).run s := by
  rw [unscaledPhases_eq, unscaledProgram,
    ← hSA.checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err t =>
    simp only [unscaledPhases, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked]
  | ok u t =>
    have kept := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [kept]
    simp only [unscaledPhases, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked,
      Functor.map, EStateM.map, readV_run n w g.legal, Sail.BitVec.castWidth_eq,
      fpcr_read_run, Prog.run, get, getThe, MonadStateOf.get, EStateM.get]
    exact unscaledMerge_run fmt g unsigned (fpcrAt t.regs) (readV n w t.regs) d t cfgT

end
end IsaWitness.ModelIface.Decode.FormsStep.FpSimdFromFixedValue
