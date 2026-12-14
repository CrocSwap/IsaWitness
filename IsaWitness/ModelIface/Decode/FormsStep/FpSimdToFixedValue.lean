/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpFixedPointValue

/-!
# Exact FP-to-fixed SIMD lane order and FP exception semantics (`FormsStep`, D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg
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
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpSimdToFixedValue
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]

inductive Geometry : Format → Nat → Type where
  | scalar (fmt : Format) : Geometry fmt fmt.bits
  | vectorHalf (wide : Bool) : Geometry .half (dataSize wide)
  | vectorSingle (wide : Bool) : Geometry .single (dataSize wide)
  | vectorDouble : Geometry .double 128

def Geometry.lanes {fmt : Format} {w : Nat} : Geometry fmt w → Nat
  | .scalar _ => 1
  | .vectorHalf wide => if wide then 8 else 4
  | .vectorSingle wide => if wide then 4 else 2
  | .vectorDouble => 2

variable {real : Type} [SailReal real] [SailReal.Laws real]

def model (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd
    (real := real) d.val w g.lanes fmt.bits n.val mode.model unsigned

def bulkModel (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    (real := real) d.val w g.lanes fmt.bits n.val mode.model unsigned

abbrev Fraction (fmt : Format) := Fin fmt.bits

def fracBits {fmt : Format} (fraction : Fraction fmt) : Nat := fraction.val + 1

def scaledModel (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_shift_conv_float_sisd
    (real := real) d.val w g.lanes fmt.bits (fracBits fraction : Int) n.val .FPRounding_ZERO
      unsigned


theorem Geometry.covers {fmt : Format} {w : Nat} (g : Geometry fmt w) : g.lanes * fmt.bits = w := by
  cases g
  case scalar => exact Nat.one_mul _
  case vectorHalf wide => cases wide <;> rfl
  case vectorSingle wide => cases wide <;> rfl
  case vectorDouble => rfl

theorem Geometry.legal {fmt : Format} {w : Nat} (g : Geometry fmt w) : SimdReg.Width w := by
  cases g
  · exact Format.legal _
  · exact dataSize_legal _
  · exact dataSize_legal _
  · exact dataSize_legal true

theorem Geometry.fits {fmt : Format} {w : Nat} (g : Geometry fmt w) : w ≤ 128 := by
  cases g
  case scalar => cases ‹Format› <;> decide
  case vectorHalf wide => cases wide <;> decide
  case vectorSingle wide => cases wide <;> decide
  case vectorDouble => decide

private theorem inputBound {fmt : Format} {w : Nat} (g : Geometry fmt w) (i : Nat) (inside : i <
  g.lanes) :
    (i + 1) * fmt.bits ≤ w := by
  rw [← g.covers]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt inside)

variable {real : Type} [SailReal real] [SailReal.Laws real]

private abbrev Carry (fmt : Format) := BitVec fmt.bits × BitVec 128

private def stepModel (fmt : Format) {w : Nat} (fraction : Nat) (mode : FpFixedPointValue.Rounding)
    (unsigned : Bool) (fpcr : BitVec 64) (operand : BitVec w) (i : Int) (prior : Carry fmt) :
    SailM (Carry fmt) := do
  let source ← Elem_read operand i fmt.bits
  let value ← FPToFixed (real := real) source (fraction : Int) unsigned fpcr mode.model fmt.bits
  let result ← Elem_set prior.2 i fmt.bits value
  pure (source, result)

def stepProg (fmt : Format) {w : Nat} (fraction : Nat) (mode : FpFixedPointValue.Rounding)
    (unsigned : Bool) (fpcr : BitVec 64) (operand : BitVec w) (i : Nat)
    (result : BitVec 128) (next : BitVec 128 → Prog) : Prog :=
  (FpFixedPointValue.floatToIntegerScaled (real := real) fmt fmt fraction mode unsigned (element
    operand i fmt.bits) fpcr).lower
    (fun v => next (insert result i fmt.bits v))

private theorem step_run (fmt : Format) {w : Nat} (g : Geometry fmt w) (fraction : Nat) (mode :
  FpFixedPointValue.Rounding)
    (unsigned : Bool) (fpcr : BitVec 64) (operand : BitVec w) (i : Nat) (inside : i < g.lanes)
    (a : Carry fmt) (m : Carry fmt → SailM Unit) (k : BitVec 128 → Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (next : ∀ v t, ReadyBtiStep.ExecutionConfig t.regs → m v t = (k v.2).run t) :
    EStateM.bind (stepModel (real := real) fmt fraction mode unsigned fpcr operand i a) m s =
      (stepProg (real := real) fmt fraction mode unsigned fpcr operand i a.2 k).run s := by
  have fit := inputBound g i inside
  have read := element_run operand i fmt.bits fit s
  let op := element operand i fmt.bits
  let computation := FpFixedPointValue.floatToIntegerScaled (real := real) fmt fmt fraction mode
    unsigned op fpcr
  unfold stepProg
  change EStateM.bind (stepModel (real := real) fmt fraction mode unsigned fpcr operand i a) m s =
    (computation.lower (fun v => k (insert a.2 i fmt.bits v))).run s
  rw [Effects.lower_run _ _ _ cfg]
  have calcEq := FpFixedPointValue.floatToIntegerScaled_sail (real := real) fmt fmt fraction mode
    unsigned op fpcr
  change computation.sail = FPToFixed (real := real) op (fraction : Int) unsigned fpcr mode.model
    fmt.bits at calcEq
  rw [calcEq]
  simp only [stepModel, bind, EStateM.bind, read]
  simp only [show element operand i fmt.bits = op from rfl]
  cases done : FPToFixed (real := real) op (fraction : Int) unsigned fpcr mode.model fmt.bits s with
  | error e t => simp only [done, EStateM.bind]
  | ok v t =>
    have nextCfg := Effects.ready_of_sail_ok computation s cfg v t (by rw [calcEq]; exact done)
    have set := insert_run a.2 i fmt.bits v (Nat.le_trans fit g.fits) t
    simp only [done, EStateM.bind, set, Pure.pure, EStateM.pure]
    exact next (op, insert a.2 i fmt.bits v) t nextCfg

private def conversionLoop (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (fpcr : BitVec 64)
      (input : BitVec w)
    (init : Carry fmt) : SailM (Carry fmt) :=
  RangeTransfer.model g.lanes (fun i a => stepModel (real := real) fmt fraction mode unsigned fpcr
    input i a) init

def laneProgram (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (fpcr : BitVec 64)
      (input : BitVec w)
    (dst : Fin 32) (initial : BitVec 128) : Prog :=
  RangeTransfer.program g.lanes (fun i a next => stepProg (real := real) fmt fraction mode unsigned
    fpcr input i a next)
    initial (fun final => SimdReg.writeV dst (fun _ => final))

private theorem conversion_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (fpcr : BitVec 64)
      (operand : BitVec w)
    (d : Fin 32) (seed : Carry fmt) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    EStateM.bind (conversionLoop (real := real) fmt g fraction mode unsigned fpcr operand seed)
      (fun result => V_set d.val 128 result.2) s =
    (laneProgram (real := real) fmt g fraction mode unsigned fpcr operand d seed.2).run s := by
  apply hRT.model_run g.lanes _ Prod.snd _ (fun _ t => ReadyBtiStep.ExecutionConfig t.regs)
  · exact step_run (real := real) fmt g fraction mode unsigned fpcr operand
  · exact cfg
  · intro a t ready
    exact hVS.writeV_run d (dataSize_legal true) (fun _ => a.2) t ready

private def frozenLoop {real : Type} [SailReal real] {datasize : Nat}
    (elements : Int) (esize fraction : Nat) (rounding : FPRounding) (is_unsigned : Bool) (fpcr :
      BitVec 64)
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
              ((Sail.BitVec.castWidth ) <$> (FPToFixed element (fraction : Int) is_unsigned fpcr
                rounding esize)) ) :
              SailM (BitVec esize) )
            let w__4 ← (( do
              ((Sail.BitVec.castWidth ) <$> (Elem_set result e esize (Sail.BitVec.castWidth w__3)))
                )
              : SailM (BitVec 128) )
            let result := (w__4 : (BitVec 128))
            (pure ((element, result)))
        (pure loop_vars)) ) : SailM ((BitVec esize) × (BitVec 128)) )

omit [SailReal.Laws real] in
private theorem frozenLoop_eq (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (fpcr : BitVec 64)
      (operand : BitVec w)
    (init : Carry fmt) :
    frozenLoop (real := real) g.lanes fmt.bits fraction mode.model unsigned fpcr operand init.1
      init.2 =
      conversionLoop (real := real) fmt g fraction mode unsigned fpcr operand init := by
  obtain ⟨v, result⟩ := init
  cases fmt <;>
    simp only [frozenLoop, conversionLoop, RangeTransfer.model, stepModel, RangeFold.bounds,
      Format.bits, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq]
        <;> rfl

private def loopModel (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (fpcr : BitVec 64)
      (input : BitVec w)
    (dst : Fin 32) (initial : Carry fmt) : SailM Unit := do
  let final ← frozenLoop (real := real) g.lanes fmt.bits fraction mode.model unsigned fpcr input
    initial.1 initial.2
  V_set dst.val 128 final.2

private theorem loopModel_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (fpcr : BitVec 64)
      (input : BitVec w)
    (dst : Fin 32) (initial : Carry fmt) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    loopModel (real := real) fmt g fraction mode unsigned fpcr input dst initial s =
      (laneProgram (real := real) fmt g fraction mode unsigned fpcr input dst initial.2).run s := by
  unfold loopModel
  rw [frozenLoop_eq fmt g fraction mode unsigned fpcr input initial]
  exact conversion_run fmt g fraction mode unsigned fpcr input dst initial s cfg

def resultProg (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (fpcr : BitVec 64)
      (input : BitVec w)
    (dst : Fin 32) (merge : Bool) : Prog :=
  if merge then .peek (readV dst 128) (laneProgram (real := real) fmt g fraction mode unsigned fpcr
    input dst)
  else laneProgram (real := real) fmt g fraction mode unsigned fpcr input dst 0#128

private def resultModel (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (fpcr : BitVec 64)
      (input : BitVec w)
    (dst : Fin 32) (element : BitVec fmt.bits) (merge : Bool) : SailM Unit := do
  let seed ← (if merge then V_read dst.val 128 else pure (Zeros (n := 128)) : SailM (BitVec 128))
  loopModel (real := real) fmt g fraction mode unsigned fpcr input dst (element, seed)

private theorem result_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (fpcr : BitVec 64)
      (input : BitVec w)
    (dst : Fin 32) (element : BitVec fmt.bits) (merge : Bool)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    resultModel (real := real) fmt g fraction mode unsigned fpcr input dst element merge s =
      (resultProg (real := real) fmt g fraction mode unsigned fpcr input dst merge).run s := by
  cases merge <;>
    simp only [resultModel, resultProg, Bool.false_eq_true, ↓reduceIte, pure_bind, Prog.run, bind,
      EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      Bind.bind, EStateM.bind, readV_run dst 128 (dataSize_legal true), Zeros] <;>
    exact loopModel_run fmt g fraction mode unsigned fpcr input dst _ s cfg

def mergeProg (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (fpcr : BitVec 64)
      (input : BitVec w)
    (dst : Fin 32) : Prog :=
  if ((g.lanes : Int) == 1) then askMerging (fun _ => fpcr)
    (resultProg (real := real) fmt g fraction mode unsigned fpcr input dst)
  else resultProg (real := real) fmt g fraction mode unsigned fpcr input dst false

private def mergeModel (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (fpcr : BitVec 64)
      (input : BitVec w)
    (dst : Fin 32) (element : BitVec fmt.bits) : SailM Unit := do
  let merge ← (if ((g.lanes : Int) == 1) then IsMerging fpcr else pure false : SailM Bool)
  resultModel (real := real) fmt g fraction mode unsigned fpcr input dst element merge

private theorem merge_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (fpcr : BitVec 64)
      (input : BitVec w)
    (dst : Fin 32) (element : BitVec fmt.bits) (s : State) (cfg : ReadyBtiStep.ExecutionConfig
      s.regs) :
    mergeModel (real := real) fmt g fraction mode unsigned fpcr input dst element s =
      (mergeProg (real := real) fmt g fraction mode unsigned fpcr input dst).run s := by
  unfold mergeModel mergeProg
  split
  · rename_i one
    simp only [one, ↓reduceIte, Bind.bind, EStateM.bind, merging_run fpcr s cfg, askMerging_run]
    let t := BtiStep.bumpsState (mergePlan fpcr s.regs).2 s
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rw [bumpsState_regs]; exact cfg
    exact result_run fmt g fraction mode unsigned fpcr input dst element _ t cfgT
  · rename_i many
    simp only [many, ite_false, pure_bind]
    exact result_run fmt g fraction mode unsigned fpcr input dst element false s cfg

def programAt (site : Nat) (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (d n : Fin 32) : Prog :=
  checkAdvSimd (.peek (readV n w) (fun operand => .bump site
    (.peek fpcrAt (fun fpcr => mergeProg (real := real) fmt g fraction mode unsigned fpcr operand
      d))))

private def phases (site : Nat) (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (d n : Fin 32) : SailM
      Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let operand ← Sail.BitVec.castWidth (m := w) <$> V_read n.val w
  let element ← Sail.BitVec.castWidth (m := fmt.bits) <$> undefined_bitvector_at (← occLabel site)
    (Sail.Int.toNatChecked (fmt.bits : Int))
  let fpcr ← FPCR_read ()
  mergeModel (real := real) fmt g fraction mode unsigned fpcr operand d element

omit [SailReal.Laws real] in
private theorem model_phases (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (d n : Fin 32) :
    model (real := real) fmt g mode unsigned d n =
      phases (real := real) 4195 fmt g 0 mode unsigned d n := rfl

private theorem phases_run (site : Nat) (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Nat) (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (d n : Fin 32) (s :
      State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    phases (real := real) site fmt g fraction mode unsigned d n s = (programAt (real := real) site
      fmt g fraction mode unsigned d n).run s := by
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
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, fpcr_read_run,
      Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, Prog.run, bind,
        EStateM.bind, occLabel_run]
    exact merge_run fmt g fraction mode unsigned _ _ d _ out cfgOut

omit [SailReal.Laws real] in

def program (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (d n : Fin 32) : Prog :=
  programAt (real := real) 4195 fmt g 0 mode unsigned d n

def bulkProgram (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (d n : Fin 32) : Prog :=
  programAt (real := real) 4242 fmt g 0 mode unsigned d n

omit [SailReal.Laws real] in
private theorem bulkPhases (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (d n : Fin 32) :
    bulkModel (real := real) fmt g mode unsigned d n =
      phases (real := real) 4242 fmt g 0 mode unsigned d n := rfl

theorem model_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (d n : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    model (real := real) fmt g mode unsigned d n s = (program (real := real) fmt g mode unsigned d
      n).run s := by
  rw [model_phases]
  exact phases_run 4195 fmt g 0 mode unsigned d n s cfg

theorem bulkModel_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (mode : FpFixedPointValue.Rounding) (unsigned : Bool) (d n : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    bulkModel (real := real) fmt g mode unsigned d n s = (bulkProgram (real := real) fmt g mode
      unsigned d n).run s := by
  rw [bulkPhases]
  exact phases_run 4242 fmt g 0 mode unsigned d n s cfg

omit [SailReal.Laws real] in

def scaledProgram (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (d n : Fin 32) : Prog :=
  programAt (real := real) 4258 fmt g (fracBits fraction) .towardZero unsigned d n

omit [SailReal.Laws real] in
private theorem scaledPhases (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (d n : Fin 32) :
    scaledModel (real := real) fmt g fraction unsigned d n =
      phases (real := real) 4258 fmt g (fracBits fraction) .towardZero unsigned d n := rfl

theorem scaledModel_run (fmt : Format) {w : Nat} (g : Geometry fmt w)
    (fraction : Fraction fmt) (unsigned : Bool) (d n : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    scaledModel (real := real) fmt g fraction unsigned d n s =
      (scaledProgram (real := real) fmt g fraction unsigned d n).run s := by
  rw [scaledPhases]
  exact phases_run 4258 fmt g (fracBits fraction) .towardZero unsigned d n s cfg

end IsaWitness.ModelIface.Decode.FormsStep.FpSimdToFixedValue
