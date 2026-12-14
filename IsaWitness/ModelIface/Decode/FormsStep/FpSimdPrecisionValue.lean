/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpPrecisionValue
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntN
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer

/-!
# SIMD FP precision conversion execution models for `ModelIface.Decode.FormsStep` (D963)

Verbatim port of v10 `VectorArithmetic/Parts`, `SimdWidenFPValue`, `SimdNarrowFPValue`,
and `SimdOddNarrowValue`.
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpEffects
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpack
open IsaWitness.ModelIface.Decode.FormsStep.FpPrecisionValue
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntN
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpSimdPrecisionValue

private theorem legal64 : SimdReg.Width 64 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
private theorem legal128 : SimdReg.Width 128 := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
private theorem legalDS (high : Bool) : SimdReg.Width (dataSize high) := by
  cases high
  · exact legal64
  · exact legal128

namespace Parts

def read (high : Bool) (n : Fin 32) (r : Regs) : BitVec 64 :=
  if high then Sail.BitVec.extractLsb (readV n 128 r) 127 64 else readV n 64 r

def write (high : Bool) (d : Fin 32) (value : BitVec 64) (r : Regs) : BitVec (dataSize high) :=
  match high with
  | false => value
  | true => value +++ readV d 64 r

theorem read_run (high : Bool) (n : Fin 32) (s : State) :
    Vpart_read n.val high.toNat 64 s = .ok (read high n s.regs) s := by
  have range : (((n.val : Int) ≥b 0) && ((n.val : Int) ≤b 31)) = true := by
    have hn := n.isLt
    simp <;> omega
  cases high <;>
    simp (config := { decide := true }) only [Vpart_read, read, ArmFull.assert, PreSail.assert,
      range, readV_run n 64 legal64, readV_run n 128 legal128, Bind.bind, EStateM.bind,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, Bool.toNat,
      Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] <;> rfl

theorem write_run (high : Bool) (d : Fin 32) (value : BitVec 64) (s : State) :
    Vpart_set d.val high.toNat 64 value s =
      V_set d.val (dataSize high) (write high d value s.regs) s := by
  have range : (((d.val : Int) ≥b 0) && ((d.val : Int) ≤b 31)) = true := by
    have hd := d.isLt
    simp <;> omega
  have self : Sail.BitVec.extractLsb value 63 0 = value := BitVec.extractLsb'_eq_self
  cases high <;>
    simp (config := { decide := true }) only [Vpart_set, write, dataSize, ArmFull.assert,
      PreSail.assert, range, self, readV_run d 64 legal64, Bind.bind, EStateM.bind,
      Sail.BitVec.castWidth_eq, Bool.toNat, Bool.false_eq_true, ↓reduceIte, pure,
      EStateM.pure] <;> rfl

end Parts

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

noncomputable def laneModel (src dst : Format) {w out : Nat} (op : BitVec w) (i : Int)
    (prior : BitVec out) : SailM (BitVec out) := do
  let source ← Elem_read op i src.bits
  let fpcr ← FPCR_read ()
  let next ← FPConvert__1 (real := real) source fpcr dst.bits
  Elem_set prior i dst.bits next

noncomputable def laneProgram (src dst : Format) {w out : Nat} (op : BitVec w) (i : Nat)
    (prior : BitVec out) (next : BitVec out → Prog) : Prog :=
  .peek fpcrAt fun fpcr =>
    (FpPrecisionValue.convert (real := real) src dst (element op i src.bits) fpcr).lower
      (fun v => next (insert prior i dst.bits v))

theorem lane_run (src dst : Format) {w out : Nat} (op : BitVec w) (i : Nat)
    (sourceBound : (i + 1) * src.bits ≤ w) (destBound : (i + 1) * dst.bits ≤ out)
    (prior : BitVec out) (m : BitVec out → SailM Unit) (k : BitVec out → Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (next : ∀ v t, ReadyBtiStep.ExecutionConfig t.regs → m v t = (k v).run t) :
    EStateM.bind (laneModel (real := real) src dst op i prior) m s =
      (laneProgram (real := real) src dst op i prior k).run s := by
  let operand := element op i src.bits
  let arithmetic := FpPrecisionValue.convert (real := real) src dst operand (fpcrAt s.regs)
  unfold laneProgram
  simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  change _ = (arithmetic.lower (fun v => k (insert prior i dst.bits v))).run s
  rw [Effects.lower_run _ _ _ cfg]
  have same := FpPrecisionValue.convert_sail (real := real) src dst operand (fpcrAt s.regs)
  change arithmetic.sail = FPConvert__1 (real := real) operand (fpcrAt s.regs) dst.bits at same
  rw [same]
  have read := element_run op i src.bits sourceBound s
  simp only [laneModel, Bind.bind, EStateM.bind, read, fpcr_read_run,
    show element op i src.bits = operand from rfl]
  cases h : FPConvert__1 (real := real) operand (fpcrAt s.regs) dst.bits s with
  | error e t => simp only [h, EStateM.bind]
  | ok v t =>
    have ready := Effects.ready_of_sail_ok arithmetic s cfg v t (by rw [same]; exact h)
    have placed := insert_run prior i dst.bits v destBound t
    simp only [h, EStateM.bind, placed]
    exact next (insert prior i dst.bits v) t ready

namespace Widen

inductive Layout where
  | halfToSingle | singleToDouble

def Layout.source : Layout → Format
  | .halfToSingle => .half
  | .singleToDouble => .single

def Layout.dest : Layout → Format
  | .halfToSingle => .single
  | .singleToDouble => .double

def Layout.lanes : Layout → Nat
  | .halfToSingle => 4
  | .singleToDouble => 2

private theorem inputBound (g : Layout) (i : Nat) (inside : i < g.lanes) :
    (i + 1) * g.source.bits ≤ 64 := by
  have covers : g.lanes * g.source.bits = 64 := by cases g <;> rfl
  rw [← covers]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt inside)

private theorem outputBound (g : Layout) (i : Nat) (inside : i < g.lanes) :
    (i + 1) * g.dest.bits ≤ 128 := by
  have covers : g.lanes * g.dest.bits = 128 := by cases g <;> rfl
  rw [← covers]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt inside)

noncomputable def execute (g : Layout) (high : Bool) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_float_widen
    (real := real) d.val 64 g.lanes g.source.bits n.val high.toNat

noncomputable def loopProgram (g : Layout) (op : BitVec 64) (dst : Fin 32)
    (seed : BitVec 128) : Prog :=
  RangeTransfer.program g.lanes (laneProgram (real := real) g.source g.dest op)
    seed (fun final => SimdReg.writeV dst (fun _ => final))

private noncomputable def frozenLoop (elements : Int)
    (esize : Nat) (operand : BitVec 64) (result : BitVec 128) : SailM (BitVec 128) :=
  let datasize := 64
  (( do
      let loop_e_lower : Nat := 0
      let loop_e_upper : Int := (elements -i 1)
      (do
        let mut loop_vars := result
        for e in [loop_e_lower:loop_e_upper:1]i do
          let result := loop_vars
          loop_vars ← do
            let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) : SailM
              (BitVec esize) )
            let w__1 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
            let w__2 ← (( do
              ((Sail.BitVec.castWidth ) <$> (FPConvert__1 w__0 w__1
                (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
            (Elem_set result e (Sail.Int.toNatChecked ((2 *i esize))) (Sail.BitVec.castWidth w__2))
        (pure loop_vars)) ) : SailM (BitVec (2 * datasize)) )

private theorem frozenLoop_eq (g : Layout) (operand : BitVec 64) (result : BitVec 128) :
    frozenLoop (real := real) g.lanes g.source.bits operand result =
      RangeTransfer.model g.lanes (laneModel (real := real) g.source g.dest operand) result := by
  cases g <;>
    simp only [frozenLoop, laneModel, RangeTransfer.model, RangeFold.bounds,
      Layout.source, Layout.dest, Format.bits, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure,
      Sail.BitVec.castWidth_eq] <;> rfl

private theorem loop_run (g : Layout) (op : BitVec 64) (dst : Fin 32)
    (seed : BitVec 128) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    EStateM.bind (frozenLoop (real := real) g.lanes g.source.bits op seed)
      (fun result => V_set dst.val 128 result) s =
        (loopProgram (real := real) g op dst seed).run s := by
  rw [frozenLoop_eq]
  apply hRT.model_run g.lanes _ id _ (fun _ t => ReadyBtiStep.ExecutionConfig t.regs)
  · intro i inside
    exact lane_run g.source g.dest op i (inputBound g i inside) (outputBound g i inside)
  · exact cfg
  · intro a t ht
    exact hVS.writeV_run dst legal128 (fun _ => a) t ht

noncomputable def program (g : Layout) (high : Bool) (d n : Fin 32) : Prog :=
  checkAdvSimd (.peek (Parts.read high n) (fun op =>
    .choose 4241 (.bits 128) (loopProgram (real := real) g op d)))

private noncomputable def phases (g : Layout) (high : Bool) (d n : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let op ← Vpart_read n.val high.toNat 64
  let seed ← undefined_bitvector_at (← occLabel 4241) 128
  let result ← frozenLoop (real := real) g.lanes g.source.bits op seed
  V_set d.val 128 result

private theorem execute_phases (g : Layout) (high : Bool) (d n : Fin 32) :
    execute (real := real) g high d n = phases (real := real) g high d n := by
  unfold execute phases frozenLoop execute_aarch64_instrs_vector_arithmetic_unary_float_widen
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq] <;> rfl

theorem execute_run (g : Layout) (high : Bool) (d n : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute (real := real) g high d n s = (program (real := real) g high d n).run s := by
  rw [execute_phases, program, ← hSA.checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err t => simp only [phases, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked]
  | ok u t =>
    have regs := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    let out := bumpState 4241 t
    have kept : out.regs = s.regs := regs
    have ready : ReadyBtiStep.ExecutionConfig out.regs := by rwa [kept]
    simp only [phases, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked, Parts.read_run,
      Prog.run, Undef.run, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
    exact loop_run g _ d _ out ready

end Widen

namespace Narrow

inductive Layout where
  | singleToHalf | doubleToSingle

def Layout.source : Layout → Format
  | .singleToHalf => .single
  | .doubleToSingle => .double

def Layout.dest : Layout → Format
  | .singleToHalf => .half
  | .doubleToSingle => .single

def Layout.lanes : Layout → Nat
  | .singleToHalf => 4
  | .doubleToSingle => 2

private theorem inputBound (g : Layout) (i : Nat) (inside : i < g.lanes) :
    (i + 1) * g.source.bits ≤ 128 := by
  have covers : g.lanes * g.source.bits = 128 := by cases g <;> rfl
  rw [← covers]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt inside)

private theorem outputBound (g : Layout) (i : Nat) (inside : i < g.lanes) :
    (i + 1) * g.dest.bits ≤ 64 := by
  have covers : g.lanes * g.dest.bits = 64 := by cases g <;> rfl
  rw [← covers]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt inside)

noncomputable def execute (g : Layout) (high : Bool) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_float_narrow
    (real := real) d.val 64 g.lanes g.dest.bits n.val high.toNat

noncomputable def loopProgram (g : Layout) (op : BitVec 128) (high : Bool) (d : Fin 32)
    (seed : BitVec 64) : Prog :=
  RangeTransfer.program g.lanes (laneProgram (real := real) g.source g.dest op)
    seed (fun final => SimdReg.writeV d (Parts.write high d final))

private noncomputable def frozenLoop (elements : Int)
    (esize : Nat) (operand : BitVec 128) (result : BitVec 64) : SailM (BitVec 64) :=
  let datasize := 64
  (( do
      let loop_e_lower : Nat := 0
      let loop_e_upper : Int := (elements -i 1)
      (do
        let mut loop_vars := result
        for e in [loop_e_lower:loop_e_upper:1]i do
          let result := loop_vars
          loop_vars ← do
            let w__0 ← (( do
              ((Sail.BitVec.castWidth ) <$> (Elem_read operand e
                (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
            let w__1 ← (( do (FPCR_read ()) ) : SailM (BitVec 64) )
            let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (FPConvert__1 w__0 w__1 esize)) ) : SailM
              (BitVec esize) )
            (Elem_set result e esize (Sail.BitVec.castWidth w__2))
        (pure loop_vars)) ) : SailM (BitVec datasize) )

private theorem frozenLoop_eq (g : Layout) (op : BitVec 128) (seed : BitVec 64) :
    frozenLoop (real := real) g.lanes g.dest.bits op seed =
      RangeTransfer.model g.lanes (laneModel (real := real) g.source g.dest op) seed := by
  cases g <;>
    simp only [frozenLoop, laneModel, RangeTransfer.model, RangeFold.bounds,
      Layout.source, Layout.dest, Format.bits, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure,
      Sail.BitVec.castWidth_eq] <;> rfl

private theorem loop_run (g : Layout) (op : BitVec 128) (high : Bool) (d : Fin 32)
    (seed : BitVec 64) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    EStateM.bind (frozenLoop (real := real) g.lanes g.dest.bits op seed)
      (fun result => Vpart_set d.val high.toNat 64 result) s =
        (loopProgram (real := real) g op high d seed).run s := by
  rw [frozenLoop_eq]
  apply hRT.model_run g.lanes _ id _ (fun _ t => ReadyBtiStep.ExecutionConfig t.regs)
  · intro i inside
    exact lane_run g.source g.dest op i (inputBound g i inside) (outputBound g i inside)
  · exact cfg
  · intro a t ht
    rw [Parts.write_run]
    exact hVS.writeV_run d (legalDS high) (Parts.write high d a) t ht

noncomputable def program (g : Layout) (high : Bool) (d n : Fin 32) : Prog :=
  checkAdvSimd (.peek (readV n 128) (fun op =>
    .choose 4243 (.bits 64) (loopProgram (real := real) g op high d)))

private noncomputable def phases (g : Layout) (high : Bool) (d n : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let op ← V_read n.val 128
  let seed ← undefined_bitvector_at (← occLabel 4243) 64
  let result ← frozenLoop (real := real) g.lanes g.dest.bits op seed
  Vpart_set d.val high.toNat 64 result

private theorem execute_phases (g : Layout) (high : Bool) (d n : Fin 32) :
    execute (real := real) g high d n = phases (real := real) g high d n := by
  unfold execute phases frozenLoop execute_aarch64_instrs_vector_arithmetic_unary_float_narrow
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq] <;> rfl

theorem execute_run (g : Layout) (high : Bool) (d n : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute (real := real) g high d n s = (program (real := real) g high d n).run s := by
  rw [execute_phases, program, ← hSA.checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err t => simp only [phases, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked]
  | ok u t =>
    have regs := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    let out := bumpState 4243 t
    have kept : out.regs = s.regs := regs
    have ready : ReadyBtiStep.ExecutionConfig out.regs := by rwa [kept]
    simp only [phases, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked,
      readV_run n 128 legal128, Prog.run, Undef.run, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure]
    exact loop_run g _ high d _ out ready

end Narrow

namespace OddNarrow

inductive Shape where
  | scalar
  | vector (high : Bool)

def Shape.lanes : Shape → Nat
  | .scalar => 1
  | .vector _ => 2

def Shape.part : Shape → Nat
  | .scalar => 0
  | .vector high => high.toNat

def Shape.width : Shape → Nat
  | .scalar => 32
  | .vector _ => 64

private theorem Shape.sourceWidth (g : Shape) : SimdReg.Width (2 * g.width) := by
  cases g
  · exact legal64
  · exact legal128

private theorem inputBound (g : Shape) (i : Nat) (inside : i < g.lanes) :
    (i + 1) * 64 ≤ 2 * g.width := by
  have covers : g.lanes * 64 = 2 * g.width := by cases g <;> rfl
  rw [← covers]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt inside)

private theorem outputBound (g : Shape) (i : Nat) (inside : i < g.lanes) :
    (i + 1) * 32 ≤ 128 := by
  have covers : g.lanes * 32 ≤ 128 := by cases g <;> simp [Shape.lanes]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt inside)) covers

def write (g : Shape) (d : Fin 32) (merge : Bool) (out : BitVec 128) : Prog :=
  if merge then SimdReg.writeV d (fun _ => out)
  else match g with
    | .scalar => SimdReg.writeV d (fun _ => element out 0 32)
    | .vector high => SimdReg.writeV d (Parts.write high d (element out 0 64))

private noncomputable def stepModel {w : Nat} (operand : BitVec w) (fpcr : BitVec 64)
    (i : Int) (prior : BitVec 128) : SailM (BitVec 128) := do
  let lane ← Elem_read operand i 64
  let reduced ← FPConvert (real := real) lane fpcr .FPRounding_ODD 32
  Elem_set prior i 32 reduced

noncomputable def stepProg {w : Nat} (operand : BitVec w) (fpcr : BitVec 64) (i : Nat)
    (prior : BitVec 128) (next : BitVec 128 → Prog) : Prog :=
  (FpPrecisionValue.convertWithMode (real := real) .double .single (element operand i 64) fpcr
    .odd).lower (fun lane => next (insert prior i 32 lane))

private theorem step_run (g : Shape) (operand : BitVec (2 * g.width)) (fpcr : BitVec 64)
    (i : Nat) (inside : i < g.lanes) (prior : BitVec 128)
    (m : BitVec 128 → SailM Unit) (k : BitVec 128 → Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (next : ∀ v t, ReadyBtiStep.ExecutionConfig t.regs → m v t = (k v).run t) :
    EStateM.bind (stepModel (real := real) operand fpcr i prior) m s =
      (stepProg (real := real) operand fpcr i prior k).run s := by
  let lane := element operand i 64
  let arithmetic := FpPrecisionValue.convertWithMode (real := real) .double .single lane fpcr .odd
  change _ = (arithmetic.lower (fun v => k (insert prior i 32 v))).run s
  rw [Effects.lower_run _ _ _ cfg]
  have same :=
    FpPrecisionValue.convertWithMode_sail (real := real) .double .single lane fpcr .odd
  change arithmetic.sail = FPConvert (real := real) lane fpcr .FPRounding_ODD 32 at same
  rw [same]
  have read := element_run operand i 64 (inputBound g i inside) s
  simp only [stepModel, Bind.bind, EStateM.bind, read, show element operand i 64 = lane from rfl]
  cases h : FPConvert (real := real) lane fpcr .FPRounding_ODD 32 s with
  | error e t => simp only [h, EStateM.bind]
  | ok v t =>
    have ready := Effects.ready_of_sail_ok arithmetic s cfg v t (by rw [same]; exact h)
    have placed := insert_run prior i 32 v (outputBound g i inside) t
    simp only [h, EStateM.bind, placed]
    exact next (insert prior i 32 v) t ready

private noncomputable def writeModel (g : Shape) (d : Fin 32) (merge : Bool)
    (out : BitVec 128) : SailM Unit := do
  if merge then V_set d.val 128 out
  else
    let part ← Elem_read out 0 g.width
    Vpart_set d.val g.part g.width part

private theorem scalarPart (d : Fin 32) (v : BitVec 32) (s : State) :
    Vpart_set d.val 0 32 v s = V_set d.val 32 v s := by
  have range : (((d.val : Int) ≥b 0) && ((d.val : Int) ≤b 31)) = true := by
    have hd := d.isLt
    simp <;> omega
  simp (config := { decide := true }) only [Vpart_set, ArmFull.assert, PreSail.assert,
    range, Bind.bind, EStateM.bind, Sail.BitVec.castWidth_eq, pure, EStateM.pure,
    ↓reduceIte] <;> rfl

private theorem write_run (g : Shape) (d : Fin 32) (merge : Bool) (out : BitVec 128) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    writeModel g d merge out s = (write g d merge out).run s := by
  cases merge
  · cases g with
    | scalar =>
      have read : Elem_read out 0 32 s = .ok (element out 0 32) s :=
        element_run out 0 32 (by decide) s
      simp only [writeModel, write, Bool.false_eq_true, ↓reduceIte, Shape.width, Shape.part,
        Bind.bind, EStateM.bind, read, scalarPart]
      change Vpart_set d.val 0 32 (element out 0 32) s = _
      rw [scalarPart]
      exact hVS.writeV_run d Format.single.legal (fun _ => element out 0 32) s cfg
    | vector high =>
      simp only [writeModel, write, Bool.false_eq_true, ↓reduceIte, Shape.width, Shape.part,
        Bind.bind, EStateM.bind, element_run out 0 64 (by decide) s, Parts.write_run]
      exact hVS.writeV_run d (legalDS high) _ s cfg
  · exact hVS.writeV_run d legal128 (fun _ => out) s cfg

noncomputable def loopProgram (g : Shape) (d : Fin 32) (operand : BitVec (2 * g.width))
    (fpcr : BitVec 64) (merge : Bool) (seed : BitVec 128) : Prog :=
  RangeTransfer.program g.lanes (stepProg (real := real) operand fpcr) seed (write g d merge)

private noncomputable def frozenLoop {w : Nat} (elements : Nat)
    (operand : BitVec w) (fpcr : BitVec 64) (result : BitVec 128) : SailM (BitVec 128) :=
  let esize := 32
  (( do
      let loop_e_lower : Nat := 0
      let loop_e_upper : Nat := (Sail.Int.toNatChecked ((elements -i 1)))
      (do
        let mut loop_vars := result
        for e in [loop_e_lower:loop_e_upper:1]i do
          let result := loop_vars
          loop_vars ← do
            let w__3 ← (( do
              ((Sail.BitVec.castWidth ) <$> (Elem_read operand e
                (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
            let w__4 ← (( do
              ((Sail.BitVec.castWidth ) <$> (FPConvert w__3 fpcr .FPRounding_ODD esize)) ) : SailM
              (BitVec esize) )
            (Elem_set result e esize (Sail.BitVec.castWidth w__4))
        (pure loop_vars)) ) : SailM (BitVec 128) )

private theorem frozenLoop_eq (g : Shape) (operand : BitVec (2 * g.width))
    (fpcr : BitVec 64) (seed : BitVec 128) :
    frozenLoop (real := real) g.lanes operand fpcr seed =
      RangeTransfer.model g.lanes (stepModel (real := real) operand fpcr) seed := by
  cases g <;>
    simp only [frozenLoop, stepModel, RangeTransfer.model, RangeFold.bounds, Shape.lanes,
      map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq] <;> rfl

private theorem loop_run (g : Shape) (d : Fin 32) (operand : BitVec (2 * g.width))
    (fpcr : BitVec 64) (merge : Bool) (seed : BitVec 128) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    EStateM.bind (frozenLoop (real := real) g.lanes operand fpcr seed)
      (writeModel g d merge) s =
      (loopProgram (real := real) g d operand fpcr merge seed).run s := by
  rw [frozenLoop_eq]
  apply hRT.model_run g.lanes _ id _ (fun _ t => ReadyBtiStep.ExecutionConfig t.regs)
  · exact step_run (real := real) g operand fpcr
  · exact cfg
  · intro a t ready
    exact write_run g d merge a t ready

noncomputable def resultProg (g : Shape) (d : Fin 32) (operand : BitVec (2 * g.width))
    (fpcr : BitVec 64) (merge : Bool) : Prog :=
  if merge then .peek (readV d 128) (loopProgram (real := real) g d operand fpcr true)
  else loopProgram (real := real) g d operand fpcr false 0#128

private noncomputable def resultModel (g : Shape) (d : Fin 32) (operand : BitVec (2 * g.width))
    (fpcr : BitVec 64) (merge : Bool) : SailM Unit := do
  let seed ← if merge then V_read d.val 128 else pure (Zeros (n := 128))
  let result ← frozenLoop (real := real) g.lanes operand fpcr seed
  writeModel g d merge result

private theorem result_run (g : Shape) (d : Fin 32) (operand : BitVec (2 * g.width))
    (fpcr : BitVec 64) (merge : Bool) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    resultModel (real := real) g d operand fpcr merge s =
      (resultProg (real := real) g d operand fpcr merge).run s := by
  cases merge <;>
    simp only [resultModel, resultProg, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, pure_bind,
      Prog.run, get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind,
      readV_run d 128 legal128, Zeros] <;>
    exact loop_run g d operand fpcr _ _ s cfg

noncomputable def mergeProg (g : Shape) (d : Fin 32) (operand : BitVec (2 * g.width))
    (fpcr : BitVec 64) : Prog :=
  if g.lanes == 1 then askMerging (fun _ => fpcr) (resultProg (real := real) g d operand fpcr)
  else resultProg (real := real) g d operand fpcr false

private noncomputable def mergeModel (g : Shape) (d : Fin 32) (operand : BitVec (2 * g.width))
    (fpcr : BitVec 64) : SailM Unit := do
  let merge ← if g.lanes == 1 then IsMerging fpcr else pure false
  resultModel (real := real) g d operand fpcr merge

private theorem merge_run (g : Shape) (d : Fin 32) (operand : BitVec (2 * g.width))
    (fpcr : BitVec 64) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    mergeModel (real := real) g d operand fpcr s =
      (mergeProg (real := real) g d operand fpcr).run s := by
  unfold mergeModel mergeProg
  split
  · rename_i one
    simp only [one, ↓reduceIte, Bind.bind, EStateM.bind, merging_run fpcr s cfg, askMerging_run]
    let t := BtiStep.bumpsState (mergePlan fpcr s.regs).2 s
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rw [bumpsState_regs]; exact cfg
    exact result_run g d operand fpcr _ t cfgT
  · rename_i many
    simp only [many, ite_false, pure_bind]
    exact result_run g d operand fpcr false s cfg

noncomputable def program (g : Shape) (d n : Fin 32) : Prog :=
  checkAdvSimd (.peek (readV n (2 * g.width)) (fun operand =>
    .peek fpcrAt (mergeProg (real := real) g d operand)))

noncomputable def execute (g : Shape) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd
    (real := real) d.val g.width g.lanes 32 n.val g.part

private noncomputable def phases (g : Shape) (d n : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let operand ← V_read n.val (2 * g.width)
  let fpcr ← FPCR_read ()
  mergeModel (real := real) g d operand fpcr

private noncomputable def rawPhases (g : Shape) (dst src : Fin 32) : SailM Unit := do
  let datasize := g.width
  let elements := g.lanes
  let part := g.part
  let (d, n) := (dst.val, src.val)
  (CheckFPAdvSIMDEnabled64 ())
  let operand ← (( do
    ((Sail.BitVec.castWidth ) <$> (V_read n (Sail.Int.toNatChecked ((2 *i datasize))))) ) : SailM
    (BitVec (2 * datasize)) )
  let fpcr ← (( do (FPCR_read ()) ) : SailM FPCRType )
  let merge ← (( do
    if (((elements == 1) : Bool) : Bool)
    then (do (IsMerging fpcr))
    else (pure false) ) : SailM Bool )
  let result ← (( do
    if (merge : Bool)
    then (do (V_read d 128))
    else (pure ((Zeros (n := 128)))) ) : SailM (BitVec 128) )
  let result ← frozenLoop (real := real) elements operand fpcr result
  if (merge : Bool)
  then (do (V_set d 128 result))
  else
    (do
      let w__5 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read result 0 datasize)) ) : SailM
        (BitVec datasize) )
      (Vpart_set d part datasize (Sail.BitVec.castWidth w__5)))

private theorem bindIf {α β : Type} (p : Prop) [Decidable p] (a b : SailM α) (k : α → SailM β) :
    ((if p then a else b) >>= k) = if p then a >>= k else b >>= k := by
  split <;> rfl

private theorem execute_phases (g : Shape) (d n : Fin 32) :
    execute (real := real) g d n = phases (real := real) g d n := by
  unfold execute phases execute_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd
  cases g <;>
    simp only [Shape.width, Shape.part, Shape.lanes, mergeModel, resultModel, writeModel,
      frozenLoop, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, bindIf,
      Sail.BitVec.castWidth_eq, Nat.reduceBEq, Bool.true_eq, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem execute_run (g : Shape) (d n : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute (real := real) g d n s = (program (real := real) g d n).run s := by
  rw [execute_phases, program, ← hSA.checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err t => simp only [phases, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked]
  | ok u t =>
    have regs := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    have ready : ReadyBtiStep.ExecutionConfig t.regs := by rwa [regs]
    simp only [phases, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked,
      readV_run n (2 * g.width) g.sourceWidth, Prog.run, get, getThe, MonadStateOf.get,
      EStateM.get, fpcr_read_run]
    exact merge_run g d _ _ t ready

end OddNarrow

end
end IsaWitness.ModelIface.Decode.FormsStep.FpSimdPrecisionValue
