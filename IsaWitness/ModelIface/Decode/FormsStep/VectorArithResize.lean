/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` resize & high-narrow (6 forms, ported; D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact (Shape.vector (.byte false)).legal
  · exact (Shape.vector .doubleword).legal

namespace Parts

@[expose] def read (high : Bool) (n : Fin 32) (r : Regs) : BitVec 64 :=
  if high then VectorHalves.hi (readV n 128 r) else readV n 64 r

@[expose] def write (high : Bool) (d : Fin 32) (value : BitVec 64) (r : Regs) : BitVec (dataSize
    high) :=
  match high with
  | false => value
  | true => value +++ readV d 64 r


theorem read_run (high : Bool) (n : Fin 32) (s : State) :
    Vpart_read n.val high.toNat 64 s = .ok (read high n s.regs) s := by
  have range : (((n.val : Int) ≥b 0) && ((n.val : Int) ≤b 31)) = true := by
    have hn := n.isLt
    simp <;> omega
  cases high <;>
    simp (config := {decide := true}) only [Vpart_read, read, ArmFull.assert, PreSail.assert,
      range, readV_run n 64 (dataSize_legal false), readV_run n 128 (dataSize_legal true),
          Bind.bind, EStateM.bind,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, Bool.toNat,
      Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] <;> rfl

theorem write_run (high : Bool) (d : Fin 32) (value : BitVec 64) (s : State) :
    Vpart_set d.val high.toNat 64 value s =
      V_set d.val (dataSize high) (write high d value s.regs) s := by
  have range : (((d.val : Int) ≥b 0) && ((d.val : Int) ≤b 31)) = true := by
    have hd := d.isLt
    simp <;> omega
  have self : Sail.BitVec.extractLsb value 63 0 = value :=
    BitVec.extractLsb'_eq_self
  cases high <;>
    simp (config := {decide := true}) only [Vpart_set, write, dataSize, ArmFull.assert,
        PreSail.assert,
      range, self, readV_run d 64 (dataSize_legal false), Bind.bind, EStateM.bind,
          Sail.BitVec.castWidth_eq,
      Bool.toNat, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] <;> rfl

end Parts


namespace WidenShift

def elementValue (l : Layout false) (shift : Int) (is_unsigned : Bool) (operand : BitVec 64) (i :
    Nat) :
    Int := _shl_int_general (extendedLane is_unsigned (element operand i l.bits)) shift

def laneValue (l : Layout false) (shift : Int) (is_unsigned : Bool) (operand : BitVec 64) (i :
    Nat) :
    BitVec (2 * l.bits) :=
  let elt := elementValue l shift is_unsigned operand i
  lowBits (2 * l.bits) elt

def packedResult (l : Layout false) (shift : Int) (is_unsigned : Bool) (operand : BitVec 64) :
    BitVec 128 :=
  (List.range' 0 l.lanes).foldl
    (fun r i => insert r i (2 * l.bits) (laneValue l shift is_unsigned operand i)) 0

def value (l : Layout false) (shift : Int) (is_unsigned : Bool) (high : Bool) (d n : Fin 32) (r :
    Regs) :
    BitVec (128) := (packedResult l shift is_unsigned (Parts.read high n r))

noncomputable def model (l : Layout false) (shift : Int) (is_unsigned : Bool) (high : Bool) (d n :
    Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_shift_left_long d.val 64 l.lanes l.bits n.val high.toNat shift
      is_unsigned

end WidenShift

namespace Narrow

def elementValue (l : Layout false) (operand : BitVec 128) (i : Nat) :
    BitVec (2 * l.bits) := element operand i (2 * l.bits)

def laneValue (l : Layout false) (operand : BitVec 128) (i : Nat) :
    BitVec (l.bits) :=
  let elt := elementValue l operand i
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb elt (Sail.Int.toNatChecked ((l.bits : Int) - 1)) 0)

def packedResult (l : Layout false) (operand : BitVec 128) : BitVec 64 :=
  (List.range' 0 l.lanes).foldl
    (fun r i => insert r i (l.bits) (laneValue l operand i)) 0

def value (l : Layout false) (high : Bool) (d n : Fin 32) (r : Regs) :
    BitVec (dataSize high) := (Parts.write high d (packedResult l (readV n 128 r)) r)

noncomputable def model (l : Layout false) (high : Bool) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_extract_nosat d.val 64 l.lanes l.bits n.val
      high.toNat

end Narrow



private theorem doubleCovers (l : Layout false) : l.lanes * (2 * l.bits) = 128 := by
  have covers : l.lanes * l.bits = 64 := l.covers
  rw [Nat.mul_left_comm, covers]

private theorem doubleBound (l : Layout false) (i : Nat) (hi : i < l.lanes) :
    (i + 1) * (2 * l.bits) ≤ 128 := by
  rw [← doubleCovers l]
  exact Nat.mul_le_mul_right _ hi

namespace WidenShift

private noncomputable def body (esize : Nat) (shift : Int) (is_unsigned : Bool) (operand : BitVec
    64)
    (i : Int) (acc : Int × BitVec 128) :
    SailM (ForInStep (Int × BitVec 128)) := do
  let (_, result) := acc
  let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand i esize)) ) : SailM
    (BitVec esize) )
  let w__1 ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
  let element : Int := ((_shl_int_general w__1 shift) : Int)
  let w__2 ← (( do
    (Elem_set result i (2 * esize)
      (Sail.BitVec.castWidth (integer_subrange element ((2 *i esize) -i 1) 0))) ) : SailM
    (BitVec 128) )
  let result := (w__2 : (BitVec 128))
  pure (.yield (element, result))

private def step (l : Layout false) (shift : Int) (is_unsigned : Bool) (operand : BitVec 64) (i :
    Nat)
    (acc : Int × BitVec 128) : Int × BitVec 128 :=
  (elementValue l shift is_unsigned operand i, insert acc.2 i (2 * l.bits) (laneValue l shift
      is_unsigned operand i))

private theorem body_run (l : Layout false) (shift : Int) (is_unsigned : Bool) (operand : BitVec
    64) (i : Nat)
    (hi : i < l.lanes) (acc : Int × BitVec 128) (s : State) :
    body l.bits shift is_unsigned operand i acc s = .ok (.yield (step l shift is_unsigned operand
        i acc)) s := by
  have read := element_run operand i (l.bits) (l.srcBound i hi) s
  have write := insert_run acc.2 i (2 * l.bits) (laneValue l shift is_unsigned operand i)
      (doubleBound l i hi) s
  rcases acc with ⟨prior, result⟩
  simp only [body, bind, EStateM.bind, Functor.map, EStateM.map, read, Sail.BitVec.castWidth_eq,
    extendedLane_run l.width_pos, pure, EStateM.pure]
  have laneEq : (Sail.BitVec.castWidth (integer_subrange (_shl_int_general (extendedLane
      is_unsigned (element operand i l.bits)) shift) (2 * (l.bits : Int) - 1) 0) : BitVec (2 *
      l.bits)) =
      laneValue l shift is_unsigned operand i := by
    simp only [laneValue, elementValue, lowBits, Int.natCast_mul] <;> rfl
  rw [laneEq, write]
  rfl

private noncomputable def loop (datasize esize : Nat) (elements : Int) (shift : Int) (is_unsigned
    : Bool)
    (operand : BitVec datasize)
    (element : Int) (result : BitVec (datasize * 2)) :
    SailM (Int × BitVec (datasize * 2)) :=
  (( do
      let loop_e_lower : Nat := 0
      let loop_e_upper : Int := (elements -i 1)
      (do
        let mut loop_vars := (element, result)
        for e in [loop_e_lower:loop_e_upper:1]i do
          let (element, result) := loop_vars
          loop_vars ← do
            let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) : SailM
              (BitVec esize) )
            let w__1 ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
            let element : Int := ((_shl_int_general w__1 shift) : Int)
            let w__2 ← (( do
              (Elem_set result e (2 * esize)
                (Sail.BitVec.castWidth (integer_subrange element ((2 *i esize) -i 1) 0))) ) : SailM
              (BitVec (datasize * 2)) )
            let result := (w__2 : (BitVec (datasize * 2)))
            (pure ((element, result)))
        (pure loop_vars)) ) : SailM (Int × (BitVec (datasize * 2))) )

private theorem loop_run (l : Layout false) (shift : Int) (is_unsigned : Bool) (operand : BitVec 64)
    (initial : Int) (seed : BitVec 128) (s : State) :
    (do let (_, v) ← loop 64 l.bits l.lanes shift is_unsigned operand initial seed
        pure v : SailM (BitVec 128)) s = .ok (packedResult l shift is_unsigned operand) s := by
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds l.lanes) (initial, seed) (body l.bits shift is_unsigned
        operand))
    (fun v => pure v)) (fun v => pure v.2) s = _
  simp only [EStateM.bind, v10RangeFoldRunN _ _ _ (body_run l shift is_unsigned operand), pure,
      EStateM.pure]
  rw [fold_project _ Prod.snd _ (fun r i => insert r i (2 * l.bits) (laneValue l shift is_unsigned
      operand i))
    (by intros; rfl)]
  simp only [packedResult, insert_aligned _ _ _ (show 0 < 2 * l.bits from by
    have h := l.width_pos; omega)]
  exact congrArg (fun bits => EStateM.Result.ok bits s)
    (fold_seed (laneValue l shift is_unsigned operand) (by have h := l.width_pos; omega)
      (doubleCovers l) seed 0)


private noncomputable def finish (l : Layout false) (shift : Int) (is_unsigned : Bool) (high :
    Bool) (d : Fin 32)
    (operand : BitVec 64) (initial : Int) (seed : BitVec 128) : SailM Unit := do
  let (_, result) ← loop 64 l.bits l.lanes shift is_unsigned operand initial seed
  V_set d.val 128 (Sail.BitVec.castWidth result)

private noncomputable def phases (l : Layout false) (shift : Int) (is_unsigned : Bool) (high :
    Bool) (d n : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let input ← Sail.BitVec.castWidth (m := 64) <$> (Vpart_read n.val high.toNat 64)
  let seed ← Sail.BitVec.castWidth (m := 128) <$>
    undefined_bitvector_at (← PreSail.occLabel 4982) 128
  let initial ← undefined_int_at (← PreSail.occLabel 4983) ()
  finish l shift is_unsigned high d input initial seed

private theorem finish_run (l : Layout false) (shift : Int) (is_unsigned : Bool) (high : Bool) (d
    : Fin 32)
    (operand : BitVec 64) (initial : Int) (seed : BitVec 128) (s : State) :
    finish l shift is_unsigned high d operand initial seed s =
      V_set d.val (128) (packedResult l shift is_unsigned operand) s := by
  have ran := loop_run l shift is_unsigned operand initial seed s
  simp only [bind, EStateM.bind, pure, EStateM.pure] at ran
  cases hx : loop 64 l.bits l.lanes shift is_unsigned operand initial seed s with
  | error e t => simp [hx] at ran
  | ok v t =>
    rw [hx] at ran
    have hv := (EStateM.Result.ok.inj ran).1
    have same := (EStateM.Result.ok.inj ran).2
    subst t
    simp only [finish, bind, EStateM.bind, hx, Sail.BitVec.castWidth_eq, hv]

private theorem phases_eq (l : Layout false) (shift : Int) (is_unsigned : Bool) (high : Bool) (d n
    : Fin 32) :
    model l shift is_unsigned high d n = phases l shift is_unsigned high d n := by
  cases l <;> unfold model phases finish execute_aarch64_instrs_vector_shift_left_long <;> rfl

theorem model_run (l : Layout false) (shift : Int) (is_unsigned : Bool) (high : Bool) (d n : Fin
    32) :
    VectorResult.ResultEquation (model l shift is_unsigned high d n) [4982, 4983] d
      (value l shift is_unsigned high d n) := by
  intro s
  rw [phases_eq]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
      EStateM.map, Parts.read_run high n, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      value, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
    rw [finish_run] <;> rfl

end WidenShift

namespace Narrow

private noncomputable def body (esize : Nat) (operand : BitVec 128)
    (i : Int) (acc : BitVec (2 * esize) × BitVec 64) :
    SailM (ForInStep (BitVec (2 * esize) × BitVec 64)) := do
  let (_, result) := acc
  let w__0 ← (( do
    ((Sail.BitVec.castWidth ) <$> (Elem_read operand i
      (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
  let element := (w__0 : (BitVec (2 * esize)))
  let w__1 ← (( do
    (Elem_set result i esize
      (Sail.BitVec.castWidth (Sail.BitVec.extractLsb element
        (Sail.Int.toNatChecked ((esize -i 1))) 0))) ) : SailM (BitVec 64) )
  let result := (w__1 : (BitVec 64))
  pure (.yield (element, result))

private def step (l : Layout false) (operand : BitVec 128) (i : Nat)
    (acc : BitVec (2 * l.bits) × BitVec 64) : BitVec (2 * l.bits) × BitVec 64 :=
  (elementValue l operand i, insert acc.2 i (l.bits) (laneValue l operand i))

private theorem body_run (l : Layout false) (operand : BitVec 128) (i : Nat)
    (hi : i < l.lanes) (acc : BitVec (2 * l.bits) × BitVec 64) (s : State) :
    body l.bits operand i acc s = .ok (.yield (step l operand i acc)) s := by
  have read := element_run operand i (2 * l.bits) (doubleBound l i hi) s
  have write := insert_run acc.2 i (l.bits) (laneValue l operand i) (l.srcBound i hi) s
  have scale : Sail.Int.toNatChecked (2 * (l.bits : Int)) = 2 * l.bits := by cases l <;> rfl

  have rawRead :
      (((Sail.BitVec.castWidth (m := 2 * l.bits)) <$>
        Elem_read operand (i : Int) (Sail.Int.toNatChecked (2 * (l.bits : Int)))) : SailM _) s =
      .ok (element operand i (2 * l.bits)) s := by
    generalize h : Sail.Int.toNatChecked (2 * (l.bits : Int)) = size
    have eq : size = 2 * l.bits := h.symm.trans scale
    clear h
    subst size
    simp only [Functor.map, EStateM.map, read, Sail.BitVec.castWidth_eq]
  rcases acc with ⟨prior, result⟩
  simp only [body, bind, EStateM.bind, rawRead, Sail.BitVec.castWidth_eq,
    extendedLane_run l.width_pos, pure, EStateM.pure]
  have laneEq : (Sail.BitVec.castWidth (Sail.BitVec.extractLsb (element operand i (2 * l.bits))
      (Sail.Int.toNatChecked ((l.bits : Int) - 1)) 0) : BitVec (l.bits)) =
      laneValue l operand i := by
    simp only [laneValue, elementValue, lowBits, Int.natCast_mul] <;> rfl
  rw [laneEq, write]
  rfl

private noncomputable def loop (datasize esize : Nat) (elements : Int)
    (operand : BitVec (2 * datasize))
    (element : BitVec (2 * esize)) (result : BitVec datasize) :
    SailM (BitVec (2 * esize) × BitVec datasize) :=
  (( do
      let loop_e_lower : Nat := 0
      let loop_e_upper : Int := (elements -i 1)
      (do
        let mut loop_vars := (element, result)
        for e in [loop_e_lower:loop_e_upper:1]i do
          let (element, result) := loop_vars
          loop_vars ← do
            let w__0 ← (( do
              ((Sail.BitVec.castWidth ) <$> (Elem_read operand e
                (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
            let element := (w__0 : (BitVec (2 * esize)))
            let w__1 ← (( do
              (Elem_set result e esize
                (Sail.BitVec.castWidth (Sail.BitVec.extractLsb element
                  (Sail.Int.toNatChecked ((esize -i 1))) 0))) ) : SailM (BitVec datasize) )
            let result := (w__1 : (BitVec datasize))
            (pure ((element, result)))
        (pure loop_vars)) ) : SailM ((BitVec (2 * esize)) × (BitVec datasize)) )

private theorem loop_run (l : Layout false) (operand : BitVec 128)
    (initial : BitVec (2 * l.bits)) (seed : BitVec 64) (s : State) :
    (do let (_, v) ← loop 64 l.bits l.lanes operand initial seed
        pure v : SailM (BitVec 64)) s = .ok (packedResult l operand) s := by
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds l.lanes) (initial, seed) (body l.bits operand))
    (fun v => pure v)) (fun v => pure v.2) s = _
  simp only [EStateM.bind, v10RangeFoldRunN _ _ _ (body_run l operand), pure, EStateM.pure]
  rw [fold_project _ Prod.snd _ (fun r i => insert r i (l.bits) (laneValue l operand i))
    (by intros; rfl)]
  simp only [packedResult, insert_aligned _ _ _ (show 0 < l.bits from by
    have h := l.width_pos; omega)]
  exact congrArg (fun bits => EStateM.Result.ok bits s)
    (fold_seed (laneValue l operand) (by have h := l.width_pos; omega)
      (l.covers) seed 0)


private noncomputable def finish (l : Layout false) (high : Bool) (d : Fin 32)
    (operand : BitVec 128) (initial : BitVec (2 * l.bits)) (seed : BitVec 64) : SailM Unit := do
  let (_, result) ← loop 64 l.bits l.lanes operand initial seed
  Vpart_set d.val high.toNat 64 (Sail.BitVec.castWidth result)

private noncomputable def phases (l : Layout false) (high : Bool) (d n : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let input ← Sail.BitVec.castWidth (m := 128) <$> (V_read n.val 128)
  let seed ← Sail.BitVec.castWidth (m := 64) <$>
    undefined_bitvector_at (← PreSail.occLabel 5030) 64
  let initial ← Sail.BitVec.castWidth (m := 2 * l.bits) <$> undefined_bitvector_at
    (← PreSail.occLabel 5031) (Sail.Int.toNatChecked (2 * (l.bits : Int)))
  finish l high d input initial seed

private theorem finish_run (l : Layout false) (high : Bool) (d : Fin 32)
    (operand : BitVec 128) (initial : BitVec (2 * l.bits)) (seed : BitVec 64) (s : State) :
    finish l high d operand initial seed s =
      V_set d.val (dataSize high) (Parts.write high d (packedResult l operand) s.regs) s := by
  have ran := loop_run l operand initial seed s
  simp only [bind, EStateM.bind, pure, EStateM.pure] at ran
  cases hx : loop 64 l.bits l.lanes operand initial seed s with
  | error e t => simp [hx] at ran
  | ok v t =>
    rw [hx] at ran
    have hv := (EStateM.Result.ok.inj ran).1
    have same := (EStateM.Result.ok.inj ran).2
    subst t
    simp only [finish, bind, EStateM.bind, hx, Sail.BitVec.castWidth_eq, hv, Parts.write_run]

private theorem phases_eq (l : Layout false) (high : Bool) (d n : Fin 32) :
    model l high d n = phases l high d n := by
  rfl

theorem model_run (l : Layout false) (high : Bool) (d n : Fin 32) :
    VectorResult.ResultEquation (model l high d n) [5030, 5031] d
      (value l high d n) := by
  intro s
  have scale : Sail.Int.toNatChecked (2 * (l.bits : Int)) = 2 * l.bits := by cases l <;> rfl
  rw [phases_eq]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
      EStateM.map, readV_run n 128 (dataSize_legal true), occLabel_run,
          PreSail.undefined_bitvector_at,
      PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq, scale,
      value, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
    rw [finish_run] <;> rfl

end Narrow



namespace WidenShiftBySize

def elementValue (l : Layout false) (shift : Nat) (is_unsigned : Bool) (operand : BitVec 64) (i :
    Nat) :
    Int := Int.shiftl (extendedLane is_unsigned (element operand i l.bits)) shift

def laneValue (l : Layout false) (shift : Nat) (is_unsigned : Bool) (operand : BitVec 64) (i :
    Nat) :
    BitVec (2 * l.bits) :=
  let elt := elementValue l shift is_unsigned operand i
  lowBits (2 * l.bits) elt

def packedResult (l : Layout false) (shift : Nat) (is_unsigned : Bool) (operand : BitVec 64) :
    BitVec 128 :=
  (List.range' 0 l.lanes).foldl
    (fun r i => insert r i (2 * l.bits) (laneValue l shift is_unsigned operand i)) 0

def value (l : Layout false) (shift : Nat) (is_unsigned : Bool) (high : Bool) (d n : Fin 32) (r :
    Regs) :
    BitVec (128) := (packedResult l shift is_unsigned (Parts.read high n r))

noncomputable def model (l : Layout false) (shift : Nat) (is_unsigned : Bool) (high : Bool) (d n :
    Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_shift d.val 64 l.lanes l.bits n.val high.toNat
      shift is_unsigned

end WidenShiftBySize


namespace WidenShiftBySize

private noncomputable def body (esize : Nat) (shift : Nat) (is_unsigned : Bool) (operand : BitVec
    64)
    (i : Int) (acc : Int × BitVec 128) :
    SailM (ForInStep (Int × BitVec 128)) := do
  let (_, result) := acc
  let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand i esize)) ) : SailM
    (BitVec esize) )
  let w__1 ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
  let element : Int := ((Int.shiftl w__1 shift) : Int)
  let w__2 ← (( do
    (Elem_set result i (2 * esize)
      (Sail.BitVec.castWidth (integer_subrange element ((2 *i esize) -i 1) 0))) ) : SailM
    (BitVec 128) )
  let result := (w__2 : (BitVec 128))
  pure (.yield (element, result))

private def step (l : Layout false) (shift : Nat) (is_unsigned : Bool) (operand : BitVec 64) (i :
    Nat)
    (acc : Int × BitVec 128) : Int × BitVec 128 :=
  (elementValue l shift is_unsigned operand i, insert acc.2 i (2 * l.bits) (laneValue l shift
      is_unsigned operand i))

private theorem body_run (l : Layout false) (shift : Nat) (is_unsigned : Bool) (operand : BitVec
    64) (i : Nat)
    (hi : i < l.lanes) (acc : Int × BitVec 128) (s : State) :
    body l.bits shift is_unsigned operand i acc s = .ok (.yield (step l shift is_unsigned operand
        i acc)) s := by
  have read := element_run operand i (l.bits) (l.srcBound i hi) s
  have write := insert_run acc.2 i (2 * l.bits) (laneValue l shift is_unsigned operand i)
      (doubleBound l i hi) s
  rcases acc with ⟨prior, result⟩
  simp only [body, bind, EStateM.bind, Functor.map, EStateM.map, read, Sail.BitVec.castWidth_eq,
    extendedLane_run l.width_pos, pure, EStateM.pure]
  have laneEq : (Sail.BitVec.castWidth (integer_subrange (Int.shiftl (extendedLane is_unsigned
      (element operand i l.bits)) shift) (2 * (l.bits : Int) - 1) 0) : BitVec (2 * l.bits)) =
      laneValue l shift is_unsigned operand i := by
    simp only [laneValue, elementValue, lowBits, Int.natCast_mul] <;> rfl
  rw [laneEq, write]
  rfl

private noncomputable def loop (datasize esize : Nat) (elements : Int) (shift : Nat) (is_unsigned
    : Bool)
    (operand : BitVec datasize)
    (element : Int) (result : BitVec (datasize * 2)) :
    SailM (Int × BitVec (datasize * 2)) :=
  (( do
      let loop_e_lower : Nat := 0
      let loop_e_upper : Int := (elements -i 1)
      (do
        let mut loop_vars := (element, result)
        for e in [loop_e_lower:loop_e_upper:1]i do
          let (element, result) := loop_vars
          loop_vars ← do
            let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) : SailM
              (BitVec esize) )
            let w__1 ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
            let element : Int := ((Int.shiftl w__1 shift) : Int)
            let w__2 ← (( do
              (Elem_set result e (2 * esize)
                (Sail.BitVec.castWidth (integer_subrange element ((2 *i esize) -i 1) 0))) ) : SailM
              (BitVec (datasize * 2)) )
            let result := (w__2 : (BitVec (datasize * 2)))
            (pure ((element, result)))
        (pure loop_vars)) ) : SailM (Int × (BitVec (datasize * 2))) )

private theorem loop_run (l : Layout false) (shift : Nat) (is_unsigned : Bool) (operand : BitVec 64)
    (initial : Int) (seed : BitVec 128) (s : State) :
    (do let (_, v) ← loop 64 l.bits l.lanes shift is_unsigned operand initial seed
        pure v : SailM (BitVec 128)) s = .ok (packedResult l shift is_unsigned operand) s := by
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds l.lanes) (initial, seed) (body l.bits shift is_unsigned
        operand))
    (fun v => pure v)) (fun v => pure v.2) s = _
  simp only [EStateM.bind, v10RangeFoldRunN _ _ _ (body_run l shift is_unsigned operand), pure,
      EStateM.pure]
  rw [fold_project _ Prod.snd _ (fun r i => insert r i (2 * l.bits) (laneValue l shift is_unsigned
      operand i))
    (by intros; rfl)]
  simp only [packedResult, insert_aligned _ _ _ (show 0 < 2 * l.bits from by
    have h := l.width_pos; omega)]
  exact congrArg (fun bits => EStateM.Result.ok bits s)
    (fold_seed (laneValue l shift is_unsigned operand) (by have h := l.width_pos; omega)
      (doubleCovers l) seed 0)


private noncomputable def finish (l : Layout false) (shift : Nat) (is_unsigned : Bool) (high :
    Bool) (d : Fin 32)
    (operand : BitVec 64) (initial : Int) (seed : BitVec 128) : SailM Unit := do
  let (_, result) ← loop 64 l.bits l.lanes shift is_unsigned operand initial seed
  V_set d.val 128 (Sail.BitVec.castWidth result)

private noncomputable def phases (l : Layout false) (shift : Nat) (is_unsigned : Bool) (high :
    Bool) (d n : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let input ← Sail.BitVec.castWidth (m := 64) <$> (Vpart_read n.val high.toNat 64)
  let seed ← Sail.BitVec.castWidth (m := 128) <$>
    undefined_bitvector_at (← PreSail.occLabel 4800) 128
  let initial ← undefined_int_at (← PreSail.occLabel 4801) ()
  finish l shift is_unsigned high d input initial seed

private theorem finish_run (l : Layout false) (shift : Nat) (is_unsigned : Bool) (high : Bool) (d
    : Fin 32)
    (operand : BitVec 64) (initial : Int) (seed : BitVec 128) (s : State) :
    finish l shift is_unsigned high d operand initial seed s =
      V_set d.val (128) (packedResult l shift is_unsigned operand) s := by
  have ran := loop_run l shift is_unsigned operand initial seed s
  simp only [bind, EStateM.bind, pure, EStateM.pure] at ran
  cases hx : loop 64 l.bits l.lanes shift is_unsigned operand initial seed s with
  | error e t => simp [hx] at ran
  | ok v t =>
    rw [hx] at ran
    have hv := (EStateM.Result.ok.inj ran).1
    have same := (EStateM.Result.ok.inj ran).2
    subst t
    simp only [finish, bind, EStateM.bind, hx, Sail.BitVec.castWidth_eq, hv]

private theorem phases_eq (l : Layout false) (shift : Nat) (is_unsigned : Bool) (high : Bool) (d n
    : Fin 32) :
    model l shift is_unsigned high d n = phases l shift is_unsigned high d n := by
  cases l <;> unfold model phases finish execute_aarch64_instrs_vector_arithmetic_unary_shift <;>
      rfl

theorem model_run (l : Layout false) (shift : Nat) (is_unsigned : Bool) (high : Bool) (d n : Fin
    32) :
    VectorResult.ResultEquation (model l shift is_unsigned high d n) [4800, 4801] d
      (value l shift is_unsigned high d n) := by
  intro s
  rw [phases_eq]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
      EStateM.map, Parts.read_run high n, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      value, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
    rw [finish_run] <;> rfl

end WidenShiftBySize


namespace HighNarrow

def shifted (width : Nat) (round : Bool) (operand : Int) : Int :=
  if round then Int.shiftr (operand + Int.shiftl 1 (Sail.Int.toNatChecked ((width : Int) - 1)))
    (Sail.Int.toNatChecked width)
  else Int.shiftr operand (Sail.Int.toNatChecked width)

def arithmetic (sub : Bool) (a b : Int) : Int := if sub then a - b else a + b

def laneValue (l : Layout false) (round sub : Bool) (a b : BitVec 128) (i : Nat) : BitVec l.bits :=
  lowBits l.bits (shifted l.bits round (arithmetic sub (element a i (2 * l.bits)).toNat
    (element b i (2 * l.bits)).toNat))

def packedResult (l : Layout false) (round sub : Bool) (a b : BitVec 128) : BitVec 64 :=
  packed l (laneValue l round sub a b)

def value (l : Layout false) (round sub high : Bool) (d n m : Fin 32) (r : Regs) : BitVec
    (dataSize high) :=
  Parts.write high d (packedResult l round sub (readV n 128 r) (readV m 128 r)) r

noncomputable def model (l : Layout false) (round sub high : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow d.val 64 l.lanes l.bits
    m.val n.val high.toNat round sub


private abbrev Carry (w : Nat) := Int × Int × BitVec w × Int

private theorem shifted_run (width : Nat) (positive : 0 < width) (round : Bool)
    (operand : Int) (s : State) : RShr operand width round s = .ok (shifted width round operand) s
        := by
  have good : ((width : Int) >b 0) = true := decide_eq_true (by exact_mod_cast positive)
  simp only [RShr, good, shifted, ArmFull.assert, PreSail.assert, Bool.false_eq_true, ↓reduceIte,
    bind, EStateM.bind, pure, EStateM.pure]

private def step (l : Layout false) (round sub : Bool) (a b : BitVec 128)
    (i : Nat) (init : Carry 64) : Carry 64 :=
  let x := (element a i (2 * l.bits)).toNat
  let y := (element b i (2 * l.bits)).toNat
  (x, y, insert init.2.2.1 i l.bits (laneValue l round sub a b i), shifted l.bits round
      (arithmetic sub x y))

private noncomputable def body (datasize esize : Nat) (round sub_op : Bool)
    (operand1 operand2 : BitVec (2 * datasize)) (i : Int) (initial : Carry datasize) :
    SailM (ForInStep (Carry datasize)) := do
  let (_, _, result, _) := initial
  let w__0 ← (( do
    ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 i
      (2 * esize))) ) : SailM (BitVec (2 * esize)) )
  let element1 : Int := ((BitVec.toNat w__0) : Int)
  let w__1 ← (( do
    ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 i
      (2 * esize))) ) : SailM (BitVec (2 * esize)) )
  let element2 : Int := ((BitVec.toNat w__1) : Int)
  let sum : Int :=
    if (sub_op : Bool)
    then (element1 -i element2)
    else (element1 +i element2)
  let w__2 ← (( do (RShr sum esize round) ) : SailM Int )
  let sum : Int := (w__2 : Int)
  let w__3 ← (( do
    (Elem_set result i esize (Sail.BitVec.castWidth (integer_subrange sum (esize -i 1) 0)))
    ) : SailM (BitVec datasize) )
  let result := (w__3 : (BitVec datasize))
  pure (.yield (element1, element2, result, sum))

private theorem bound (l : Layout false) (i : Nat) (hi : i < l.lanes) :
    (i + 1) * (2 * l.bits) ≤ 128 := by
  have within : (i + 1) * l.bits ≤ 64 := l.srcBound i hi
  rw [← Nat.mul_left_comm]
  omega

private theorem body_run (l : Layout false) (round sub : Bool) (a b : BitVec 128)
    (i : Nat) (hi : i < l.lanes) (initial : Carry 64) (s : State) :
    body 64 l.bits round sub a b i initial s = .ok (.yield (step l round sub a b i initial)) s := by
  obtain ⟨first, second, seed, sum⟩ := initial
  have ra := element_run a i (2 * l.bits) (bound l i hi) s
  have rb := element_run b i (2 * l.bits) (bound l i hi) s
  have write := insert_run seed i l.bits (laneValue l round sub a b i) (l.srcBound i hi) s
  simp only [body, bind, EStateM.bind, Functor.map, EStateM.map, ra, rb, Sail.BitVec.castWidth_eq,
    shifted_run l.bits l.width_pos, pure, EStateM.pure]
  have laneEq : (Sail.BitVec.castWidth (integer_subrange
        (shifted l.bits round (arithmetic sub (element a i (2 * l.bits)).toNat (element b i (2 *
            l.bits)).toNat))
        ((l.bits : Int) - 1) 0) : BitVec l.bits) = laneValue l round sub a b i := by
    simp only [laneValue, lowBits]
  change EStateM.bind (Elem_set seed i l.bits (Sail.BitVec.castWidth (integer_subrange
      (shifted l.bits round (arithmetic sub (element a i (2 * l.bits)).toNat (element b i (2 *
          l.bits)).toNat))
      ((l.bits : Int) - 1) 0))) _ s = _
  rw [laneEq]
  simp only [EStateM.bind, write]
  rfl

private noncomputable def loop (datasize esize : Nat) (elements : Int) (round sub_op : Bool)
    (operand1 operand2 : BitVec (2 * datasize)) (initial : Carry datasize) : SailM (Carry
        datasize) :=
  let (element1, element2, result, sum) := initial
  (( do
      let loop_e_lower : Nat := 0
      let loop_e_upper : Int := (elements -i 1)
      (do
        let mut loop_vars := (element1, element2, result, sum)
        for e in [loop_e_lower:loop_e_upper:1]i do
          let (element1, element2, result, sum) := loop_vars
          loop_vars ← do
            let w__0 ← (( do
              ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e
                (2 * esize))) ) : SailM (BitVec (2 * esize)) )
            let element1 : Int := ((BitVec.toNat w__0) : Int)
            let w__1 ← (( do
              ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e
                (2 * esize))) ) : SailM (BitVec (2 * esize)) )
            let element2 : Int := ((BitVec.toNat w__1) : Int)
            let sum : Int :=
              if (sub_op : Bool)
              then (element1 -i element2)
              else (element1 +i element2)
            let w__2 ← (( do (RShr sum esize round) ) : SailM Int )
            let sum : Int := (w__2 : Int)
            let w__3 ← (( do
              (Elem_set result e esize (Sail.BitVec.castWidth (integer_subrange sum (esize -i 1)
                  0)))
              ) : SailM (BitVec datasize) )
            let result := (w__3 : (BitVec datasize))
            (pure ((element1, element2, result, sum)))
        (pure loop_vars)) ) : SailM (Int × Int × (BitVec datasize) × Int) )

private theorem loop_run (l : Layout false) (round sub : Bool) (a b : BitVec 128)
    (init : Carry 64) (s : State) :
    (do let v ← loop 64 l.bits l.lanes round sub a b init; pure v.2.2.1 : SailM (BitVec 64)) s =
      .ok (packedResult l round sub a b) s := by
  obtain ⟨x, y, seed, prior⟩ := init
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds l.lanes) (x, y, seed, prior) (body 64 l.bits round sub a
        b))
    (fun v => pure v)) (fun v => pure v.2.2.1) s = _
  simp only [EStateM.bind, v10RangeFoldRunN _ _ _ (body_run l round sub a b), pure, EStateM.pure]
  rw [fold_project (List.range' 0 l.lanes) (fun (v : Carry 64) => v.2.2.1) _
    (fun v i => insert v i l.bits (laneValue l round sub a b i)) (by intros; rfl)]
  exact congrArg (fun bits => EStateM.Result.ok bits s) (shape_fold_packed (.vector l) (laneValue
      l round sub a b) seed)


private noncomputable def finish (l : Layout false) (round sub high : Bool) (d : Fin 32)
    (a b : BitVec 128) (init : Carry 64) : SailM Unit := do
  let v ← loop 64 l.bits l.lanes round sub a b init
  Vpart_set d.val high.toNat 64 (Sail.BitVec.castWidth v.2.2.1)

private noncomputable def phases (l : Layout false) (round sub high : Bool) (d n m : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth (m := 128) <$> V_read n.val 128
  let b ← Sail.BitVec.castWidth (m := 128) <$> V_read m.val 128
  let seed ← Sail.BitVec.castWidth (m := 64) <$> undefined_bitvector_at (← PreSail.occLabel 3933) 64
  let x ← undefined_int_at (← PreSail.occLabel 3934) ()
  let y ← undefined_int_at (← PreSail.occLabel 3935) ()
  let prior ← undefined_int_at (← PreSail.occLabel 3936) ()
  finish l round sub high d a b (x, y, seed, prior)

private theorem finish_run (l : Layout false) (round sub high : Bool) (d : Fin 32)
    (a b : BitVec 128) (init : Carry 64) (s : State) :
    finish l round sub high d a b init s =
      V_set d.val (dataSize high) (Parts.write high d (packedResult l round sub a b) s.regs) s := by
  have ran := loop_run l round sub a b init s
  change EStateM.bind (loop 64 l.bits l.lanes round sub a b init) (fun v => pure v.2.2.1) s = _
      at ran
  cases h : loop 64 l.bits l.lanes round sub a b init s with
  | error e t => simp only [EStateM.bind, h] at ran; cases ran
  | ok v t =>
    simp only [EStateM.bind, h, pure, EStateM.pure] at ran
    obtain ⟨hv, ht⟩ := EStateM.Result.ok.inj ran
    subst t
    simp only [finish, bind, EStateM.bind, h, Sail.BitVec.castWidth_eq, hv, Parts.write_run]

private theorem phases_eq (l : Layout false) (round sub high : Bool) (d n m : Fin 32) :
    model l round sub high d n m = phases l round sub high d n m := by
  cases l <;> rfl

theorem model_run (l : Layout false) (round sub high : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (model l round sub high d n m) [3933, 3934, 3935, 3936] d
      (value l round sub high d n m) := by
  intro s
  rw [phases_eq]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      readV_run n 128 (dataSize_legal true), readV_run m 128 (dataSize_legal true), occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      value, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
    rw [finish_run] <;> rfl

end HighNarrow


def shllProg (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4800, 4801] d (WidenShiftBySize.value l l.bits false (q == 1#1) d n)

def xtnProg (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [5030, 5031] d (Narrow.value l (q == 1#1) d n)

def highNarrowProg (rnd sub : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [3933, 3934, 3935, 3936] d (HighNarrow.value l rnd sub (q == 1#1) d n m)

private noncomputable def shllModelFor (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => WidenShiftBySize.model l l.bits false (q == 1#1) d n

private noncomputable def xtnModelFor (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => Narrow.model l (q == 1#1) d n

private noncomputable def highNarrowModelFor (rnd sub : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => HighNarrow.model l rnd sub (q == 1#1) d n m

private theorem shllModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    shllModelFor size q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (shllProg size q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : wideningLayout false size with
  | none => simp only [shllModelFor, shllProg, h]; rfl
  | some l =>
    simp only [shllModelFor, shllProg, h]
    exact hVR.result_run (dataSize_legal true) (WidenShiftBySize.model_run l l.bits false (q ==
        1#1) d n)
      _ (hRdy.preparedConfig ready form.seeIndex [])

private theorem xtnModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    xtnModelFor size q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (xtnProg size q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : wideningLayout false size with
  | none => simp only [xtnModelFor, xtnProg, h]; rfl
  | some l =>
    simp only [xtnModelFor, xtnProg, h]
    exact hVR.result_run (dataSize_legal (q == 1#1)) (Narrow.model_run l (q == 1#1) d n)
      _ (hRdy.preparedConfig ready form.seeIndex [])

private theorem highNarrowModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (rnd sub : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    highNarrowModelFor rnd sub size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (highNarrowProg rnd sub size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : wideningLayout false size with
  | none => simp only [highNarrowModelFor, highNarrowProg, h]; rfl
  | some l =>
    simp only [highNarrowModelFor, highNarrowProg, h]
    exact hVR.result_run (dataSize_legal (q == 1#1))
      (HighNarrow.model_run l rnd sub (q == 1#1) d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem sizes (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have upper : x.toNat < 4 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases vals with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

private theorem widths (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)
theorem step_shll {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift
      = Form.value
      Form.shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (shllProg size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (shllModelFor_run ready size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨21, by change 21 < 43; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x2E213800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 814 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift,
      shllModelFor, WidenShiftBySize.model, wideningLayout, Layout.fromEncoding, Layout.bits,
          Layout.lanes,
      Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_xtn {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat
      = Form.value
      Form.xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (xtnProg size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (xtnModelFor_run ready size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 15 < segs.length := by change 15 < 16; decide
  let arm := segs[15].get ⟨0, by change 0 < 3; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x0E212800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 15 hseg none 1034 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat,
      xtnModelFor, Narrow.model, wideningLayout, Layout.fromEncoding, Layout.bits, Layout.lanes,
      Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_addhn {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow
      = Form.value
      Form.addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (highNarrowProg false false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (highNarrowModelFor_run ready false false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨8, by change 8 < 39; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E204000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 27 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 0#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow,
      highNarrowModelFor, HighNarrow.model, wideningLayout, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_raddhn {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow
      = Form.value
      Form.raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (highNarrowProg true false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (highNarrowModelFor_run ready true false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨9, by change 9 < 39; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E204000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 28 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 0#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow,
      highNarrowModelFor, HighNarrow.model, wideningLayout, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_rsubhn {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow
      = Form.value
      Form.rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (highNarrowProg true true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (highNarrowModelFor_run ready true true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨10, by change 10 < 39; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E206000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 29 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 1#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow,
      highNarrowModelFor, HighNarrow.model, wideningLayout, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_subhn {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow
      = Form.value
      Form.subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (highNarrowProg false true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (highNarrowModelFor_run ready false true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨11, by change 11 < 39; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E206000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 30 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 1#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow,
      highNarrowModelFor, HighNarrow.model, wideningLayout, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl


end IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
