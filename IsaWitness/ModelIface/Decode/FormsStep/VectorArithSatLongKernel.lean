/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize

/-! # `FormsStep` saturating long multiply kernel (D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatLongKernel

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]


namespace SaturatingLong

inductive Geometry : Nat → Type where
  | scalarHalf : Geometry 16
  | scalarWord : Geometry 32
  | vectorHalf (high : Bool) : Geometry 64
  | vectorWord (high : Bool) : Geometry 64

def Geometry.bits {w : Nat} : Geometry w → Nat
  | .scalarHalf | .vectorHalf _ => 16
  | .scalarWord | .vectorWord _ => 32

def Geometry.lanes {w : Nat} : Geometry w → Nat
  | .scalarHalf | .scalarWord => 1
  | .vectorHalf _ => 4
  | .vectorWord _ => 2

def Geometry.high {w : Nat} : Geometry w → Bool
  | .scalarHalf | .scalarWord => false
  | .vectorHalf b | .vectorWord b => b

def Geometry.read {w : Nat} (g : Geometry w) (n : Fin 32) (r : Regs) : BitVec w :=
  match g with
  | .scalarHalf => readV n 16 r
  | .scalarWord => readV n 32 r
  | .vectorHalf hi | .vectorWord hi => Parts.read hi n r

def selectScalar (size : BitVec 2) : Option (Geometry (8 <<< size.toNat)) :=
  match size.toNat with
  | 1 => some .scalarHalf
  | 2 => some .scalarWord
  | _ => none

def selectVector (size : BitVec 2) (high : Bool) : Option (Geometry 64) :=
  match size.toNat with
  | 1 => some (.vectorHalf high)
  | 2 => some (.vectorWord high)
  | _ => none

structure Selected (w : Nat) (indexed : Bool) where
  geometry : Geometry w
  source : if indexed then SaturatingIndex.Source geometry.bits else Fin 32

end SaturatingLong
open SaturatingLong (Geometry)

namespace LongMul

def lane {w : Nat} (g : Geometry w) (operand1 : BitVec w)
     (operand2 : BitVec w) (i : Nat) : BitVec (2 * g.bits) × Bool :=
  let x := (element operand1 i g.bits).toInt
  let y := (element operand2 i g.bits).toInt
  let product := clip (2 * g.bits) false ((2 * x) * y)
  let clipped := product
  (clipped.1, clipped.2)

def sites {w : Nat} (g : Geometry w) : List Nat :=
  [4908, 4909, 4910, 4911, 4912] ++ (List.replicate g.lanes (bareSites false)).flatten

def model {w : Nat} (g : Geometry w) (mReg : Fin 32) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd d.val w g.lanes g.bits
      mReg.val n.val g.high.toNat

end LongMul

namespace LongMulAcc

def lane {w : Nat} (g : Geometry w) (sub_op : Bool) (operand1 : BitVec w)
     (operand2 : BitVec w) (operand3 : BitVec (2 * w)) (i : Nat) : BitVec (2 * g.bits) × Bool :=
  let x := (element operand1 i g.bits).toInt
  let y := (element operand2 i g.bits).toInt
  let product := clip (2 * g.bits) false ((2 * x) * y)
  let prior := (element operand3 i (2 * g.bits)).toInt
  let accum := if sub_op then prior - product.1.toInt else prior + product.1.toInt
  let clipped := clip (2 * g.bits) false accum
  (clipped.1, product.2 || clipped.2)

def sites {w : Nat} (g : Geometry w) : List Nat :=
  [4884, 4885, 4886, 4887, 4888, 4889,
      4890] ++ (List.replicate g.lanes (bareSites false ++ bareSites false)).flatten

def model {w : Nat} (g : Geometry w) (sub_op : Bool) (mReg : Fin 32) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd d.val w g.lanes g.bits
      mReg.val n.val g.high.toNat sub_op

end LongMulAcc

namespace LongMulIndexed

def lane {w : Nat} (g : Geometry w) (operand1 : BitVec w)
     (element2 : Int) (i : Nat) : BitVec (2 * g.bits) × Bool :=
  let x := (element operand1 i g.bits).toInt
  let y := element2
  let product := clip (2 * g.bits) false ((2 * x) * y)
  let clipped := product
  (clipped.1, clipped.2)

def sites {w : Nat} (g : Geometry w) : List Nat :=
  [4913, 4914, 4915, 4916] ++ (List.replicate g.lanes (bareSites false)).flatten

def model {w : Nat} (g : Geometry w) (source : SaturatingIndex.Source g.bits)
    (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd d.val w g.lanes g.bits
      (dataSize source.wide) source.index source.register.val n.val g.high.toNat

end LongMulIndexed

namespace LongMulAccIndexed

def lane {w : Nat} (g : Geometry w) (sub_op : Bool) (operand1 : BitVec w)
     (element2 : Int) (operand3 : BitVec (2 * w)) (i : Nat) : BitVec (2 * g.bits) × Bool :=
  let x := (element operand1 i g.bits).toInt
  let y := element2
  let product := clip (2 * g.bits) false ((2 * x) * y)
  let prior := (element operand3 i (2 * g.bits)).toInt
  let accum := if sub_op then prior - product.1.toInt else prior + product.1.toInt
  let clipped := clip (2 * g.bits) false accum
  (clipped.1, product.2 || clipped.2)

def sites {w : Nat} (g : Geometry w) : List Nat :=
  [4870, 4871, 4872, 4873, 4874,
      4875] ++ (List.replicate g.lanes (bareSites false ++ bareSites false)).flatten

def model {w : Nat} (g : Geometry w) (sub_op : Bool) (source : SaturatingIndex.Source g.bits)
    (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd d.val w g.lanes
      g.bits (dataSize source.wide) source.index source.register.val n.val g.high.toNat sub_op

end LongMulAccIndexed



namespace SaturatingLong

def Geometry.output {w : Nat} (g : Geometry w) : LaneShape (2 * w) where
  bits := 2 * g.bits
  lanes := g.lanes
  positive := by cases g <;> simp [Geometry.bits, Geometry.lanes]
  covers := by cases g <;> simp [Geometry.bits, Geometry.lanes]
  legal := by unfold Width; cases g <;> simp [Geometry.bits, Geometry.lanes]

theorem Geometry.inputBound {w : Nat} (g : Geometry w) (i : Nat) (hi : i < g.lanes) :
    (i + 1) * g.bits ≤ w := by
  have h := Nat.mul_le_mul_right g.bits (Nat.succ_le_of_lt hi)
  have covered : g.lanes * g.bits = w := by cases g <;> simp [Geometry.bits, Geometry.lanes]
  rw [covered] at h
  exact h

theorem Geometry.read_run {w : Nat} (g : Geometry w) (n : Fin 32) (s : State) :
    Vpart_read n.val g.high.toNat w s = .ok (g.read n s.regs) s := by
  have range : (((n.val : Int) ≥b 0) && ((n.val : Int) ≤b 31)) = true := by
    have bound := n.isLt
    simp [GE.ge]
    omega
  have h16 : Width 16 := by unfold Width; decide
  have h32 : Width 32 := by unfold Width; decide
  cases g with
  | vectorHalf high | vectorWord high => exact Parts.read_run high n s
  | scalarHalf =>
    simp (config := {decide :=
        true}) only [Vpart_read, Geometry.high, Geometry.read, range, ArmFull.assert,
      PreSail.assert, bind, EStateM.bind, pure, EStateM.pure, Functor.map, EStateM.map,
      readV_run n 16 h16, Sail.BitVec.castWidth_eq, ↓reduceIte] <;> rfl
  | scalarWord =>
    simp (config := {decide :=
        true}) only [Vpart_read, Geometry.high, Geometry.read, range, ArmFull.assert,
      PreSail.assert, bind, EStateM.bind, pure, EStateM.pure, Functor.map, EStateM.map,
      readV_run n 32 h32, Sail.BitVec.castWidth_eq, ↓reduceIte] <;> rfl

theorem halfBound (h l m : BitVec 1) :
    (((h +++ l) +++ m).toNat + 1) * 16 ≤ dataSize (h == 1#1) := by
  rcases bit1_cases h with rfl | rfl <;> rcases bit1_cases l with rfl | rfl <;>
    rcases bit1_cases m with rfl | rfl <;> decide

theorem wordBound (h l : BitVec 1) :
    ((h +++ l).toNat + 1) * 32 ≤ dataSize (h == 1#1) := by
  rcases bit1_cases h with rfl | rfl <;> rcases bit1_cases l with rfl | rfl <;> decide

def selectIndexScalar (size : BitVec 2) (h l m : BitVec 1) (rm : BitVec 4) :
    Option (Selected (8 <<< size.toNat) true) :=
  match size.toNat with
  | 1 =>
    let reg := 0#1 +++ rm
    some ⟨.scalarHalf, ⟨h == 1#1, ((h +++ l) +++ m).toNat, halfBound h l m, ⟨reg.toNat, reg.isLt⟩⟩⟩
  | 2 =>
    let reg := m +++ rm
    some ⟨.scalarWord, ⟨h == 1#1, (h +++ l).toNat, wordBound h l, ⟨reg.toNat, reg.isLt⟩⟩⟩
  | _ => none

def selectIndexVector (size : BitVec 2) (high : Bool) (h l m : BitVec 1) (rm : BitVec 4) :
    Option (Selected 64 true) :=
  match size.toNat with
  | 1 =>
    let reg := 0#1 +++ rm
    some ⟨.vectorHalf high, ⟨h == 1#1, ((h +++ l) +++ m).toNat, halfBound h l m, ⟨reg.toNat,
        reg.isLt⟩⟩⟩
  | 2 =>
    let reg := m +++ rm
    some ⟨.vectorWord high, ⟨h == 1#1, (h +++ l).toNat, wordBound h l, ⟨reg.toNat, reg.isLt⟩⟩⟩
  | _ => none

end SaturatingLong
open SaturatingLong (Geometry)

namespace LongMul

private abbrev Carry (esize datasize : Nat) :=
    Int × Int × BitVec (2 * esize) × BitVec (2 * datasize) × Bool

private def step {w : Nat} (g : Geometry w) (operand1 : BitVec w)
     (operand2 : BitVec w)
    (acc : Carry g.bits w) (i : Nat) : Carry g.bits w :=
  let x := (element operand1 i g.bits).toInt
  let y := (element operand2 i g.bits).toInt
  let product := clip (2 * g.bits) false ((2 * x) * y)
  let clipped := product
  (x, y, product.1, insert acc.2.2.2.1 i (2 * g.bits) clipped.1, clipped.2)

private def body (datasize esize : Nat) (operand1 : BitVec datasize)
     (operand2 : BitVec datasize) (e : Int) (acc : Carry esize datasize) :
    SailM (ForInStep (Carry esize datasize)) := do
  let (_, _, _, result, _) := acc
  let next ← do
    let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let element1 : Int := ((BitVec.toInt w__0) : Int)
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
      (BitVec esize) )
    let element2 : Int := ((BitVec.toInt w__1) : Int)
    let w__2 ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ
        ((2 *i element1) *i element2) ((2 * esize)))) ) : SailM
      ((BitVec (2 * esize)) × Bool) )
    let (tup__0, tup__1) := (w__2 : ((BitVec (2 * esize)) × Bool))
    let product : (BitVec (2 * esize)) := tup__0
    let sat : Bool := tup__1
    let w__3 ← (( do
      (Elem_set result e ((2 * esize))
        (Sail.BitVec.castWidth product)) ) : SailM (BitVec (2 * datasize)) )
    let result := (w__3 : (BitVec (2 * datasize)))
    if (sat : Bool)
    then
      (do
        let w__4 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
        writeReg Register.FPSR (Sail.BitVec.updateSubrange w__4 27 27 1#1))
    else (pure (()))
    (pure ((element1, element2, product, result, sat)))
  pure (.yield next)

private theorem body_run {w : Nat} (g : Geometry w) (operand1 : BitVec w)
     (operand2 : BitVec w)
    (i : Nat) (hi : i < g.lanes) (acc : Carry g.bits w) (s : State) :
    body w g.bits operand1 operand2 i acc s =
      .ok (.yield (step g operand1 operand2 acc i))
        (mark (lane g operand1 operand2 i).2 (BtiStep.bumpsState (bareSites false) s)) := by
  have fit := g.inputBound i hi
  have wideFit : (i + 1) * (2 * g.bits) ≤ 2 * w := g.output.inBounds i hi
  simp only [body, step, lane, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand1 i g.bits fit, element_run operand2 i g.bits fit, Sail.BitVec.castWidth_eq,
    signedSat_run, insert_run acc.2.2.2.1 i (2 * g.bits) _ wideFit, pure, EStateM.pure,
    Bool.false_eq_true, Bool.true_eq, ↓reduceIte] <;>
    repeat' (first | rfl | split <;> rename_i h <;> simp only [mark, h, ↓reduceIte])

private def loop (datasize esize : Nat) (elements : Int) (operand1 : BitVec datasize)
     (operand2 : BitVec datasize) (element1 : Int) (element2 : Int) (product : BitVec
         (2 * esize)) (result : BitVec (2 * datasize)) (sat : Bool) : SailM
         (Carry esize datasize) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, product, result, sat)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, product, result, sat) := loop_vars
        loop_vars ← do
          let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
            (BitVec esize) )
          let element1 : Int := ((BitVec.toInt w__0) : Int)
          let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
            (BitVec esize) )
          let element2 : Int := ((BitVec.toInt w__1) : Int)
          let w__2 ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ
              ((2 *i element1) *i element2) ((2 * esize)))) ) : SailM
            ((BitVec (2 * esize)) × Bool) )
          let (tup__0, tup__1) := (w__2 : ((BitVec (2 * esize)) × Bool))
          let product : (BitVec (2 * esize)) := tup__0
          let sat : Bool := tup__1
          let w__3 ← (( do
            (Elem_set result e ((2 * esize))
              (Sail.BitVec.castWidth product)) ) : SailM (BitVec (2 * datasize)) )
          let result := (w__3 : (BitVec (2 * datasize)))
          if (sat : Bool)
          then
            (do
              let w__4 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
              writeReg Register.FPSR (Sail.BitVec.updateSubrange w__4 27 27 1#1))
          else (pure (()))
          (pure ((element1, element2, product, result, sat)))
      (pure loop_vars)) ) : SailM
    (Int × Int × (BitVec (2 * esize)) × (BitVec (2 * datasize)) × Bool) )

private theorem loop_run {w : Nat} (g : Geometry w) (operand1 : BitVec w)
     (operand2 : BitVec w)
    (acc : Carry g.bits w) (s : State) :
    (let (element1, element2, product, result, sat) :=
        acc; loop w g.bits g.lanes operand1 operand2 element1 element2 product result sat) s =
      .ok ((List.range' 0 g.lanes).foldl (step g operand1 operand2) acc)
        (mark (pack g.output (lane g operand1 operand2)).2
          (BtiStep.bumpsState (List.replicate g.lanes (bareSites false)).flatten s)) := by
  rcases acc with ⟨element1, element2, product, result, sat⟩
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (element1, element2, product, result, sat)
      (body w g.bits operand1 operand2)) (fun v => pure v) s = _
  simp only [EStateM.bind, satForIn_run _ _ _ _ _ (body_run g operand1 operand2),
    pure, EStateM.pure, pack, Geometry.output]

private theorem project {w : Nat} (g : Geometry w) (operand1 : BitVec w)
     (operand2 : BitVec w) (acc : Carry g.bits w) :
    ((List.range' 0 g.lanes).foldl (step g operand1 operand2) acc).2.2.2.1 =
      (pack g.output (lane g operand1 operand2)).1 :=
  pack_project g.output (·.2.2.2.1) (step g operand1 operand2)
    (lane g operand1 operand2) (fun _ _ => rfl) acc

def value {w : Nat} (g : Geometry w) (mReg : Fin 32) (d n : Fin 32) (r : Regs) : BitVec
    (2 * w) × Bool :=
  pack g.output (lane g (g.read n r) (g.read mReg r))

private def phases {w : Nat} (g : Geometry w) (mReg : Fin 32) (dst src : Fin 32) : SailM Unit := do
  let datasize := w
  let esize := g.bits
  let d := dst.val
  let n := src.val
  let part := g.high.toNat
  let m := mReg.val
  (CheckFPAdvSIMDEnabled64 ())
  let operand1 ← (( do ((Sail.BitVec.castWidth ) <$> (Vpart_read n part datasize)) ) : SailM
    (BitVec datasize) )
  let operand2 ← (( do ((Sail.BitVec.castWidth ) <$> (Vpart_read m part datasize)) ) : SailM
    (BitVec datasize) )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4908)
      ((2 * datasize)))) ) : SailM (BitVec (2 * datasize)) )
  let element1 ← (( do (undefined_int_at (← occLabel 4909) ()) ) : SailM Int )
  let element2 ← (( do (undefined_int_at (← occLabel 4910) ()) ) : SailM Int )
  let product ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4911)
      ((2 * esize)))) ) : SailM (BitVec (2 * esize)) )
  let sat ← (( do (undefined_bool_at (← occLabel 4912) ()) ) : SailM Bool )
  let (element1, element2, product, result,
      sat) ← loop w g.bits g.lanes operand1 operand2 element1 element2 product result sat
  V_set d (2 * w) (Sail.BitVec.castWidth result)

theorem model_run {w : Nat} (g : Geometry w) (mReg : Fin 32) (d n : Fin 32) :
    SatResultEquation (model g mReg d n) (sites g) d (value g mReg d n) := by
  intro s
  have exactModel : model g mReg d n = phases g mReg d n := by
    cases g <;> rfl
  rw [exactModel]
  have read (i : Fin 32) (u : State) := g.read_run i u
  have runs (operand1 : BitVec w) (operand2 : BitVec w)
      (element1 : Int) (element2 : Int) (product : BitVec (2 * g.bits)) (result : BitVec (2 * w))
          (sat : Bool) (u : State) :=
    loop_run g operand1 operand2 (element1, element2, product, result, sat) u
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      read, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, runs, project, value,
          SaturatingIndex.sourceValue,
      sites, bumps_append] <;> rfl

end LongMul

namespace LongMulAcc

private abbrev Carry (esize datasize : Nat) :=
    Int × Int × Int × BitVec (2 * esize) × BitVec (2 * datasize) × Bool × Bool

private def step {w : Nat} (g : Geometry w) (sub_op : Bool) (operand1 : BitVec w)
     (operand2 : BitVec w) (operand3 : BitVec (2 * w))
    (acc : Carry g.bits w) (i : Nat) : Carry g.bits w :=
  let x := (element operand1 i g.bits).toInt
  let y := (element operand2 i g.bits).toInt
  let product := clip (2 * g.bits) false ((2 * x) * y)
  let prior := (element operand3 i (2 * g.bits)).toInt
  let accum := if sub_op then prior - product.1.toInt else prior + product.1.toInt
  let clipped := clip (2 * g.bits) false accum
  (accum, x, y, product.1, insert acc.2.2.2.2.1 i (2 * g.bits) clipped.1, product.2, clipped.2)

private def body (datasize esize : Nat) (sub_op : Bool) (operand1 : BitVec datasize)
     (operand2 : BitVec datasize) (operand3 : BitVec (2 * datasize)) (e : Int)
         (acc : Carry esize datasize) :
    SailM (ForInStep (Carry esize datasize)) := do
  let (_, _, _, _, result, _, _) := acc
  let next ← do
    let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let element1 : Int := ((BitVec.toInt w__0) : Int)
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
      (BitVec esize) )
    let element2 : Int := ((BitVec.toInt w__1) : Int)
    let w__2 ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ
        ((2 *i element1) *i element2) ((2 * esize)))) ) : SailM
      ((BitVec (2 * esize)) × Bool) )
    let (tup__0, tup__1) := (w__2 : ((BitVec (2 * esize)) × Bool))
    let product : (BitVec (2 * esize)) := tup__0
    let sat1 : Bool := tup__1
    let accum ← (( do
      if (sub_op : Bool)
      then
        (do
          let w__3 ← (( do
            ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e
              ((2 * esize)))) ) : SailM (BitVec (2 * esize)) )
          let accum : Int := (((BitVec.toInt w__3) -i (BitVec.toInt product)) : Int)
          (pure (accum)))
      else
        (do
          let w__4 ← (( do
            ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e
              ((2 * esize)))) ) : SailM (BitVec (2 * esize)) )
          let accum : Int := (((BitVec.toInt w__4) +i (BitVec.toInt product)) : Int)
          (pure (accum))) ) : SailM Int )
    let (__tup_0, __tup_1) ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ accum
        ((2 * esize)))) ) : SailM ((BitVec (2 * esize)) × Bool) )
    let w__5 ← (( do
      (Elem_set result e ((2 * esize))
        (Sail.BitVec.castWidth __tup_0)) ) : SailM (BitVec (2 * datasize)) )
    let result := (w__5 : (BitVec (2 * datasize)))
    let sat2 : Bool := __tup_1
    if ((sat1 || sat2) : Bool)
    then
      (do
        let w__6 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
        writeReg Register.FPSR (Sail.BitVec.updateSubrange w__6 27 27 1#1))
    else (pure (()))
    (pure ((accum, element1, element2, product, result, sat1, sat2)))
  pure (.yield next)

private theorem body_run {w : Nat} (g : Geometry w) (sub_op : Bool) (operand1 : BitVec w)
     (operand2 : BitVec w) (operand3 : BitVec (2 * w))
    (i : Nat) (hi : i < g.lanes) (acc : Carry g.bits w) (s : State) :
    body w g.bits sub_op operand1 operand2 operand3 i acc s =
      .ok (.yield (step g sub_op operand1 operand2 operand3 acc i))
        (mark (lane g sub_op operand1 operand2 operand3 i).2 (BtiStep.bumpsState
          (bareSites false ++ bareSites false) s)) := by
  have fit := g.inputBound i hi
  have wideFit : (i + 1) * (2 * g.bits) ≤ 2 * w := g.output.inBounds i hi
  cases sub_op <;>
  simp only [body, step, lane, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand1 i g.bits fit, element_run operand2 i g.bits fit,
        element_run operand3 i (2 * g.bits) wideFit, bumps_append, Sail.BitVec.castWidth_eq,
    signedSat_run, insert_run acc.2.2.2.2.1 i (2 * g.bits) _ wideFit, pure, EStateM.pure,
    Bool.false_eq_true, Bool.true_eq, ↓reduceIte] <;>
    repeat' (first | rfl | split <;> rename_i h <;> simp only [mark, h, ↓reduceIte])

private def loop (datasize esize : Nat) (elements : Int) (sub_op : Bool)
    (operand1 : BitVec datasize)
     (operand2 : BitVec datasize) (operand3 : BitVec (2 * datasize)) (accum : Int)
         (element1 : Int) (element2 : Int) (product : BitVec (2 * esize)) (result : BitVec
         (2 * datasize)) (sat1 : Bool) (sat2 : Bool) : SailM (Carry esize datasize) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (accum, element1, element2, product, result, sat1, sat2)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (accum, element1, element2, product, result, sat1, sat2) := loop_vars
        loop_vars ← do
          let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
            (BitVec esize) )
          let element1 : Int := ((BitVec.toInt w__0) : Int)
          let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
            (BitVec esize) )
          let element2 : Int := ((BitVec.toInt w__1) : Int)
          let w__2 ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ
              ((2 *i element1) *i element2) ((2 * esize)))) ) : SailM
            ((BitVec (2 * esize)) × Bool) )
          let (tup__0, tup__1) := (w__2 : ((BitVec (2 * esize)) × Bool))
          let product : (BitVec (2 * esize)) := tup__0
          let sat1 : Bool := tup__1
          let accum ← (( do
            if (sub_op : Bool)
            then
              (do
                let w__3 ← (( do
                  ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e
                    ((2 * esize)))) ) : SailM (BitVec (2 * esize)) )
                let accum : Int := (((BitVec.toInt w__3) -i (BitVec.toInt product)) : Int)
                (pure (accum)))
            else
              (do
                let w__4 ← (( do
                  ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e
                    ((2 * esize)))) ) : SailM (BitVec (2 * esize)) )
                let accum : Int := (((BitVec.toInt w__4) +i (BitVec.toInt product)) : Int)
                (pure (accum))) ) : SailM Int )
          let (__tup_0, __tup_1) ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ accum
              ((2 * esize)))) ) : SailM ((BitVec (2 * esize)) × Bool) )
          let w__5 ← (( do
            (Elem_set result e ((2 * esize))
              (Sail.BitVec.castWidth __tup_0)) ) : SailM (BitVec (2 * datasize)) )
          let result := (w__5 : (BitVec (2 * datasize)))
          let sat2 : Bool := __tup_1
          if ((sat1 || sat2) : Bool)
          then
            (do
              let w__6 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
              writeReg Register.FPSR (Sail.BitVec.updateSubrange w__6 27 27 1#1))
          else (pure (()))
          (pure ((accum, element1, element2, product, result, sat1, sat2)))
      (pure loop_vars)) ) : SailM
    (Int × Int × Int × (BitVec (2 * esize)) × (BitVec (2 * datasize)) × Bool × Bool) )

private theorem loop_run {w : Nat} (g : Geometry w) (sub_op : Bool) (operand1 : BitVec w)
     (operand2 : BitVec w) (operand3 : BitVec (2 * w))
    (acc : Carry g.bits w) (s : State) :
    (let (accum, element1, element2, product, result, sat1, sat2) :=
        acc; loop w g.bits g.lanes sub_op operand1 operand2 operand3 accum element1 element2
        product result sat1 sat2) s =
      .ok ((List.range' 0 g.lanes).foldl (step g sub_op operand1 operand2 operand3) acc)
        (mark (pack g.output (lane g sub_op operand1 operand2 operand3)).2
          (BtiStep.bumpsState (List.replicate g.lanes
          (bareSites false ++ bareSites false)).flatten s)) := by
  rcases acc with ⟨accum, element1, element2, product, result, sat1, sat2⟩
  change EStateM.bind
    (forIn (m :=
        SailM) (RangeFold.bounds g.lanes) (accum, element1, element2, product, result, sat1, sat2)
      (body w g.bits sub_op operand1 operand2 operand3)) (fun v => pure v) s = _
  simp only [EStateM.bind, satForIn_run _ _ _ _ _ (body_run g sub_op operand1 operand2 operand3),
    pure, EStateM.pure, pack, Geometry.output]

private theorem project {w : Nat} (g : Geometry w) (sub_op : Bool) (operand1 : BitVec w)
     (operand2 : BitVec w) (operand3 : BitVec (2 * w)) (acc : Carry g.bits w) :
    ((List.range' 0 g.lanes).foldl (step g sub_op operand1 operand2 operand3) acc).2.2.2.2.1 =
      (pack g.output (lane g sub_op operand1 operand2 operand3)).1 :=
  pack_project g.output (·.2.2.2.2.1) (step g sub_op operand1 operand2 operand3)
    (lane g sub_op operand1 operand2 operand3) (fun _ _ => rfl) acc

def value {w : Nat} (g : Geometry w) (sub_op : Bool) (mReg : Fin 32) (d n : Fin 32)
    (r : Regs) : BitVec (2 * w) × Bool :=
  pack g.output (lane g sub_op (g.read n r) (g.read mReg r) (readV d (2 * w) r))

private def phases {w : Nat} (g : Geometry w) (sub_op : Bool) (mReg : Fin 32)
    (dst src : Fin 32) : SailM Unit := do
  let datasize := w
  let esize := g.bits
  let d := dst.val
  let n := src.val
  let part := g.high.toNat
  let m := mReg.val
  (CheckFPAdvSIMDEnabled64 ())
  let operand1 ← (( do ((Sail.BitVec.castWidth ) <$> (Vpart_read n part datasize)) ) : SailM
    (BitVec datasize) )
  let operand2 ← (( do ((Sail.BitVec.castWidth ) <$> (Vpart_read m part datasize)) ) : SailM
    (BitVec datasize) )
  let operand3 ← (( do
    ((Sail.BitVec.castWidth ) <$> (V_read d ((2 * datasize)))) ) : SailM
    (BitVec (2 * datasize)) )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4884)
      ((2 * datasize)))) ) : SailM (BitVec (2 * datasize)) )
  let element1 ← (( do (undefined_int_at (← occLabel 4885) ()) ) : SailM Int )
  let element2 ← (( do (undefined_int_at (← occLabel 4886) ()) ) : SailM Int )
  let product ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4887)
      ((2 * esize)))) ) : SailM (BitVec (2 * esize)) )
  let accum ← (( do (undefined_int_at (← occLabel 4888) ()) ) : SailM Int )
  let sat1 ← (( do (undefined_bool_at (← occLabel 4889) ()) ) : SailM Bool )
  let sat2 ← (( do (undefined_bool_at (← occLabel 4890) ()) ) : SailM Bool )
  let (accum, element1, element2, product, result, sat1,
      sat2) ← loop w g.bits g.lanes sub_op operand1 operand2 operand3 accum element1 element2
      product result sat1 sat2
  V_set d (2 * w) (Sail.BitVec.castWidth result)

theorem model_run {w : Nat} (g : Geometry w) (sub_op : Bool) (mReg : Fin 32) (d n : Fin 32) :
    SatResultEquation (model g sub_op mReg d n) (sites g) d (value g sub_op mReg d n) := by
  intro s
  have exactModel : model g sub_op mReg d n = phases g sub_op mReg d n := by
    cases g <;> rfl
  rw [exactModel]
  have read (i : Fin 32) (u : State) := g.read_run i u
  have readDst (u : State) := readV_run d (2 * w) g.output.legal u
  have runs (operand1 : BitVec w) (operand2 : BitVec w) (operand3 : BitVec (2 * w))
      (accum : Int) (element1 : Int) (element2 : Int) (product : BitVec (2 * g.bits))
          (result : BitVec (2 * w)) (sat1 : Bool) (sat2 : Bool) (u : State) :=
    loop_run g sub_op operand1 operand2 operand3 (accum, element1, element2, product, result,
        sat1, sat2) u
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      read, readDst, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, runs, project, value,
          SaturatingIndex.sourceValue,
      sites, bumps_append] <;> rfl

end LongMulAcc

namespace LongMulIndexed

private abbrev Carry (esize datasize : Nat) :=
    Int × BitVec (2 * esize) × BitVec (2 * datasize) × Bool

private def step {w : Nat} (g : Geometry w) (operand1 : BitVec w)
     (element2 : Int)
    (acc : Carry g.bits w) (i : Nat) : Carry g.bits w :=
  let x := (element operand1 i g.bits).toInt
  let y := element2
  let product := clip (2 * g.bits) false ((2 * x) * y)
  let clipped := product
  (x, product.1, insert acc.2.2.1 i (2 * g.bits) clipped.1, clipped.2)

private def body (datasize esize : Nat) (operand1 : BitVec datasize)
     (element2 : Int) (e : Int) (acc : Carry esize datasize) :
    SailM (ForInStep (Carry esize datasize)) := do
  let (_, _, result, _) := acc
  let next ← do
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let element1 : Int := ((BitVec.toInt w__1) : Int)
    let w__2 ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ
        ((2 *i element1) *i element2) ((2 * esize)))) ) : SailM
      ((BitVec (2 * esize)) × Bool) )
    let (tup__0, tup__1) := (w__2 : ((BitVec (2 * esize)) × Bool))
    let product : (BitVec (2 * esize)) := tup__0
    let sat : Bool := tup__1
    let w__3 ← (( do
      (Elem_set result e ((2 * esize))
        (Sail.BitVec.castWidth product)) ) : SailM (BitVec (2 * datasize)) )
    let result := (w__3 : (BitVec (2 * datasize)))
    if (sat : Bool)
    then
      (do
        let w__4 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
        writeReg Register.FPSR (Sail.BitVec.updateSubrange w__4 27 27 1#1))
    else (pure (()))
    (pure ((element1, product, result, sat)))
  pure (.yield next)

private theorem body_run {w : Nat} (g : Geometry w) (operand1 : BitVec w)
     (element2 : Int)
    (i : Nat) (hi : i < g.lanes) (acc : Carry g.bits w) (s : State) :
    body w g.bits operand1 element2 i acc s =
      .ok (.yield (step g operand1 element2 acc i))
        (mark (lane g operand1 element2 i).2 (BtiStep.bumpsState (bareSites false) s)) := by
  have fit := g.inputBound i hi
  have wideFit : (i + 1) * (2 * g.bits) ≤ 2 * w := g.output.inBounds i hi
  simp only [body, step, lane, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand1 i g.bits fit, Sail.BitVec.castWidth_eq,
    signedSat_run, insert_run acc.2.2.1 i (2 * g.bits) _ wideFit, pure, EStateM.pure,
    Bool.false_eq_true, Bool.true_eq, ↓reduceIte] <;>
    repeat' (first | rfl | split <;> rename_i h <;> simp only [mark, h, ↓reduceIte])

private def loop (datasize esize : Nat) (elements : Int) (operand1 : BitVec datasize)
     (element2 : Int) (element1 : Int) (product : BitVec (2 * esize)) (result : BitVec
         (2 * datasize)) (sat : Bool) : SailM (Carry esize datasize) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, product, result, sat)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, product, result, sat) := loop_vars
        loop_vars ← do
          let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
            (BitVec esize) )
          let element1 : Int := ((BitVec.toInt w__1) : Int)
          let w__2 ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ
              ((2 *i element1) *i element2) ((2 * esize)))) ) : SailM
            ((BitVec (2 * esize)) × Bool) )
          let (tup__0, tup__1) := (w__2 : ((BitVec (2 * esize)) × Bool))
          let product : (BitVec (2 * esize)) := tup__0
          let sat : Bool := tup__1
          let w__3 ← (( do
            (Elem_set result e ((2 * esize))
              (Sail.BitVec.castWidth product)) ) : SailM (BitVec (2 * datasize)) )
          let result := (w__3 : (BitVec (2 * datasize)))
          if (sat : Bool)
          then
            (do
              let w__4 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
              writeReg Register.FPSR (Sail.BitVec.updateSubrange w__4 27 27 1#1))
          else (pure (()))
          (pure ((element1, product, result, sat)))
      (pure loop_vars)) ) : SailM (Int × (BitVec (2 * esize)) × (BitVec (2 * datasize)) × Bool) )

private theorem loop_run {w : Nat} (g : Geometry w) (operand1 : BitVec w)
     (element2 : Int)
    (acc : Carry g.bits w) (s : State) :
    (let (element1, product, result, sat) :=
        acc; loop w g.bits g.lanes operand1 element2 element1 product result sat) s =
      .ok ((List.range' 0 g.lanes).foldl (step g operand1 element2) acc)
        (mark (pack g.output (lane g operand1 element2)).2
          (BtiStep.bumpsState (List.replicate g.lanes (bareSites false)).flatten s)) := by
  rcases acc with ⟨element1, product, result, sat⟩
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (element1, product, result, sat)
      (body w g.bits operand1 element2)) (fun v => pure v) s = _
  simp only [EStateM.bind, satForIn_run _ _ _ _ _ (body_run g operand1 element2),
    pure, EStateM.pure, pack, Geometry.output]

private theorem project {w : Nat} (g : Geometry w) (operand1 : BitVec w)
     (element2 : Int) (acc : Carry g.bits w) :
    ((List.range' 0 g.lanes).foldl (step g operand1 element2) acc).2.2.1 =
      (pack g.output (lane g operand1 element2)).1 :=
  pack_project g.output (·.2.2.1) (step g operand1 element2)
    (lane g operand1 element2) (fun _ _ => rfl) acc

def value {w : Nat} (g : Geometry w) (source : SaturatingIndex.Source g.bits) (d n : Fin 32)
    (r : Regs) : BitVec (2 * w) × Bool :=
  pack g.output (lane g (g.read n r) (SaturatingIndex.sourceValue source r))

private def phases {w : Nat} (g : Geometry w) (source : SaturatingIndex.Source g.bits)
    (dst src : Fin 32) : SailM Unit := do
  let datasize := w
  let esize := g.bits
  let d := dst.val
  let n := src.val
  let part := g.high.toNat
  let idxdsize := dataSize source.wide
  let index := source.index
  let m := source.register.val
  (CheckFPAdvSIMDEnabled64 ())
  let operand1 ← (( do ((Sail.BitVec.castWidth ) <$> (Vpart_read n part datasize)) ) : SailM
    (BitVec datasize) )
  let operand2 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read m idxdsize)) ) : SailM
    (BitVec idxdsize) )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4913)
      ((2 * datasize)))) ) : SailM (BitVec (2 * datasize)) )
  let element1 ← (( do (undefined_int_at (← occLabel 4914) ()) ) : SailM Int )
  let product ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4915)
      ((2 * esize)))) ) : SailM (BitVec (2 * esize)) )
  let sat ← (( do (undefined_bool_at (← occLabel 4916) ()) ) : SailM Bool )
  let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 index esize)) ) : SailM
    (BitVec esize) )
  let element2 : Int := (BitVec.toInt w__0)
  let (element1, product, result,
      sat) ← loop w g.bits g.lanes operand1 element2 element1 product result sat
  V_set d (2 * w) (Sail.BitVec.castWidth result)

theorem model_run {w : Nat} (g : Geometry w) (source : SaturatingIndex.Source g.bits)
    (d n : Fin 32) :
    SatResultEquation (model g source d n) (sites g) d (value g source d n) := by
  intro s
  have exactModel : model g source d n = phases g source d n := by
    cases g <;> rfl
  rw [exactModel]
  have read (i : Fin 32) (u : State) := g.read_run i u
  have readIndex (u : State) :=
    readV_run source.register (dataSize source.wide) (dataSize_legal source.wide) u
  have elemIndex (r : Regs) (u : State) :=
    element_run (readV source.register (dataSize source.wide) r) source.index g.bits source.within u
  have runs (operand1 : BitVec w) (element2 : Int)
      (element1 : Int) (product : BitVec (2 * g.bits)) (result : BitVec (2 * w)) (sat : Bool)
          (u : State) :=
    loop_run g operand1 element2 (element1, product, result, sat) u
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      read, readIndex, elemIndex, occLabel_run, PreSail.undefined_bitvector_at,
          PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, runs, project, value,
          SaturatingIndex.sourceValue,
      sites, bumps_append] <;> rfl

end LongMulIndexed

namespace LongMulAccIndexed

private abbrev Carry (esize datasize : Nat) :=
    Int × Int × BitVec (2 * esize) × BitVec (2 * datasize) × Bool × Bool

private def step {w : Nat} (g : Geometry w) (sub_op : Bool) (operand1 : BitVec w)
     (element2 : Int) (operand3 : BitVec (2 * w))
    (acc : Carry g.bits w) (i : Nat) : Carry g.bits w :=
  let x := (element operand1 i g.bits).toInt
  let y := element2
  let product := clip (2 * g.bits) false ((2 * x) * y)
  let prior := (element operand3 i (2 * g.bits)).toInt
  let accum := if sub_op then prior - product.1.toInt else prior + product.1.toInt
  let clipped := clip (2 * g.bits) false accum
  (accum, x, product.1, insert acc.2.2.2.1 i (2 * g.bits) clipped.1, product.2, clipped.2)

private def body (datasize esize : Nat) (sub_op : Bool) (operand1 : BitVec datasize)
     (element2 : Int) (operand3 : BitVec (2 * datasize)) (e : Int) (acc : Carry esize datasize) :
    SailM (ForInStep (Carry esize datasize)) := do
  let (_, _, _, result, _, _) := acc
  let next ← do
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let element1 : Int := ((BitVec.toInt w__1) : Int)
    let w__2 ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ
        ((2 *i element1) *i element2) ((2 * esize)))) ) : SailM
      ((BitVec (2 * esize)) × Bool) )
    let (tup__0, tup__1) := (w__2 : ((BitVec (2 * esize)) × Bool))
    let product : (BitVec (2 * esize)) := tup__0
    let sat1 : Bool := tup__1
    let accum ← (( do
      if (sub_op : Bool)
      then
        (do
          let w__3 ← (( do
            ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e
              ((2 * esize)))) ) : SailM (BitVec (2 * esize)) )
          let accum : Int := (((BitVec.toInt w__3) -i (BitVec.toInt product)) : Int)
          (pure (accum)))
      else
        (do
          let w__4 ← (( do
            ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e
              ((2 * esize)))) ) : SailM (BitVec (2 * esize)) )
          let accum : Int := (((BitVec.toInt w__4) +i (BitVec.toInt product)) : Int)
          (pure (accum))) ) : SailM Int )
    let (__tup_0, __tup_1) ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ accum
        ((2 * esize)))) ) : SailM ((BitVec (2 * esize)) × Bool) )
    let w__5 ← (( do
      (Elem_set result e ((2 * esize))
        (Sail.BitVec.castWidth __tup_0)) ) : SailM (BitVec (2 * datasize)) )
    let result := (w__5 : (BitVec (2 * datasize)))
    let sat2 : Bool := __tup_1
    if ((sat1 || sat2) : Bool)
    then
      (do
        let w__6 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
        writeReg Register.FPSR (Sail.BitVec.updateSubrange w__6 27 27 1#1))
    else (pure (()))
    (pure ((accum, element1, product, result, sat1, sat2)))
  pure (.yield next)

private theorem body_run {w : Nat} (g : Geometry w) (sub_op : Bool) (operand1 : BitVec w)
     (element2 : Int) (operand3 : BitVec (2 * w))
    (i : Nat) (hi : i < g.lanes) (acc : Carry g.bits w) (s : State) :
    body w g.bits sub_op operand1 element2 operand3 i acc s =
      .ok (.yield (step g sub_op operand1 element2 operand3 acc i))
        (mark (lane g sub_op operand1 element2 operand3 i).2 (BtiStep.bumpsState
          (bareSites false ++ bareSites false) s)) := by
  have fit := g.inputBound i hi
  have wideFit : (i + 1) * (2 * g.bits) ≤ 2 * w := g.output.inBounds i hi
  cases sub_op <;>
  simp only [body, step, lane, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand1 i g.bits fit, element_run operand3 i (2 * g.bits) wideFit, bumps_append,
        Sail.BitVec.castWidth_eq,
    signedSat_run, insert_run acc.2.2.2.1 i (2 * g.bits) _ wideFit, pure, EStateM.pure,
    Bool.false_eq_true, Bool.true_eq, ↓reduceIte] <;>
    repeat' (first | rfl | split <;> rename_i h <;> simp only [mark, h, ↓reduceIte])

private def loop (datasize esize : Nat) (elements : Int) (sub_op : Bool)
    (operand1 : BitVec datasize)
     (element2 : Int) (operand3 : BitVec (2 * datasize)) (accum : Int) (element1 : Int)
         (product : BitVec (2 * esize)) (result : BitVec (2 * datasize)) (sat1 : Bool)
         (sat2 : Bool) : SailM (Carry esize datasize) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (accum, element1, product, result, sat1, sat2)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (accum, element1, product, result, sat1, sat2) := loop_vars
        loop_vars ← do
          let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
            (BitVec esize) )
          let element1 : Int := ((BitVec.toInt w__1) : Int)
          let w__2 ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ
              ((2 *i element1) *i element2) ((2 * esize)))) ) : SailM
            ((BitVec (2 * esize)) × Bool) )
          let (tup__0, tup__1) := (w__2 : ((BitVec (2 * esize)) × Bool))
          let product : (BitVec (2 * esize)) := tup__0
          let sat1 : Bool := tup__1
          let accum ← (( do
            if (sub_op : Bool)
            then
              (do
                let w__3 ← (( do
                  ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e
                    ((2 * esize)))) ) : SailM (BitVec (2 * esize)) )
                let accum : Int := (((BitVec.toInt w__3) -i (BitVec.toInt product)) : Int)
                (pure (accum)))
            else
              (do
                let w__4 ← (( do
                  ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e
                    ((2 * esize)))) ) : SailM (BitVec (2 * esize)) )
                let accum : Int := (((BitVec.toInt w__4) +i (BitVec.toInt product)) : Int)
                (pure (accum))) ) : SailM Int )
          let (__tup_0, __tup_1) ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ accum
              ((2 * esize)))) ) : SailM ((BitVec (2 * esize)) × Bool) )
          let w__5 ← (( do
            (Elem_set result e ((2 * esize))
              (Sail.BitVec.castWidth __tup_0)) ) : SailM (BitVec (2 * datasize)) )
          let result := (w__5 : (BitVec (2 * datasize)))
          let sat2 : Bool := __tup_1
          if ((sat1 || sat2) : Bool)
          then
            (do
              let w__6 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
              writeReg Register.FPSR (Sail.BitVec.updateSubrange w__6 27 27 1#1))
          else (pure (()))
          (pure ((accum, element1, product, result, sat1, sat2)))
      (pure loop_vars)) ) : SailM
    (Int × Int × (BitVec (2 * esize)) × (BitVec (2 * datasize)) × Bool × Bool) )

private theorem loop_run {w : Nat} (g : Geometry w) (sub_op : Bool) (operand1 : BitVec w)
     (element2 : Int) (operand3 : BitVec (2 * w))
    (acc : Carry g.bits w) (s : State) :
    (let (accum, element1, product, result, sat1, sat2) :=
        acc; loop w g.bits g.lanes sub_op operand1 element2 operand3 accum element1 product result
        sat1 sat2) s =
      .ok ((List.range' 0 g.lanes).foldl (step g sub_op operand1 element2 operand3) acc)
        (mark (pack g.output (lane g sub_op operand1 element2 operand3)).2
          (BtiStep.bumpsState (List.replicate g.lanes
          (bareSites false ++ bareSites false)).flatten s)) := by
  rcases acc with ⟨accum, element1, product, result, sat1, sat2⟩
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (accum, element1, product, result, sat1, sat2)
      (body w g.bits sub_op operand1 element2 operand3)) (fun v => pure v) s = _
  simp only [EStateM.bind, satForIn_run _ _ _ _ _ (body_run g sub_op operand1 element2 operand3),
    pure, EStateM.pure, pack, Geometry.output]

private theorem project {w : Nat} (g : Geometry w) (sub_op : Bool) (operand1 : BitVec w)
     (element2 : Int) (operand3 : BitVec (2 * w)) (acc : Carry g.bits w) :
    ((List.range' 0 g.lanes).foldl (step g sub_op operand1 element2 operand3) acc).2.2.2.1 =
      (pack g.output (lane g sub_op operand1 element2 operand3)).1 :=
  pack_project g.output (·.2.2.2.1) (step g sub_op operand1 element2 operand3)
    (lane g sub_op operand1 element2 operand3) (fun _ _ => rfl) acc

def value {w : Nat} (g : Geometry w) (sub_op : Bool) (source : SaturatingIndex.Source g.bits)
    (d n : Fin 32) (r : Regs) : BitVec (2 * w) × Bool :=
  pack g.output (lane g sub_op (g.read n r) (SaturatingIndex.sourceValue source r) (readV d
      (2 * w) r))

private def phases {w : Nat} (g : Geometry w) (sub_op : Bool)
    (source : SaturatingIndex.Source g.bits) (dst src : Fin 32) : SailM Unit := do
  let datasize := w
  let esize := g.bits
  let d := dst.val
  let n := src.val
  let part := g.high.toNat
  let idxdsize := dataSize source.wide
  let index := source.index
  let m := source.register.val
  (CheckFPAdvSIMDEnabled64 ())
  let operand1 ← (( do ((Sail.BitVec.castWidth ) <$> (Vpart_read n part datasize)) ) : SailM
    (BitVec datasize) )
  let operand2 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read m idxdsize)) ) : SailM
    (BitVec idxdsize) )
  let operand3 ← (( do
    ((Sail.BitVec.castWidth ) <$> (V_read d ((2 * datasize)))) ) : SailM
    (BitVec (2 * datasize)) )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4870)
      ((2 * datasize)))) ) : SailM (BitVec (2 * datasize)) )
  let element1 ← (( do (undefined_int_at (← occLabel 4871) ()) ) : SailM Int )
  let product ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4872)
      ((2 * esize)))) ) : SailM (BitVec (2 * esize)) )
  let accum ← (( do (undefined_int_at (← occLabel 4873) ()) ) : SailM Int )
  let sat1 ← (( do (undefined_bool_at (← occLabel 4874) ()) ) : SailM Bool )
  let sat2 ← (( do (undefined_bool_at (← occLabel 4875) ()) ) : SailM Bool )
  let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 index esize)) ) : SailM
    (BitVec esize) )
  let element2 : Int := (BitVec.toInt w__0)
  let (accum, element1, product, result, sat1,
      sat2) ← loop w g.bits g.lanes sub_op operand1 element2 operand3 accum element1 product
      result sat1 sat2
  V_set d (2 * w) (Sail.BitVec.castWidth result)

theorem model_run {w : Nat} (g : Geometry w) (sub_op : Bool)
    (source : SaturatingIndex.Source g.bits) (d n : Fin 32) :
    SatResultEquation (model g sub_op source d n) (sites g) d (value g sub_op source d n) := by
  intro s
  have exactModel : model g sub_op source d n = phases g sub_op source d n := by
    cases g <;> rfl
  rw [exactModel]
  have read (i : Fin 32) (u : State) := g.read_run i u
  have readIndex (u : State) :=
    readV_run source.register (dataSize source.wide) (dataSize_legal source.wide) u
  have elemIndex (r : Regs) (u : State) :=
    element_run (readV source.register (dataSize source.wide) r) source.index g.bits source.within u
  have readDst (u : State) := readV_run d (2 * w) g.output.legal u
  have runs (operand1 : BitVec w) (element2 : Int) (operand3 : BitVec (2 * w))
      (accum : Int) (element1 : Int) (product : BitVec (2 * g.bits)) (result : BitVec (2 * w))
          (sat1 : Bool) (sat2 : Bool) (u : State) :=
    loop_run g sub_op operand1 element2 operand3 (accum, element1, product, result, sat1, sat2) u
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      read, readIndex, elemIndex, readDst, occLabel_run, PreSail.undefined_bitvector_at,
          PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, runs, project, value,
          SaturatingIndex.sourceValue,
      sites, bumps_append] <;> rfl

end LongMulAccIndexed



end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatLongKernel
