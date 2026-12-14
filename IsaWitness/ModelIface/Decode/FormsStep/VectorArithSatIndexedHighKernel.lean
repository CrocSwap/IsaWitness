/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulEltKernel

/-! # `FormsStep` saturating indexed high multiply kernel (D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighKernel

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]


namespace SaturatingIndex

structure Source (esize : Nat) where
  wide : Bool
  index : Nat
  within : (index + 1) * esize ≤ dataSize wide
  register : Fin 32

def sourceValue {esize : Nat} (source : Source esize) (r : Regs) : Int :=
  (element (readV source.register (dataSize source.wide) r) source.index esize).toInt

end SaturatingIndex
open SaturatingIndex (Source sourceValue)

namespace IndexedMulHigh

end IndexedMulHigh

namespace IndexedMulHighAcc

end IndexedMulHighAcc



namespace SaturatingIndex

structure Selection (w : Nat) where
  layout : LaneShape w
  source : Source layout.bits

def selectVector (wide : Bool) (size : BitVec 2) (h l m : BitVec 1) (rm : BitVec 4) :
    Option (Selection (dataSize wide)) :=
  (VectorArithMulEltKernel.IndexedMultiplyAccumulate.select wide size h l m rm).map fun c =>
    ⟨LaneShape.vector c.layout, ⟨c.source.wide, c.source.index, c.source.within, c.source.register⟩⟩

theorem halfBound (h l m : BitVec 1) :
    (((h +++ l) +++ m).toNat + 1) * 16 ≤ dataSize (h == 1#1) := by
  rcases bit1_cases h with rfl | rfl <;> rcases bit1_cases l with rfl | rfl <;>
    rcases bit1_cases m with rfl | rfl <;> decide

theorem wordBound (h l : BitVec 1) :
    ((h +++ l).toNat + 1) * 32 ≤ dataSize (h == 1#1) := by
  rcases bit1_cases h with rfl | rfl <;> rcases bit1_cases l with rfl | rfl <;> decide

def selectScalar (size : BitVec 2) (h l m : BitVec 1) (rm : BitVec 4) :
    Option (Selection (8 <<< size.toNat)) :=
  match hsz : size.toNat with
  | 1 =>
    let reg := 0#1 +++ rm
    some ⟨LaneShape.scalar 1#2, ⟨h == 1#1, ((h +++ l) +++ m).toNat, halfBound h l m, ⟨reg.toNat,
        reg.isLt⟩⟩⟩
  | 2 =>
    let reg := m +++ rm
    some ⟨LaneShape.scalar 2#2, ⟨h == 1#1, (h +++ l).toNat, wordBound h l, ⟨reg.toNat, reg.isLt⟩⟩⟩
  | _ => none

end SaturatingIndex
open SaturatingIndex (Source sourceValue)

namespace IndexedMulHigh

private abbrev Carry (w : Nat) := Int × Int × BitVec w × Bool

def calculate {w : Nat} (g : LaneShape w) (round : Bool) (operand1 : BitVec w)
    (element2 : Int) (i : Nat) : Int :=
  let x := (element operand1 i g.bits).toInt
  roundRight ((2 * x) * element2) g.bits round

def lane {w : Nat} (g : LaneShape w) (round : Bool) (operand1 : BitVec w)
    (element2 : Int) (i : Nat) : BitVec g.bits × Bool :=
  clip g.bits false (calculate g round operand1 element2 i)

private def step {w : Nat} (g : LaneShape w) (round : Bool) (operand1 : BitVec w)
    (element2 : Int) (acc : Carry w) (i : Nat) : Carry w :=
  let x := calculate g round operand1 element2 i
  let y := (element operand1 i g.bits).toInt
  let clipped := clip g.bits false x
  (y, x, insert acc.2.2.1 i g.bits clipped.1, clipped.2)

private def laneBody (datasize esize : Nat) (round : Bool)
    (operand1 : BitVec datasize) (element2 : Int) (e : Int) (acc : Carry datasize) :
    SailM (ForInStep (Carry datasize)) := do
  let (_, _, result, _) := acc
  let next ← do
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let element1 : Int := ((BitVec.toInt w__1) : Int)
    let product : Int := ((2 *i element1) *i element2)
    let w__2 ← (( do (RShr product esize round) ) : SailM Int )
    let product : Int := (w__2 : Int)
    let (__tup_0, __tup_1) ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ product esize)) ) :
      SailM ((BitVec esize) × Bool) )
    let w__3 ← (( do (Elem_set result e esize (Sail.BitVec.castWidth __tup_0)) ) : SailM
      (BitVec datasize) )
    let result := (w__3 : (BitVec datasize))
    let sat : Bool := __tup_1
    if (sat : Bool)
    then
      (do
        let w__4 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
        writeReg Register.FPSR (Sail.BitVec.updateSubrange w__4 27 27 1#1))
    else (pure (()))
    (pure ((element1, product, result, sat)))
  pure (.yield next)

private theorem lane_run {w : Nat} (g : LaneShape w) (round : Bool)
    (operand1 : BitVec w) (element2 : Int) (i : Nat) (hi : i < g.lanes) (acc : Carry w)
        (s : State) :
    laneBody w g.bits round operand1 element2 i acc s =
      .ok (.yield (step g round operand1 element2 acc i))
        (mark (lane g round operand1 element2 i).2 (BtiStep.bumpsState (bareSites false) s)) := by
  have fit := g.inBounds i hi
  simp only [laneBody, step, lane, calculate, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand1 i g.bits fit, Sail.BitVec.castWidth_eq,
    roundRight_run g.positive, signedSat_run, insert_run acc.2.2.1 i g.bits _ fit, pure,
        EStateM.pure]
  repeat' (first | rfl | split <;> rename_i h <;> simp only [mark, h, ↓reduceIte])

private def loop (datasize esize : Nat) (elements : Int) (round : Bool)
    (operand1 : BitVec datasize) (element2 : Int) (element1 : Int) (product : Int)
        (result : BitVec datasize) (sat : Bool) : SailM (Carry datasize) :=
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
          let product : Int := ((2 *i element1) *i element2)
          let w__2 ← (( do (RShr product esize round) ) : SailM Int )
          let product : Int := (w__2 : Int)
          let (__tup_0, __tup_1) ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ product esize)) ) :
            SailM ((BitVec esize) × Bool) )
          let w__3 ← (( do (Elem_set result e esize (Sail.BitVec.castWidth __tup_0)) ) : SailM
            (BitVec datasize) )
          let result := (w__3 : (BitVec datasize))
          let sat : Bool := __tup_1
          if (sat : Bool)
          then
            (do
              let w__4 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
              writeReg Register.FPSR (Sail.BitVec.updateSubrange w__4 27 27 1#1))
          else (pure (()))
          (pure ((element1, product, result, sat)))
      (pure loop_vars)) ) : SailM (Int × Int × (BitVec datasize) × Bool) )

private theorem loop_run {w : Nat} (g : LaneShape w) (round : Bool) (operand1 : BitVec w)
    (element2 : Int) (seed : Carry w) (s : State) :
    (let (element1, product, result, sat) :=
        seed; loop w g.bits g.lanes round operand1 element2 element1 product result sat) s =
      .ok ((List.range' 0 g.lanes).foldl (step g round operand1 element2) seed)
        (mark (pack g (lane g round operand1 element2)).2
          (BtiStep.bumpsState (List.replicate g.lanes (bareSites false)).flatten s)) := by
  rcases seed with ⟨element1, product, result, sat⟩
  change EStateM.bind (forIn (m :=
      SailM) (RangeFold.bounds g.lanes) (element1, product, result, sat)
    (laneBody w g.bits round operand1 element2)) (fun v => pure v) s = _
  simp only [EStateM.bind, satForIn_run _ _ _ _ _ (lane_run g round operand1 element2),
    pure, EStateM.pure, pack]

private theorem project {w : Nat} (g : LaneShape w) (round : Bool) (operand1 : BitVec w)
    (element2 : Int) (seed : Carry w) :
    ((List.range' 0 g.lanes).foldl (step g round operand1 element2) seed).2.2.1 =
      (pack g (lane g round operand1 element2)).1 :=
  pack_project g (·.2.2.1) (step g round operand1 element2)
    (lane g round operand1 element2) (fun _ _ => rfl) seed

def sites {w : Nat} (g : LaneShape w) : List Nat :=
  [4896, 4897, 4898, 4899] ++ (List.replicate g.lanes (bareSites false)).flatten

def value {w : Nat} (g : LaneShape w) (round : Bool) (source : Source g.bits)
    (d n : Fin 32) (r : Regs) : BitVec w × Bool :=
  pack g (lane g round (readV n w r) (sourceValue source r))

def model {w : Nat} (g : LaneShape w) (round : Bool) (source : Source g.bits) (d n : Fin 32) :
    SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd d.val w g.lanes g.bits
      (dataSize source.wide) source.index source.register.val n.val round

private def phases {w : Nat} (g : LaneShape w) (round : Bool) (source : Source g.bits)
    (dst src : Fin 32) : SailM Unit := do
  let datasize := w
  let esize := g.bits
  let n := src.val
  let d := dst.val
  let idxdsize := dataSize source.wide
  let index := source.index
  let m := source.register.val
  (CheckFPAdvSIMDEnabled64 ())
  let operand1 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read n datasize)) ) : SailM
    (BitVec datasize) )
  let operand2 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read m idxdsize)) ) : SailM
    (BitVec idxdsize) )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4896)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let element1 ← (( do (undefined_int_at (← occLabel 4897) ()) ) : SailM Int )
  let product ← (( do (undefined_int_at (← occLabel 4898) ()) ) : SailM Int )
  let sat ← (( do (undefined_bool_at (← occLabel 4899) ()) ) : SailM Bool )
  let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 index esize)) ) : SailM
    (BitVec esize) )
  let element2 : Int := (BitVec.toInt w__0)
  let (element1, product, result,
      sat) ← loop w g.bits g.lanes round operand1 element2 element1 product result sat
  V_set d w (Sail.BitVec.castWidth result)

theorem model_run {w : Nat} (g : LaneShape w) (round : Bool) (source : Source g.bits)
    (d n : Fin 32) :
    SatResultEquation (model g round source d n) (sites g) d
      (value g round source d n) := by
  intro s
  have exactModel : model g round source d n = phases g round source d n := rfl
  rw [exactModel]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  have readIndex (t : State) :=
      readV_run source.register (dataSize source.wide) (dataSize_legal source.wide) t
  have elemIndex (r : Regs) (t : State) :=
    element_run (readV source.register (dataSize source.wide) r) source.index g.bits source.within t
  have runs (operand1 : BitVec w) (element2 : Int) (element1 : Int) (product : Int)
      (result : BitVec w) (sat : Bool) (t : State) :=
    loop_run g round operand1 element2 (element1, product, result, sat) t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      read, readIndex, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, elemIndex, runs, project, value, sourceValue,
      sites, bumps_append]
    rfl

end IndexedMulHigh

namespace IndexedMulHighAcc

private abbrev Carry (w : Nat) := Int × Int × Int × BitVec w × Bool

def calculate {w : Nat} (g : LaneShape w) (rounding sub_op : Bool) (operand1 : BitVec w)
    (element2 : Int) (operand3 : BitVec w) (i : Nat) : Int :=
  let x := (element operand1 i g.bits).toInt
  let base := Int.shiftl (element operand3 i g.bits).toInt g.bits
  let scaled := 2 * (x * element2)
  roundRight (if sub_op then base - scaled else base + scaled) g.bits rounding

def lane {w : Nat} (g : LaneShape w) (rounding sub_op : Bool) (operand1 : BitVec w)
    (element2 : Int) (operand3 : BitVec w) (i : Nat) : BitVec g.bits × Bool :=
  clip g.bits false (calculate g rounding sub_op operand1 element2 operand3 i)

private def step {w : Nat} (g : LaneShape w) (rounding sub_op : Bool) (operand1 : BitVec w)
    (element2 : Int) (operand3 : BitVec w) (acc : Carry w) (i : Nat) : Carry w :=
  let x := calculate g rounding sub_op operand1 element2 operand3 i
  let y := (element operand1 i g.bits).toInt
  let clipped := clip g.bits false x
  (x, y, (element operand3 i g.bits).toInt, insert acc.2.2.2.1 i g.bits clipped.1, clipped.2)

private def laneBody (datasize esize : Nat) (rounding sub_op : Bool)
    (operand1 : BitVec datasize) (element2 : Int) (operand3 : BitVec datasize) (e : Int)
        (acc : Carry datasize) :
    SailM (ForInStep (Carry datasize)) := do
  let (_, _, _, result, _) := acc
  let next ← do
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let element1 : Int := ((BitVec.toInt w__1) : Int)
    let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e esize)) ) : SailM
      (BitVec esize) )
    let element3 : Int := ((BitVec.toInt w__2) : Int)
    let accum : Int :=
      if (sub_op : Bool)
      then ((Int.shiftl element3 esize) -i (2 *i (element1 *i element2)))
      else ((Int.shiftl element3 esize) +i (2 *i (element1 *i element2)))
    let w__3 ← (( do (RShr accum esize rounding) ) : SailM Int )
    let accum : Int := (w__3 : Int)
    let (__tup_0, __tup_1) ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ accum esize)) ) :
      SailM ((BitVec esize) × Bool) )
    let w__4 ← (( do (Elem_set result e esize (Sail.BitVec.castWidth __tup_0)) ) : SailM
      (BitVec datasize) )
    let result := (w__4 : (BitVec datasize))
    let sat : Bool := __tup_1
    if (sat : Bool)
    then
      (do
        let w__5 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
        writeReg Register.FPSR (Sail.BitVec.updateSubrange w__5 27 27 1#1))
    else (pure (()))
    (pure ((accum, element1, element3, result, sat)))
  pure (.yield next)

private theorem lane_run {w : Nat} (g : LaneShape w) (rounding sub_op : Bool)
    (operand1 : BitVec w) (element2 : Int) (operand3 : BitVec w) (i : Nat) (hi : i < g.lanes)
        (acc : Carry w) (s : State) :
    laneBody w g.bits rounding sub_op operand1 element2 operand3 i acc s =
      .ok (.yield (step g rounding sub_op operand1 element2 operand3 acc i))
        (mark (lane g rounding sub_op operand1 element2 operand3 i).2 (BtiStep.bumpsState
          (bareSites false) s)) := by
  have fit := g.inBounds i hi
  simp only [laneBody, step, lane, calculate, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand1 i g.bits fit, element_run operand3 i g.bits fit, Sail.BitVec.castWidth_eq,
    roundRight_run g.positive, signedSat_run, insert_run acc.2.2.2.1 i g.bits _ fit, pure,
        EStateM.pure]
  repeat' (first | rfl | split <;> rename_i h <;> simp only [mark, h, ↓reduceIte])

private def loop (datasize esize : Nat) (elements : Int) (rounding sub_op : Bool)
    (operand1 : BitVec datasize) (element2 : Int) (operand3 : BitVec datasize) (accum : Int)
        (element1 : Int) (element3 : Int) (result : BitVec datasize) (sat : Bool) : SailM
        (Carry datasize) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (accum, element1, element3, result, sat)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (accum, element1, element3, result, sat) := loop_vars
        loop_vars ← do
          let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
            (BitVec esize) )
          let element1 : Int := ((BitVec.toInt w__1) : Int)
          let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e esize)) ) : SailM
            (BitVec esize) )
          let element3 : Int := ((BitVec.toInt w__2) : Int)
          let accum : Int :=
            if (sub_op : Bool)
            then ((Int.shiftl element3 esize) -i (2 *i (element1 *i element2)))
            else ((Int.shiftl element3 esize) +i (2 *i (element1 *i element2)))
          let w__3 ← (( do (RShr accum esize rounding) ) : SailM Int )
          let accum : Int := (w__3 : Int)
          let (__tup_0, __tup_1) ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ accum esize)) ) :
            SailM ((BitVec esize) × Bool) )
          let w__4 ← (( do (Elem_set result e esize (Sail.BitVec.castWidth __tup_0)) ) : SailM
            (BitVec datasize) )
          let result := (w__4 : (BitVec datasize))
          let sat : Bool := __tup_1
          if (sat : Bool)
          then
            (do
              let w__5 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
              writeReg Register.FPSR (Sail.BitVec.updateSubrange w__5 27 27 1#1))
          else (pure (()))
          (pure ((accum, element1, element3, result, sat)))
      (pure loop_vars)) ) : SailM (Int × Int × Int × (BitVec datasize) × Bool) )

private theorem loop_run {w : Nat} (g : LaneShape w) (rounding sub_op : Bool) (operand1 : BitVec w)
    (element2 : Int) (operand3 : BitVec w) (seed : Carry w) (s : State) :
    (let (accum, element1, element3, result, sat) :=
        seed; loop w g.bits g.lanes rounding sub_op operand1 element2 operand3 accum element1
        element3 result sat) s =
      .ok ((List.range' 0 g.lanes).foldl (step g rounding sub_op operand1 element2 operand3) seed)
        (mark (pack g (lane g rounding sub_op operand1 element2 operand3)).2
          (BtiStep.bumpsState (List.replicate g.lanes (bareSites false)).flatten s)) := by
  rcases seed with ⟨accum, element1, element3, result, sat⟩
  change EStateM.bind (forIn (m :=
      SailM) (RangeFold.bounds g.lanes) (accum, element1, element3, result, sat)
    (laneBody w g.bits rounding sub_op operand1 element2 operand3)) (fun v => pure v) s = _
  simp only [EStateM.bind,
      satForIn_run _ _ _ _ _ (lane_run g rounding sub_op operand1 element2 operand3),
    pure, EStateM.pure, pack]

private theorem project {w : Nat} (g : LaneShape w) (rounding sub_op : Bool) (operand1 : BitVec w)
    (element2 : Int) (operand3 : BitVec w) (seed : Carry w) :
    ((List.range' 0 g.lanes).foldl
        (step g rounding sub_op operand1 element2 operand3) seed).2.2.2.1 =
      (pack g (lane g rounding sub_op operand1 element2 operand3)).1 :=
  pack_project g (·.2.2.2.1) (step g rounding sub_op operand1 element2 operand3)
    (lane g rounding sub_op operand1 element2 operand3) (fun _ _ => rfl) seed

def sites {w : Nat} (g : LaneShape w) : List Nat :=
  [4927, 4928, 4929, 4930, 4931] ++ (List.replicate g.lanes (bareSites false)).flatten

def value {w : Nat} (g : LaneShape w) (rounding sub_op : Bool) (source : Source g.bits)
    (d n : Fin 32) (r : Regs) : BitVec w × Bool :=
  pack g (lane g rounding sub_op (readV n w r) (sourceValue source r) (readV d w r))

def model {w : Nat} (g : LaneShape w) (rounding sub_op : Bool) (source : Source g.bits)
    (d n : Fin 32) :
    SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd d.val w g.lanes g.bits
      (dataSize source.wide) source.index source.register.val n.val rounding sub_op

private def phases {w : Nat} (g : LaneShape w) (rounding sub_op : Bool) (source : Source g.bits)
    (dst src : Fin 32) : SailM Unit := do
  let datasize := w
  let esize := g.bits
  let n := src.val
  let d := dst.val
  let idxdsize := dataSize source.wide
  let index := source.index
  let m := source.register.val
  (CheckFPAdvSIMDEnabled64 ())
  let operand1 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read n datasize)) ) : SailM
    (BitVec datasize) )
  let operand2 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read m idxdsize)) ) : SailM
    (BitVec idxdsize) )
  let operand3 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read d datasize)) ) : SailM
    (BitVec datasize) )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4927)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let element1 ← (( do (undefined_int_at (← occLabel 4928) ()) ) : SailM Int )
  let element3 ← (( do (undefined_int_at (← occLabel 4929) ()) ) : SailM Int )
  let accum ← (( do (undefined_int_at (← occLabel 4930) ()) ) : SailM Int )
  let sat ← (( do (undefined_bool_at (← occLabel 4931) ()) ) : SailM Bool )
  let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 index esize)) ) : SailM
    (BitVec esize) )
  let element2 : Int := (BitVec.toInt w__0)
  let (accum, element1, element3, result,
      sat) ← loop w g.bits g.lanes rounding sub_op operand1 element2 operand3 accum element1
      element3 result sat
  V_set d w (Sail.BitVec.castWidth result)

theorem model_run {w : Nat} (g : LaneShape w) (rounding sub_op : Bool) (source : Source g.bits)
    (d n : Fin 32) :
    SatResultEquation (model g rounding sub_op source d n) (sites g) d
      (value g rounding sub_op source d n) := by
  intro s
  have exactModel : model g rounding sub_op source d n = phases g rounding sub_op source d n := rfl
  rw [exactModel]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  have readIndex (t : State) :=
      readV_run source.register (dataSize source.wide) (dataSize_legal source.wide) t
  have elemIndex (r : Regs) (t : State) :=
    element_run (readV source.register (dataSize source.wide) r) source.index g.bits source.within t
  have runs (operand1 : BitVec w) (element2 : Int) (operand3 : BitVec w) (accum : Int)
      (element1 : Int) (element3 : Int) (result : BitVec w) (sat : Bool) (t : State) :=
    loop_run g rounding sub_op operand1 element2 operand3 (accum, element1, element3, result, sat) t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      read, readIndex, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, elemIndex, runs, project, value, sourceValue,
      sites, bumps_append]
    rfl

end IndexedMulHighAcc



end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighKernel
