/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult

/-! # `FormsStep` saturating arithmetic kernels
    (VariableShift/MulHigh/MulHighAcc/SatImmediateLeft; D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatKernelB

variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]


namespace VariableShift
def shiftValue (rounding : Bool) (x amount : Int) : Int :=
  if amount ≥ 0 then Int.shiftl x (Sail.Int.toNatChecked amount)
  else
    let right := -amount
    let adjusted := if rounding then x + Int.shiftl 1 (Sail.Int.toNatChecked (right - 1)) else x
    Int.shiftr adjusted (Sail.Int.toNatChecked right)

def arithmetic (rounding saturating is_unsigned : Bool) (x y : Int) : Int :=
  shiftValue rounding x y

private def shiftAction (rounding : Bool) (x amount : Int) : SailM Int :=
  if amount ≥b 0 then pure (_shl_int_general x amount) else RShr x (-amount) rounding

private theorem shiftAction_run (rounding : Bool) (x amount : Int) (s : State) :
    shiftAction rounding x amount s = .ok (shiftValue rounding x amount) s := by
  by_cases h : 0 ≤ amount
  · simp [shiftAction, shiftValue, _shl_int_general, GE.ge, h, pure, EStateM.pure]
  · have negative : amount < 0 := by omega
    cases rounding <;>
      simp [shiftAction, shiftValue, negative, RShr, ArmFull.assert, PreSail.assert, bind,
          EStateM.bind,
        pure, EStateM.pure, GE.ge, h]

private abbrev Carry (w : Nat) := BitVec w × Bool

def input {w : Nat} (g : LaneShape w) (rounding saturating is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (i : Nat) : Int :=
  let x := extendedLane is_unsigned (element operand1 i g.bits)
  let y := (fun v => (Sail.BitVec.extractLsb v 7 0).toInt) (element operand2 i g.bits)
  arithmetic rounding saturating is_unsigned x y

def lane {w : Nat} (g : LaneShape w) (rounding saturating is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (i : Nat) :
    BitVec g.bits × Bool :=
        (fun x =>
         if saturating then clip g.bits is_unsigned x else (lowBits g.bits x,
        false)) (input g rounding saturating is_unsigned operand1 operand2 i)

private def step {w : Nat} (g : LaneShape w) (rounding saturating is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (acc : Carry w) (i : Nat) : Carry w :=
  let x := extendedLane is_unsigned (element operand1 i g.bits)
  let y := (fun v => (Sail.BitVec.extractLsb v 7 0).toInt) (element operand2 i g.bits)
  let raw := arithmetic rounding saturating is_unsigned x y
  let clipped :=
      (fun x => if saturating then clip g.bits is_unsigned x else (lowBits g.bits x, false)) raw
  (insert acc.1 i g.bits clipped.1, if saturating then clipped.2 else acc.2)

private def body {datasize : Nat} (esize : Nat) (rounding saturating is_unsigned : Bool)
    (operand1 operand2 : BitVec datasize) (e : Int) (acc : Carry datasize) :
    SailM (ForInStep (Carry datasize)) := do
  let (result, sat) := acc
  let next ← do
    let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let element ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
      (BitVec esize) )
    let shift : Int := (BitVec.toInt (Sail.BitVec.extractLsb w__1 7 0))
    let element ← shiftAction rounding element shift
    let element : Int := element
    if (saturating : Bool)
    then
      (do
        let (__tup_0, __tup_1) ← (( do
          ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ element esize
            is_unsigned)) ) : SailM ((BitVec esize) × Bool) )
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
        (pure ((result, sat))))
    else
      (do
        let w__5 ← (( do
          (Elem_set result e esize
            (Sail.BitVec.castWidth (integer_subrange element (esize -i 1) 0))) ) : SailM
          (BitVec datasize) )
        let result := (w__5 : (BitVec datasize))
        (pure ((result, sat))))
  pure (.yield next)

private theorem body_run {w : Nat} (g : LaneShape w) (rounding saturating is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (i : Nat) (hi : i < g.lanes) (acc : Carry w) (s : State) :
    body g.bits rounding saturating is_unsigned operand1 operand2 i acc s =
      .ok (.yield (step g rounding saturating is_unsigned operand1 operand2 acc i))
        (mark (lane g rounding saturating is_unsigned operand1 operand2 i).2 (BtiStep.bumpsState
          (if saturating then satSites is_unsigned else []) s)) := by
  have fit := g.inBounds i hi
  cases saturating <;>
  simp only [body, step, lane, input, arithmetic, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand1 i g.bits fit, element_run operand2 i g.bits fit,
        extendedLane_run g.positive,
    Sail.BitVec.castWidth_eq, sat_run g.positive, insert_run acc.1 i g.bits _ fit,
    pure, EStateM.pure, shiftAction_run, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, mark,
        lowBits] <;>
      try rfl
  generalize (clip g.bits is_unsigned
    (shiftValue rounding (extendedLane is_unsigned (element operand1 i g.bits))
      (Sail.BitVec.extractLsb (element operand2 i g.bits) 7 0).toInt)).2 = didSaturate
  cases didSaturate <;> rfl

private def loop {w : Nat} (esize : Nat) (elements : Int) (rounding saturating is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (result : BitVec w) (sat : Bool) : SailM (Carry w) :=
  let datasize := w
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (result, sat)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (result, sat) := loop_vars
        loop_vars ← do
          let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
            (BitVec esize) )
          let element ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
          let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
            (BitVec esize) )
          let shift : Int := (BitVec.toInt (Sail.BitVec.extractLsb w__1 7 0))
          let element ← shiftAction rounding element shift
          let element : Int := element
          if (saturating : Bool)
          then
            (do
              let (__tup_0, __tup_1) ← (( do
                ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ element esize
                  is_unsigned)) ) : SailM ((BitVec esize) × Bool) )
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
              (pure ((result, sat))))
          else
            (do
              let w__5 ← (( do
                (Elem_set result e esize
                  (Sail.BitVec.castWidth (integer_subrange element (esize -i 1) 0))) ) : SailM
                (BitVec datasize) )
              let result := (w__5 : (BitVec datasize))
              (pure ((result, sat))))
      (pure loop_vars)) ) : SailM ((BitVec datasize) × Bool) )

private theorem loop_run {w : Nat} (g : LaneShape w) (rounding saturating is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (acc : Carry w) (s : State) :
    (let (result, sat) :=
        acc; loop g.bits g.lanes rounding saturating is_unsigned operand1 operand2 result sat) s =
      .ok ((List.range' 0 g.lanes).foldl
          (step g rounding saturating is_unsigned operand1 operand2) acc)
        (mark (pack g (lane g rounding saturating is_unsigned operand1 operand2)).2
          (BtiStep.bumpsState (List.replicate g.lanes
          (if saturating then satSites is_unsigned else [])).flatten s)) := by
  rcases acc with ⟨result, sat⟩
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (result, sat)
      (body g.bits rounding saturating is_unsigned operand1 operand2)) (fun v => pure v) s = _
  simp only [EStateM.bind,
      satForIn_run _ _ _ _ _ (body_run g rounding saturating is_unsigned operand1 operand2),
      pure, EStateM.pure, pack]

private theorem project {w : Nat} (g : LaneShape w) (rounding saturating is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (acc : Carry w) :
    ((List.range' 0 g.lanes).foldl
        (step g rounding saturating is_unsigned operand1 operand2) acc).1 =
      (pack g (lane g rounding saturating is_unsigned operand1 operand2)).1 :=
  pack_project g (·.1) (step g rounding saturating is_unsigned operand1 operand2)
      (lane g rounding saturating is_unsigned operand1 operand2)
    (fun _ _ => rfl) acc

def sites {w : Nat} (g : LaneShape w) (rounding saturating is_unsigned : Bool) : List Nat :=
  [4940, 4941] ++ (List.replicate g.lanes (if saturating then satSites is_unsigned else [])).flatten

def value {w : Nat} (g : LaneShape w) (rounding saturating is_unsigned : Bool) (n m : Fin 32)
    (rgs : Regs) :
    BitVec w × Bool :=
        pack g (lane g rounding saturating is_unsigned (readV n w rgs) (readV m w rgs))

def model {w : Nat} (g : LaneShape w) (rounding saturating is_unsigned : Bool)
    (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd d.val w g.lanes g.bits m.val
      n.val rounding saturating is_unsigned

private def phases {w : Nat} (g : LaneShape w) (rounding saturating is_unsigned : Bool)
    (dst src rhs : Fin 32) : SailM Unit := do
  let datasize := w
  let esize := g.bits
  let d := dst.val
  let n := src.val
  let m := rhs.val
  (CheckFPAdvSIMDEnabled64 ())
  let operand1 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read n datasize)) ) : SailM
    (BitVec datasize) )
  let operand2 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read m datasize)) ) : SailM
    (BitVec datasize) )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4940)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let sat ← (( do (undefined_bool_at (← occLabel 4941) ()) ) : SailM Bool )
  let (result,
      sat) ← loop esize g.lanes rounding saturating is_unsigned operand1 operand2 result sat
  (V_set d datasize (Sail.BitVec.castWidth result))

theorem model_run {w : Nat} (g : LaneShape w) (rounding saturating is_unsigned : Bool)
    (d n m : Fin 32) :
    SatResultEquation (model g rounding saturating is_unsigned d n m)
        (sites g rounding saturating is_unsigned) d
        (value g rounding saturating is_unsigned n m) := by
  intro s
  have exactModel : model g rounding saturating is_unsigned d n m =
      phases g rounding saturating is_unsigned d n m := rfl
  rw [exactModel]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  have runs (operand1 operand2 : BitVec w) (result : BitVec w) (sat : Bool) (t : State) :=
      loop_run g rounding saturating is_unsigned operand1 operand2 (result, sat) t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      read, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, runs, project, value, sites, bumps_append,
      bumpsState_regs]
    rfl
end VariableShift

namespace MulHigh
def arithmetic (rounding : Bool) (esize : Nat) (x y : Int) : Int :=
  roundRight ((2 * x) * y) esize rounding

private abbrev Carry (w : Nat) := Int × Int × Int × BitVec w × Bool

def input {w : Nat} (g : LaneShape w) (rounding : Bool) (operand1 operand2 : BitVec w)
    (i : Nat) : Int :=
  let x := BitVec.toInt (element operand1 i g.bits)
  let y := BitVec.toInt (element operand2 i g.bits)
  arithmetic rounding g.bits x y

def lane {w : Nat} (g : LaneShape w) (rounding : Bool) (operand1 operand2 : BitVec w) (i : Nat) :
    BitVec g.bits × Bool := clip g.bits false (input g rounding operand1 operand2 i)

private def step {w : Nat} (g : LaneShape w) (rounding : Bool)
    (operand1 operand2 : BitVec w) (acc : Carry w) (i : Nat) : Carry w :=
  let x := BitVec.toInt (element operand1 i g.bits)
  let y := BitVec.toInt (element operand2 i g.bits)
  let raw := arithmetic rounding g.bits x y
  let clipped := clip g.bits false raw
  (x, y, raw, insert acc.2.2.2.1 i g.bits clipped.1, clipped.2)

private def body {datasize : Nat} (esize : Nat) (rounding : Bool)
    (operand1 operand2 : BitVec datasize) (e : Int) (acc : Carry datasize) :
    SailM (ForInStep (Carry datasize)) := do
  let (_, _, _, result, _) := acc
  let next ← do
    let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let element1 : Int := ((BitVec.toInt w__0) : Int)
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
      (BitVec esize) )
    let element2 : Int := ((BitVec.toInt w__1) : Int)
    let product : Int := ((2 *i element1) *i element2)
    let w__2 ← (( do (RShr product esize rounding) ) : SailM Int )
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
    (pure ((element1, element2, product, result, sat)))
  pure (.yield next)

private theorem body_run {w : Nat} (g : LaneShape w) (rounding : Bool)
    (operand1 operand2 : BitVec w) (i : Nat) (hi : i < g.lanes) (acc : Carry w) (s : State) :
    body g.bits rounding operand1 operand2 i acc s =
      .ok (.yield (step g rounding operand1 operand2 acc i))
        (mark (lane g rounding operand1 operand2 i).2 (BtiStep.bumpsState
          (bareSites false) s)) := by
  have fit := g.inBounds i hi
  simp only [body, step, lane, input, arithmetic, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand1 i g.bits fit, element_run operand2 i g.bits fit,
        extendedLane_run g.positive,
    Sail.BitVec.castWidth_eq, signedSat_run, insert_run acc.2.2.2.1 i g.bits _ fit,
    pure, EStateM.pure, roundRight_run g.positive] <;>
      repeat' (first | rfl | split <;> rename_i h <;> simp only [mark, h, ↓reduceIte])

private def loop {w : Nat} (esize : Nat) (elements : Int) (rounding : Bool)
    (operand1 operand2 : BitVec w) (element1 : Int) (element2 : Int) (product : Int)
        (result : BitVec w) (sat : Bool) : SailM (Carry w) :=
  let datasize := w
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
          let product : Int := ((2 *i element1) *i element2)
          let w__2 ← (( do (RShr product esize rounding) ) : SailM Int )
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
          (pure ((element1, element2, product, result, sat)))
      (pure loop_vars)) ) : SailM (Int × Int × Int × (BitVec datasize) × Bool) )

private theorem loop_run {w : Nat} (g : LaneShape w) (rounding : Bool)
    (operand1 operand2 : BitVec w) (acc : Carry w) (s : State) :
    (let (element1, element2, product, result, sat) :=
        acc; loop g.bits g.lanes rounding operand1 operand2 element1 element2 product result sat)
        s =
      .ok ((List.range' 0 g.lanes).foldl (step g rounding operand1 operand2) acc)
        (mark (pack g (lane g rounding operand1 operand2)).2
          (BtiStep.bumpsState (List.replicate g.lanes (bareSites false)).flatten s)) := by
  rcases acc with ⟨element1, element2, product, result, sat⟩
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (element1, element2, product, result, sat)
      (body g.bits rounding operand1 operand2)) (fun v => pure v) s = _
  simp only [EStateM.bind, satForIn_run _ _ _ _ _ (body_run g rounding operand1 operand2), pure,
      EStateM.pure, pack]

private theorem project {w : Nat} (g : LaneShape w) (rounding : Bool)
    (operand1 operand2 : BitVec w) (acc : Carry w) :
    ((List.range' 0 g.lanes).foldl (step g rounding operand1 operand2) acc).2.2.2.1 =
      (pack g (lane g rounding operand1 operand2)).1 :=
  pack_project g (·.2.2.2.1) (step g rounding operand1 operand2) (lane g rounding operand1 operand2)
    (fun _ _ => rfl) acc

def sites {w : Nat} (g : LaneShape w) (rounding : Bool) : List Nat :=
  [4891, 4892, 4893, 4894, 4895] ++ (List.replicate g.lanes (bareSites false)).flatten

def value {w : Nat} (g : LaneShape w) (rounding : Bool) (n m : Fin 32) (rgs : Regs) :
    BitVec w × Bool := pack g (lane g rounding (readV n w rgs) (readV m w rgs))

def model {w : Nat} (g : LaneShape w) (rounding : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd d.val w g.lanes
      g.bits m.val n.val rounding

private def phases {w : Nat} (g : LaneShape w) (rounding : Bool)
    (dst src rhs : Fin 32) : SailM Unit := do
  let datasize := w
  let esize := g.bits
  let d := dst.val
  let n := src.val
  let m := rhs.val
  (CheckFPAdvSIMDEnabled64 ())
  let operand1 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read n datasize)) ) : SailM
    (BitVec datasize) )
  let operand2 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read m datasize)) ) : SailM
    (BitVec datasize) )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4891)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let element1 ← (( do (undefined_int_at (← occLabel 4892) ()) ) : SailM Int )
  let element2 ← (( do (undefined_int_at (← occLabel 4893) ()) ) : SailM Int )
  let product ← (( do (undefined_int_at (← occLabel 4894) ()) ) : SailM Int )
  let sat ← (( do (undefined_bool_at (← occLabel 4895) ()) ) : SailM Bool )
  let (element1, element2, product, result,
      sat) ← loop esize g.lanes rounding operand1 operand2 element1 element2 product result sat
  (V_set d datasize (Sail.BitVec.castWidth result))

theorem model_run {w : Nat} (g : LaneShape w) (rounding : Bool) (d n m : Fin 32) :
    SatResultEquation (model g rounding d n m) (sites g rounding) d (value g rounding n m) := by
  intro s
  have exactModel : model g rounding d n m = phases g rounding d n m := rfl
  rw [exactModel]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  have runs (operand1 operand2 : BitVec w) (element1 : Int) (element2 : Int) (product : Int)
      (result : BitVec w) (sat : Bool) (t : State) :=
      loop_run g rounding operand1 operand2 (element1, element2, product, result, sat) t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      read, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, runs, project, value, sites, bumps_append,
      bumpsState_regs]
    rfl
end MulHigh

namespace MulHighAcc
def arithmetic (rounding sub_op : Bool) (esize : Nat) (x y z : Int) : Int :=
  let accum := Int.shiftl z esize
  roundRight (if sub_op then accum - 2 * (x * y) else accum + 2 * (x * y)) esize rounding

private abbrev Carry (w : Nat) := Int × Int × Int × Int × BitVec w × Bool

def input {w : Nat} (g : LaneShape w) (rounding sub_op : Bool)
    (operand1 operand2 operand3 : BitVec w) (i : Nat) : Int :=
  let x := BitVec.toInt (element operand1 i g.bits)
  let y := BitVec.toInt (element operand2 i g.bits)
  let z := BitVec.toInt (element operand3 i g.bits)
  arithmetic rounding sub_op g.bits x y z

def lane {w : Nat} (g : LaneShape w) (rounding sub_op : Bool)
    (operand1 operand2 operand3 : BitVec w) (i : Nat) :
    BitVec g.bits × Bool := clip g.bits false (input g rounding sub_op operand1 operand2 operand3 i)

private def step {w : Nat} (g : LaneShape w) (rounding sub_op : Bool)
    (operand1 operand2 operand3 : BitVec w) (acc : Carry w) (i : Nat) : Carry w :=
  let x := BitVec.toInt (element operand1 i g.bits)
  let y := BitVec.toInt (element operand2 i g.bits)
  let z := BitVec.toInt (element operand3 i g.bits)
  let raw := arithmetic rounding sub_op g.bits x y z
  let clipped := clip g.bits false raw
  (raw, x, y, z, insert acc.2.2.2.2.1 i g.bits clipped.1, clipped.2)

private def body {datasize : Nat} (esize : Nat) (rounding sub_op : Bool)
    (operand1 operand2 operand3 : BitVec datasize) (e : Int) (acc : Carry datasize) :
    SailM (ForInStep (Carry datasize)) := do
  let (_, _, _, _, result, _) := acc
  let next ← do
    let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let element1 : Int := ((BitVec.toInt w__0) : Int)
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
      (BitVec esize) )
    let element2 : Int := ((BitVec.toInt w__1) : Int)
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
    (pure ((accum, element1, element2, element3, result, sat)))
  pure (.yield next)

private theorem body_run {w : Nat} (g : LaneShape w) (rounding sub_op : Bool)
    (operand1 operand2 operand3 : BitVec w) (i : Nat) (hi : i < g.lanes) (acc : Carry w)
        (s : State) :
    body g.bits rounding sub_op operand1 operand2 operand3 i acc s =
      .ok (.yield (step g rounding sub_op operand1 operand2 operand3 acc i))
        (mark (lane g rounding sub_op operand1 operand2 operand3 i).2 (BtiStep.bumpsState
          (bareSites false) s)) := by
  have fit := g.inBounds i hi
  simp only [body, step, lane, input, arithmetic, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand1 i g.bits fit, element_run operand2 i g.bits fit,
        element_run operand3 i g.bits fit, extendedLane_run g.positive,
    Sail.BitVec.castWidth_eq, signedSat_run, insert_run acc.2.2.2.2.1 i g.bits _ fit,
    pure, EStateM.pure, roundRight_run g.positive] <;>
      repeat' (first | rfl | split <;> rename_i h <;> simp only [mark, h, ↓reduceIte])

private def loop {w : Nat} (esize : Nat) (elements : Int) (rounding sub_op : Bool)
    (operand1 operand2 operand3 : BitVec w) (accum : Int) (element1 : Int) (element2 : Int)
        (element3 : Int) (result : BitVec w) (sat : Bool) : SailM (Carry w) :=
  let datasize := w
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (accum, element1, element2, element3, result, sat)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (accum, element1, element2, element3, result, sat) := loop_vars
        loop_vars ← do
          let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
            (BitVec esize) )
          let element1 : Int := ((BitVec.toInt w__0) : Int)
          let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
            (BitVec esize) )
          let element2 : Int := ((BitVec.toInt w__1) : Int)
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
          (pure ((accum, element1, element2, element3, result, sat)))
      (pure loop_vars)) ) : SailM (Int × Int × Int × Int × (BitVec datasize) × Bool) )

private theorem loop_run {w : Nat} (g : LaneShape w) (rounding sub_op : Bool)
    (operand1 operand2 operand3 : BitVec w) (acc : Carry w) (s : State) :
    (let (accum, element1, element2, element3, result, sat) :=
        acc; loop g.bits g.lanes rounding sub_op operand1 operand2 operand3 accum element1
        element2 element3 result sat) s =
      .ok ((List.range' 0 g.lanes).foldl (step g rounding sub_op operand1 operand2 operand3) acc)
        (mark (pack g (lane g rounding sub_op operand1 operand2 operand3)).2
          (BtiStep.bumpsState (List.replicate g.lanes (bareSites false)).flatten s)) := by
  rcases acc with ⟨accum, element1, element2, element3, result, sat⟩
  change EStateM.bind
    (forIn (m :=
        SailM) (RangeFold.bounds g.lanes) (accum, element1, element2, element3, result, sat)
      (body g.bits rounding sub_op operand1 operand2 operand3)) (fun v => pure v) s = _
  simp only [EStateM.bind,
      satForIn_run _ _ _ _ _ (body_run g rounding sub_op operand1 operand2 operand3), pure,
      EStateM.pure, pack]

private theorem project {w : Nat} (g : LaneShape w) (rounding sub_op : Bool)
    (operand1 operand2 operand3 : BitVec w) (acc : Carry w) :
    ((List.range' 0 g.lanes).foldl
        (step g rounding sub_op operand1 operand2 operand3) acc).2.2.2.2.1 =
      (pack g (lane g rounding sub_op operand1 operand2 operand3)).1 :=
  pack_project g (·.2.2.2.2.1) (step g rounding sub_op operand1 operand2 operand3)
      (lane g rounding sub_op operand1 operand2 operand3)
    (fun _ _ => rfl) acc

def sites {w : Nat} (g : LaneShape w) (rounding sub_op : Bool) : List Nat :=
  [4921, 4922, 4923, 4924, 4925, 4926] ++ (List.replicate g.lanes (bareSites false)).flatten

def value {w : Nat} (g : LaneShape w) (rounding sub_op : Bool) (d n m : Fin 32) (rgs : Regs) :
    BitVec w × Bool :=
        pack g (lane g rounding sub_op (readV n w rgs) (readV m w rgs) (readV d w rgs))

def model {w : Nat} (g : LaneShape w) (rounding sub_op : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd d.val w
      g.lanes g.bits m.val n.val rounding sub_op

private def phases {w : Nat} (g : LaneShape w) (rounding sub_op : Bool)
    (dst src rhs : Fin 32) : SailM Unit := do
  let datasize := w
  let esize := g.bits
  let d := dst.val
  let n := src.val
  let m := rhs.val
  (CheckFPAdvSIMDEnabled64 ())
  let operand1 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read n datasize)) ) : SailM
    (BitVec datasize) )
  let operand2 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read m datasize)) ) : SailM
    (BitVec datasize) )
  let operand3 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read d datasize)) ) : SailM
    (BitVec datasize) )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4921)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let element1 ← (( do (undefined_int_at (← occLabel 4922) ()) ) : SailM Int )
  let element2 ← (( do (undefined_int_at (← occLabel 4923) ()) ) : SailM Int )
  let element3 ← (( do (undefined_int_at (← occLabel 4924) ()) ) : SailM Int )
  let accum ← (( do (undefined_int_at (← occLabel 4925) ()) ) : SailM Int )
  let sat ← (( do (undefined_bool_at (← occLabel 4926) ()) ) : SailM Bool )
  let (accum, element1, element2, element3, result,
      sat) ← loop esize g.lanes rounding sub_op operand1 operand2 operand3 accum element1 element2
      element3 result sat
  (V_set d datasize (Sail.BitVec.castWidth result))

theorem model_run {w : Nat} (g : LaneShape w) (rounding sub_op : Bool) (d n m : Fin 32) :
    SatResultEquation (model g rounding sub_op d n m) (sites g rounding sub_op) d
        (value g rounding sub_op d n m) := by
  intro s
  have exactModel : model g rounding sub_op d n m = phases g rounding sub_op d n m := rfl
  rw [exactModel]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  have runs (operand1 operand2 operand3 : BitVec w) (accum : Int) (element1 : Int)
      (element2 : Int) (element3 : Int) (result : BitVec w) (sat : Bool) (t : State) :=
      loop_run g rounding sub_op operand1 operand2 operand3 (accum, element1, element2, element3,
      result, sat) t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      read, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, runs, project, value, sites, bumps_append,
      bumpsState_regs]
    rfl
end MulHighAcc

namespace SatImmediateLeft
def arithmetic (shift : Int) (src_unsigned dst_unsigned : Bool) (x : Int) : Int :=
  _shl_int_general x shift

private abbrev Carry (w : Nat) := Int × BitVec w × Bool

def input {w : Nat} (g : LaneShape w) (shift : Int) (src_unsigned dst_unsigned : Bool)
    (operand : BitVec w) (i : Nat) : Int :=
  let x := extendedLane src_unsigned (element operand i g.bits)
  arithmetic shift src_unsigned dst_unsigned x

def lane {w : Nat} (g : LaneShape w) (shift : Int) (src_unsigned dst_unsigned : Bool)
    (operand : BitVec w) (i : Nat) :
    BitVec g.bits × Bool :=
        clip g.bits dst_unsigned (input g shift src_unsigned dst_unsigned operand i)

private def step {w : Nat} (g : LaneShape w) (shift : Int) (src_unsigned dst_unsigned : Bool)
    (operand : BitVec w) (acc : Carry w) (i : Nat) : Carry w :=
  let x := extendedLane src_unsigned (element operand i g.bits)
  let raw := arithmetic shift src_unsigned dst_unsigned x
  let clipped := clip g.bits dst_unsigned raw
  (raw, insert acc.2.1 i g.bits clipped.1, clipped.2)

private def body {datasize : Nat} (esize : Nat) (shift : Int) (src_unsigned dst_unsigned : Bool)
    (operand : BitVec datasize) (e : Int) (acc : Carry datasize) :
    SailM (ForInStep (Carry datasize)) := do
  let (_, result, _) := acc
  let next ← do
    let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) : SailM
      (BitVec esize) )
    let w__1 ← (( do (asl_Int w__0 src_unsigned) ) : SailM Int )
    let element : Int := ((_shl_int_general w__1 shift) : Int)
    let (__tup_0, __tup_1) ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ element esize dst_unsigned))
      ) : SailM ((BitVec esize) × Bool) )
    let w__2 ← (( do (Elem_set result e esize (Sail.BitVec.castWidth __tup_0)) ) : SailM
      (BitVec datasize) )
    let result := (w__2 : (BitVec datasize))
    let sat : Bool := __tup_1
    if (sat : Bool)
    then
      (do
        let w__3 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
        writeReg Register.FPSR (Sail.BitVec.updateSubrange w__3 27 27 1#1))
    else (pure (()))
    (pure ((element, result, sat)))
  pure (.yield next)

private theorem body_run {w : Nat} (g : LaneShape w) (shift : Int)
    (src_unsigned dst_unsigned : Bool)
    (operand : BitVec w) (i : Nat) (hi : i < g.lanes) (acc : Carry w) (s : State) :
    body g.bits shift src_unsigned dst_unsigned operand i acc s =
      .ok (.yield (step g shift src_unsigned dst_unsigned operand acc i))
        (mark (lane g shift src_unsigned dst_unsigned operand i).2 (BtiStep.bumpsState
          (satSites dst_unsigned) s)) := by
  have fit := g.inBounds i hi
  simp only [body, step, lane, input, arithmetic, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand i g.bits fit, extendedLane_run g.positive,
    Sail.BitVec.castWidth_eq, sat_run g.positive, insert_run acc.2.1 i g.bits _ fit,
    pure, EStateM.pure] <;>
      repeat' (first | rfl | split <;> rename_i h <;> simp only [mark, h, ↓reduceIte])

private def loop {w : Nat} (esize : Nat) (elements : Int) (shift : Int)
    (src_unsigned dst_unsigned : Bool)
    (operand : BitVec w) (element : Int) (result : BitVec w) (sat : Bool) : SailM (Carry w) :=
  let datasize := w
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element, result, sat)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element, result, sat) := loop_vars
        loop_vars ← do
          let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) : SailM
            (BitVec esize) )
          let w__1 ← (( do (asl_Int w__0 src_unsigned) ) : SailM Int )
          let element : Int := ((_shl_int_general w__1 shift) : Int)
          let (__tup_0, __tup_1) ← (( do
            ((fun (x0, x1) =>
           ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ element esize dst_unsigned))
            ) : SailM ((BitVec esize) × Bool) )
          let w__2 ← (( do (Elem_set result e esize (Sail.BitVec.castWidth __tup_0)) ) : SailM
            (BitVec datasize) )
          let result := (w__2 : (BitVec datasize))
          let sat : Bool := __tup_1
          if (sat : Bool)
          then
            (do
              let w__3 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
              writeReg Register.FPSR (Sail.BitVec.updateSubrange w__3 27 27 1#1))
          else (pure (()))
          (pure ((element, result, sat)))
      (pure loop_vars)) ) : SailM (Int × (BitVec datasize) × Bool) )

private theorem loop_run {w : Nat} (g : LaneShape w) (shift : Int)
    (src_unsigned dst_unsigned : Bool)
    (operand : BitVec w) (acc : Carry w) (s : State) :
    (let (element, result, sat) :=
        acc; loop g.bits g.lanes shift src_unsigned dst_unsigned operand element result sat) s =
      .ok ((List.range' 0 g.lanes).foldl (step g shift src_unsigned dst_unsigned operand) acc)
        (mark (pack g (lane g shift src_unsigned dst_unsigned operand)).2
          (BtiStep.bumpsState (List.replicate g.lanes (satSites dst_unsigned)).flatten s)) := by
  rcases acc with ⟨element, result, sat⟩
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (element, result, sat)
      (body g.bits shift src_unsigned dst_unsigned operand)) (fun v => pure v) s = _
  simp only [EStateM.bind,
      satForIn_run _ _ _ _ _ (body_run g shift src_unsigned dst_unsigned operand), pure,
      EStateM.pure, pack]

private theorem project {w : Nat} (g : LaneShape w) (shift : Int) (src_unsigned dst_unsigned : Bool)
    (operand : BitVec w) (acc : Carry w) :
    ((List.range' 0 g.lanes).foldl (step g shift src_unsigned dst_unsigned operand) acc).2.1 =
      (pack g (lane g shift src_unsigned dst_unsigned operand)).1 :=
  pack_project g (·.2.1) (step g shift src_unsigned dst_unsigned operand)
      (lane g shift src_unsigned dst_unsigned operand)
    (fun _ _ => rfl) acc

def sites {w : Nat} (g : LaneShape w) (shift : Int) (src_unsigned dst_unsigned : Bool) : List Nat :=
  [4948, 4949, 4950] ++ (List.replicate g.lanes (satSites dst_unsigned)).flatten

def value {w : Nat} (g : LaneShape w) (shift : Int) (src_unsigned dst_unsigned : Bool)
    (n : Fin 32) (rgs : Regs) :
    BitVec w × Bool := pack g (lane g shift src_unsigned dst_unsigned (readV n w rgs))

def model {w : Nat} (g : LaneShape w) (shift : Int) (src_unsigned dst_unsigned : Bool)
    (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_shift_left_sat_sisd d.val w dst_unsigned g.lanes g.bits n.val
      shift src_unsigned

private def phases {w : Nat} (g : LaneShape w) (shift : Int) (src_unsigned dst_unsigned : Bool)
    (dst src : Fin 32) : SailM Unit := do
  let datasize := w
  let esize := g.bits
  let d := dst.val
  let n := src.val
  (CheckFPAdvSIMDEnabled64 ())
  ArmFull.assert (((((datasize == 8) || (datasize == 16)) || (datasize == 32)) || (datasize ==
       64)) || (datasize == 128)) "sail-inputs/15-instrs64.sail:48981.56-48981.57"
  let operand ← (( do ((Sail.BitVec.castWidth ) <$> (V_read n datasize)) ) : SailM
    (BitVec datasize) )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4948)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let element ← (( do (undefined_int_at (← occLabel 4949) ()) ) : SailM Int )
  let sat ← (( do (undefined_bool_at (← occLabel 4950) ()) ) : SailM Bool )
  let (element, result,
      sat) ← loop esize g.lanes shift src_unsigned dst_unsigned operand element result sat
  (V_set d datasize (Sail.BitVec.castWidth result))

theorem model_run {w : Nat} (g : LaneShape w) (shift : Int) (src_unsigned dst_unsigned : Bool)
    (d n : Fin 32) :
    SatResultEquation (model g shift src_unsigned dst_unsigned d n)
        (sites g shift src_unsigned dst_unsigned) d
        (value g shift src_unsigned dst_unsigned n) := by
  intro s
  have exactModel : model g shift src_unsigned dst_unsigned d n =
      phases g shift src_unsigned dst_unsigned d n := rfl
  rw [exactModel]
  have legalWidth : ((((((w == 8) || (w == 16)) || (w == 32)) ||
        (w == 64)) || (w == 128))) = true := by
    rcases g.legal with h | h | h | h | h <;> subst w <;> decide
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  have runs (operand : BitVec w) (element : Int) (result : BitVec w) (sat : Bool) (t : State) :=
      loop_run g shift src_unsigned dst_unsigned operand (element, result, sat) t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      read, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, runs, project, value, sites, bumps_append,
      bumpsState_regs, legalWidth, ArmFull.assert, PreSail.assert, ↓reduceIte]
    rfl
end SatImmediateLeft

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatKernelB
