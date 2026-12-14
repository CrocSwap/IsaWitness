/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult

/-! # `FormsStep` saturating arithmetic kernels
    (SatNegAbs/SatAdd/SatSub/SatMixedAdd; D1005 / D1006) -/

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

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatKernelA

variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]


namespace SatNegAbs
def arithmetic (neg : Bool) (x : Int) : Int :=
  if neg then -x else x.natAbs

private abbrev Carry (w : Nat) := Int × BitVec w × Bool

def input {w : Nat} (g : LaneShape w) (neg : Bool) (operand : BitVec w) (i : Nat) : Int :=
  let x := BitVec.toInt (element operand i g.bits)
  arithmetic neg x

def lane {w : Nat} (g : LaneShape w) (neg : Bool) (operand : BitVec w) (i : Nat) :
    BitVec g.bits × Bool := clip g.bits false (input g neg operand i)

private def step {w : Nat} (g : LaneShape w) (neg : Bool)
    (operand : BitVec w) (acc : Carry w) (i : Nat) : Carry w :=
  let x := BitVec.toInt (element operand i g.bits)
  let raw := arithmetic neg x
  let clipped := clip g.bits false raw
  (raw, insert acc.2.1 i g.bits clipped.1, clipped.2)

private def body {datasize : Nat} (esize : Nat) (neg : Bool)
    (operand : BitVec datasize) (e : Int) (acc : Carry datasize) :
    SailM (ForInStep (Carry datasize)) := do
  let (_, result, _) := acc
  let next ← do
    let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) : SailM
      (BitVec esize) )
    let element : Int := ((BitVec.toInt w__0) : Int)
    let element : Int :=
      if (neg : Bool)
      then (Neg.neg element)
      else (Int.natAbs element)
    let (__tup_0, __tup_1) ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ element esize)) ) :
      SailM ((BitVec esize) × Bool) )
    let w__1 ← (( do (Elem_set result e esize (Sail.BitVec.castWidth __tup_0)) ) : SailM
      (BitVec datasize) )
    let result := (w__1 : (BitVec datasize))
    let sat : Bool := __tup_1
    if (sat : Bool)
    then
      (do
        let w__2 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
        writeReg Register.FPSR (Sail.BitVec.updateSubrange w__2 27 27 1#1))
    else (pure (()))
    (pure ((element, result, sat)))
  pure (.yield next)

private theorem body_run {w : Nat} (g : LaneShape w) (neg : Bool)
    (operand : BitVec w) (i : Nat) (hi : i < g.lanes) (acc : Carry w) (s : State) :
    body g.bits neg operand i acc s =
      .ok (.yield (step g neg operand acc i))
        (mark (lane g neg operand i).2 (BtiStep.bumpsState (bareSites false) s)) := by
  have fit := g.inBounds i hi
  simp only [body, step, lane, input, arithmetic, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand i g.bits fit, extendedLane_run g.positive,
    Sail.BitVec.castWidth_eq, signedSat_run, insert_run acc.2.1 i g.bits _ fit,
    pure, EStateM.pure] <;>
      repeat' (first | rfl | split <;> rename_i h <;> simp only [mark, h, ↓reduceIte])

private def loop {w : Nat} (esize : Nat) (elements : Int) (neg : Bool)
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
          let element : Int := ((BitVec.toInt w__0) : Int)
          let element : Int :=
            if (neg : Bool)
            then (Neg.neg element)
            else (Int.natAbs element)
          let (__tup_0, __tup_1) ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SignedSatQ element esize)) ) :
            SailM ((BitVec esize) × Bool) )
          let w__1 ← (( do (Elem_set result e esize (Sail.BitVec.castWidth __tup_0)) ) : SailM
            (BitVec datasize) )
          let result := (w__1 : (BitVec datasize))
          let sat : Bool := __tup_1
          if (sat : Bool)
          then
            (do
              let w__2 ← (( do readReg Register.FPSR ) : SailM (BitVec 64) )
              writeReg Register.FPSR (Sail.BitVec.updateSubrange w__2 27 27 1#1))
          else (pure (()))
          (pure ((element, result, sat)))
      (pure loop_vars)) ) : SailM (Int × (BitVec datasize) × Bool) )

private theorem loop_run {w : Nat} (g : LaneShape w) (neg : Bool)
    (operand : BitVec w) (acc : Carry w) (s : State) :
    (let (element, result, sat) := acc; loop g.bits g.lanes neg operand element result sat) s =
      .ok ((List.range' 0 g.lanes).foldl (step g neg operand) acc)
        (mark (pack g (lane g neg operand)).2
          (BtiStep.bumpsState (List.replicate g.lanes (bareSites false)).flatten s)) := by
  rcases acc with ⟨element, result, sat⟩
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (element, result, sat)
      (body g.bits neg operand)) (fun v => pure v) s = _
  simp only [EStateM.bind, satForIn_run _ _ _ _ _ (body_run g neg operand), pure, EStateM.pure,
      pack]

private theorem project {w : Nat} (g : LaneShape w) (neg : Bool)
    (operand : BitVec w) (acc : Carry w) :
    ((List.range' 0 g.lanes).foldl (step g neg operand) acc).2.1 =
      (pack g (lane g neg operand)).1 :=
  pack_project g (·.2.1) (step g neg operand) (lane g neg operand)
    (fun _ _ => rfl) acc

def sites {w : Nat} (g : LaneShape w) (neg : Bool) : List Nat :=
  [4862, 4863, 4864] ++ (List.replicate g.lanes (bareSites false)).flatten

def value {w : Nat} (g : LaneShape w) (neg : Bool) (n : Fin 32) (rgs : Regs) :
    BitVec w × Bool := pack g (lane g neg (readV n w rgs))

def model {w : Nat} (g : LaneShape w) (neg : Bool) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd d.val w g.lanes g.bits n.val neg

private def phases {w : Nat} (g : LaneShape w) (neg : Bool)
    (dst src : Fin 32) : SailM Unit := do
  let datasize := w
  let esize := g.bits
  let d := dst.val
  let n := src.val
  (CheckFPAdvSIMDEnabled64 ())
  let operand ← (( do ((Sail.BitVec.castWidth ) <$> (V_read n datasize)) ) : SailM
    (BitVec datasize) )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4862)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let element ← (( do (undefined_int_at (← occLabel 4863) ()) ) : SailM Int )
  let sat ← (( do (undefined_bool_at (← occLabel 4864) ()) ) : SailM Bool )
  let (element, result, sat) ← loop esize g.lanes neg operand element result sat
  (V_set d datasize (Sail.BitVec.castWidth result))

theorem model_run {w : Nat} (g : LaneShape w) (neg : Bool) (d n : Fin 32) :
    SatResultEquation (model g neg d n) (sites g neg) d (value g neg n) := by
  intro s
  have exactModel : model g neg d n = phases g neg d n := rfl
  rw [exactModel]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  have runs (operand : BitVec w) (element : Int) (result : BitVec w) (sat : Bool) (t : State) :=
      loop_run g neg operand (element, result, sat) t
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
end SatNegAbs

namespace SatAdd
def arithmetic (is_unsigned : Bool) (x y : Int) : Int :=
  x + y

private abbrev Carry (w : Nat) := Int × Int × BitVec w × Bool × Int

def input {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (operand1 operand2 : BitVec w)
    (i : Nat) : Int :=
  let x := extendedLane is_unsigned (element operand1 i g.bits)
  let y := extendedLane is_unsigned (element operand2 i g.bits)
  arithmetic is_unsigned x y

def lane {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (operand1 operand2 : BitVec w) (i : Nat) :
    BitVec g.bits × Bool := clip g.bits is_unsigned (input g is_unsigned operand1 operand2 i)

private def step {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (acc : Carry w) (i : Nat) : Carry w :=
  let x := extendedLane is_unsigned (element operand1 i g.bits)
  let y := extendedLane is_unsigned (element operand2 i g.bits)
  let raw := arithmetic is_unsigned x y
  let clipped := clip g.bits is_unsigned raw
  (x, y, insert acc.2.2.1 i g.bits clipped.1, clipped.2, raw)

private def body {datasize : Nat} (esize : Nat) (is_unsigned : Bool)
    (operand1 operand2 : BitVec datasize) (e : Int) (acc : Carry datasize) :
    SailM (ForInStep (Carry datasize)) := do
  let (_, _, result, _, _) := acc
  let next ← do
    let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let w__1 ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
    let element1 : Int := (w__1 : Int)
    let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
      (BitVec esize) )
    let w__3 ← (( do (asl_Int w__2 is_unsigned) ) : SailM Int )
    let element2 : Int := (w__3 : Int)
    let sum : Int := (element1 +i element2)
    let (__tup_0, __tup_1) ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ sum esize is_unsigned)) )
      : SailM ((BitVec esize) × Bool) )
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
    (pure ((element1, element2, result, sat, sum)))
  pure (.yield next)

private theorem body_run {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (i : Nat) (hi : i < g.lanes) (acc : Carry w) (s : State) :
    body g.bits is_unsigned operand1 operand2 i acc s =
      .ok (.yield (step g is_unsigned operand1 operand2 acc i))
        (mark (lane g is_unsigned operand1 operand2 i).2 (BtiStep.bumpsState
          (satSites is_unsigned) s)) := by
  have fit := g.inBounds i hi
  simp only [body, step, lane, input, arithmetic, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand1 i g.bits fit, element_run operand2 i g.bits fit,
        extendedLane_run g.positive,
    Sail.BitVec.castWidth_eq, sat_run g.positive, insert_run acc.2.2.1 i g.bits _ fit,
    pure, EStateM.pure] <;>
      repeat' (first | rfl | split <;> rename_i h <;> simp only [mark, h, ↓reduceIte])

private def loop {w : Nat} (esize : Nat) (elements : Int) (is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (element1 : Int) (element2 : Int) (result : BitVec w)
        (sat : Bool) (sum : Int) : SailM (Carry w) :=
  let datasize := w
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, result, sat, sum)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, result, sat, sum) := loop_vars
        loop_vars ← do
          let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
            (BitVec esize) )
          let w__1 ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
          let element1 : Int := (w__1 : Int)
          let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
            (BitVec esize) )
          let w__3 ← (( do (asl_Int w__2 is_unsigned) ) : SailM Int )
          let element2 : Int := (w__3 : Int)
          let sum : Int := (element1 +i element2)
          let (__tup_0, __tup_1) ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ sum esize is_unsigned)) )
            : SailM ((BitVec esize) × Bool) )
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
          (pure ((element1, element2, result, sat, sum)))
      (pure loop_vars)) ) : SailM (Int × Int × (BitVec datasize) × Bool × Int) )

private theorem loop_run {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (acc : Carry w) (s : State) :
    (let (element1, element2, result, sat, sum) :=
        acc; loop g.bits g.lanes is_unsigned operand1 operand2 element1 element2 result sat sum) s =
      .ok ((List.range' 0 g.lanes).foldl (step g is_unsigned operand1 operand2) acc)
        (mark (pack g (lane g is_unsigned operand1 operand2)).2
          (BtiStep.bumpsState (List.replicate g.lanes (satSites is_unsigned)).flatten s)) := by
  rcases acc with ⟨element1, element2, result, sat, sum⟩
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (element1, element2, result, sat, sum)
      (body g.bits is_unsigned operand1 operand2)) (fun v => pure v) s = _
  simp only [EStateM.bind, satForIn_run _ _ _ _ _ (body_run g is_unsigned operand1 operand2),
      pure, EStateM.pure, pack]

private theorem project {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (acc : Carry w) :
    ((List.range' 0 g.lanes).foldl (step g is_unsigned operand1 operand2) acc).2.2.1 =
      (pack g (lane g is_unsigned operand1 operand2)).1 :=
  pack_project g (·.2.2.1) (step g is_unsigned operand1 operand2)
      (lane g is_unsigned operand1 operand2)
    (fun _ _ => rfl) acc

def sites {w : Nat} (g : LaneShape w) (is_unsigned : Bool) : List Nat :=
  [4865, 4866, 4867, 4868, 4869] ++ (List.replicate g.lanes (satSites is_unsigned)).flatten

def value {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (n m : Fin 32) (rgs : Regs) :
    BitVec w × Bool := pack g (lane g is_unsigned (readV n w rgs) (readV m w rgs))

def model {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd d.val w g.lanes
      g.bits m.val n.val is_unsigned

private def phases {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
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
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4865)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let element1 ← (( do (undefined_int_at (← occLabel 4866) ()) ) : SailM Int )
  let element2 ← (( do (undefined_int_at (← occLabel 4867) ()) ) : SailM Int )
  let sum ← (( do (undefined_int_at (← occLabel 4868) ()) ) : SailM Int )
  let sat ← (( do (undefined_bool_at (← occLabel 4869) ()) ) : SailM Bool )
  let (element1, element2, result, sat,
      sum) ← loop esize g.lanes is_unsigned operand1 operand2 element1 element2 result sat sum
  (V_set d datasize (Sail.BitVec.castWidth result))

theorem model_run {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (d n m : Fin 32) :
    SatResultEquation (model g is_unsigned d n m) (sites g is_unsigned) d
        (value g is_unsigned n m) := by
  intro s
  have exactModel : model g is_unsigned d n m = phases g is_unsigned d n m := rfl
  rw [exactModel]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  have runs (operand1 operand2 : BitVec w) (element1 : Int) (element2 : Int) (result : BitVec w)
      (sat : Bool) (sum : Int) (t : State) :=
      loop_run g is_unsigned operand1 operand2 (element1, element2, result, sat, sum) t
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
end SatAdd

namespace SatSub
def arithmetic (is_unsigned : Bool) (x y : Int) : Int :=
  x - y

private abbrev Carry (w : Nat) := Int × Int × Int × BitVec w × Bool

def input {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (operand1 operand2 : BitVec w)
    (i : Nat) : Int :=
  let x := extendedLane is_unsigned (element operand1 i g.bits)
  let y := extendedLane is_unsigned (element operand2 i g.bits)
  arithmetic is_unsigned x y

def lane {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (operand1 operand2 : BitVec w) (i : Nat) :
    BitVec g.bits × Bool := clip g.bits is_unsigned (input g is_unsigned operand1 operand2 i)

private def step {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (acc : Carry w) (i : Nat) : Carry w :=
  let x := extendedLane is_unsigned (element operand1 i g.bits)
  let y := extendedLane is_unsigned (element operand2 i g.bits)
  let raw := arithmetic is_unsigned x y
  let clipped := clip g.bits is_unsigned raw
  (raw, x, y, insert acc.2.2.2.1 i g.bits clipped.1, clipped.2)

private def body {datasize : Nat} (esize : Nat) (is_unsigned : Bool)
    (operand1 operand2 : BitVec datasize) (e : Int) (acc : Carry datasize) :
    SailM (ForInStep (Carry datasize)) := do
  let (_, _, _, result, _) := acc
  let next ← do
    let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let w__1 ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
    let element1 : Int := (w__1 : Int)
    let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
      (BitVec esize) )
    let w__3 ← (( do (asl_Int w__2 is_unsigned) ) : SailM Int )
    let element2 : Int := (w__3 : Int)
    let diff : Int := (element1 -i element2)
    let (__tup_0, __tup_1) ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ diff esize is_unsigned)) )
      : SailM ((BitVec esize) × Bool) )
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
    (pure ((diff, element1, element2, result, sat)))
  pure (.yield next)

private theorem body_run {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (i : Nat) (hi : i < g.lanes) (acc : Carry w) (s : State) :
    body g.bits is_unsigned operand1 operand2 i acc s =
      .ok (.yield (step g is_unsigned operand1 operand2 acc i))
        (mark (lane g is_unsigned operand1 operand2 i).2 (BtiStep.bumpsState
          (satSites is_unsigned) s)) := by
  have fit := g.inBounds i hi
  simp only [body, step, lane, input, arithmetic, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand1 i g.bits fit, element_run operand2 i g.bits fit,
        extendedLane_run g.positive,
    Sail.BitVec.castWidth_eq, sat_run g.positive, insert_run acc.2.2.2.1 i g.bits _ fit,
    pure, EStateM.pure] <;>
      repeat' (first | rfl | split <;> rename_i h <;> simp only [mark, h, ↓reduceIte])

private def loop {w : Nat} (esize : Nat) (elements : Int) (is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (diff : Int) (element1 : Int) (element2 : Int)
        (result : BitVec w) (sat : Bool) : SailM (Carry w) :=
  let datasize := w
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (diff, element1, element2, result, sat)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (diff, element1, element2, result, sat) := loop_vars
        loop_vars ← do
          let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
            (BitVec esize) )
          let w__1 ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
          let element1 : Int := (w__1 : Int)
          let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
            (BitVec esize) )
          let w__3 ← (( do (asl_Int w__2 is_unsigned) ) : SailM Int )
          let element2 : Int := (w__3 : Int)
          let diff : Int := (element1 -i element2)
          let (__tup_0, __tup_1) ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ diff esize is_unsigned)) )
            : SailM ((BitVec esize) × Bool) )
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
          (pure ((diff, element1, element2, result, sat)))
      (pure loop_vars)) ) : SailM (Int × Int × Int × (BitVec datasize) × Bool) )

private theorem loop_run {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (acc : Carry w) (s : State) :
    (let (diff, element1, element2, result, sat) :=
        acc; loop g.bits g.lanes is_unsigned operand1 operand2 diff element1 element2 result sat)
        s =
      .ok ((List.range' 0 g.lanes).foldl (step g is_unsigned operand1 operand2) acc)
        (mark (pack g (lane g is_unsigned operand1 operand2)).2
          (BtiStep.bumpsState (List.replicate g.lanes (satSites is_unsigned)).flatten s)) := by
  rcases acc with ⟨diff, element1, element2, result, sat⟩
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (diff, element1, element2, result, sat)
      (body g.bits is_unsigned operand1 operand2)) (fun v => pure v) s = _
  simp only [EStateM.bind, satForIn_run _ _ _ _ _ (body_run g is_unsigned operand1 operand2),
      pure, EStateM.pure, pack]

private theorem project {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
    (operand1 operand2 : BitVec w) (acc : Carry w) :
    ((List.range' 0 g.lanes).foldl (step g is_unsigned operand1 operand2) acc).2.2.2.1 =
      (pack g (lane g is_unsigned operand1 operand2)).1 :=
  pack_project g (·.2.2.2.1) (step g is_unsigned operand1 operand2)
      (lane g is_unsigned operand1 operand2)
    (fun _ _ => rfl) acc

def sites {w : Nat} (g : LaneShape w) (is_unsigned : Bool) : List Nat :=
  [4963, 4964, 4965, 4966, 4967] ++ (List.replicate g.lanes (satSites is_unsigned)).flatten

def value {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (n m : Fin 32) (rgs : Regs) :
    BitVec w × Bool := pack g (lane g is_unsigned (readV n w rgs) (readV m w rgs))

def model {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd d.val w g.lanes
      g.bits m.val n.val is_unsigned

private def phases {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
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
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4963)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let element1 ← (( do (undefined_int_at (← occLabel 4964) ()) ) : SailM Int )
  let element2 ← (( do (undefined_int_at (← occLabel 4965) ()) ) : SailM Int )
  let diff ← (( do (undefined_int_at (← occLabel 4966) ()) ) : SailM Int )
  let sat ← (( do (undefined_bool_at (← occLabel 4967) ()) ) : SailM Bool )
  let (diff, element1, element2, result,
      sat) ← loop esize g.lanes is_unsigned operand1 operand2 diff element1 element2 result sat
  (V_set d datasize (Sail.BitVec.castWidth result))

theorem model_run {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (d n m : Fin 32) :
    SatResultEquation (model g is_unsigned d n m) (sites g is_unsigned) d
        (value g is_unsigned n m) := by
  intro s
  have exactModel : model g is_unsigned d n m = phases g is_unsigned d n m := rfl
  rw [exactModel]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  have runs (operand1 operand2 : BitVec w) (diff : Int) (element1 : Int) (element2 : Int)
      (result : BitVec w) (sat : Bool) (t : State) :=
      loop_run g is_unsigned operand1 operand2 (diff, element1, element2, result, sat) t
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
end SatSub

namespace SatMixedAdd
def arithmetic (is_unsigned : Bool) (x y : Int) : Int :=
  x + y

private abbrev Carry (w : Nat) := Int × Int × BitVec w × Bool

def input {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (operand operand2 : BitVec w)
    (i : Nat) : Int :=
  let x := extendedLane (!is_unsigned) (element operand i g.bits)
  let y := extendedLane is_unsigned (element operand2 i g.bits)
  arithmetic is_unsigned x y

def lane {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (operand operand2 : BitVec w) (i : Nat) :
    BitVec g.bits × Bool := clip g.bits is_unsigned (input g is_unsigned operand operand2 i)

private def step {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
    (operand operand2 : BitVec w) (acc : Carry w) (i : Nat) : Carry w :=
  let x := extendedLane (!is_unsigned) (element operand i g.bits)
  let y := extendedLane is_unsigned (element operand2 i g.bits)
  let raw := arithmetic is_unsigned x y
  let clipped := clip g.bits is_unsigned raw
  (x, y, insert acc.2.2.1 i g.bits clipped.1, clipped.2)

private def body {datasize : Nat} (esize : Nat) (is_unsigned : Bool)
    (operand operand2 : BitVec datasize) (e : Int) (acc : Carry datasize) :
    SailM (ForInStep (Carry datasize)) := do
  let (_, _, result, _) := acc
  let next ← do
    let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) : SailM
      (BitVec esize) )
    let w__1 ← (( do (asl_Int w__0 (! is_unsigned)) ) : SailM Int )
    let op1 : Int := (w__1 : Int)
    let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
      (BitVec esize) )
    let w__3 ← (( do (asl_Int w__2 is_unsigned) ) : SailM Int )
    let op2 : Int := (w__3 : Int)
    let (__tup_0, __tup_1) ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ (op1 +i op2) esize
        is_unsigned)) ) : SailM ((BitVec esize) × Bool) )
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
    (pure ((op1, op2, result, sat)))
  pure (.yield next)

private theorem body_run {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
    (operand operand2 : BitVec w) (i : Nat) (hi : i < g.lanes) (acc : Carry w) (s : State) :
    body g.bits is_unsigned operand operand2 i acc s =
      .ok (.yield (step g is_unsigned operand operand2 acc i))
        (mark (lane g is_unsigned operand operand2 i).2 (BtiStep.bumpsState
          (satSites is_unsigned) s)) := by
  have fit := g.inBounds i hi
  simp only [body, step, lane, input, arithmetic, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand i g.bits fit, element_run operand2 i g.bits fit,
        extendedLane_run g.positive,
    Sail.BitVec.castWidth_eq, sat_run g.positive, insert_run acc.2.2.1 i g.bits _ fit,
    pure, EStateM.pure] <;>
      repeat' (first | rfl | split <;> rename_i h <;> simp only [mark, h, ↓reduceIte])

private def loop {w : Nat} (esize : Nat) (elements : Int) (is_unsigned : Bool)
    (operand operand2 : BitVec w) (op1 : Int) (op2 : Int) (result : BitVec w)
        (sat : Bool) : SailM (Carry w) :=
  let datasize := w
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (op1, op2, result, sat)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (op1, op2, result, sat) := loop_vars
        loop_vars ← do
          let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) : SailM
            (BitVec esize) )
          let w__1 ← (( do (asl_Int w__0 (! is_unsigned)) ) : SailM Int )
          let op1 : Int := (w__1 : Int)
          let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
            (BitVec esize) )
          let w__3 ← (( do (asl_Int w__2 is_unsigned) ) : SailM Int )
          let op2 : Int := (w__3 : Int)
          let (__tup_0, __tup_1) ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ (op1 +i op2) esize
              is_unsigned)) ) : SailM ((BitVec esize) × Bool) )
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
          (pure ((op1, op2, result, sat)))
      (pure loop_vars)) ) : SailM (Int × Int × (BitVec datasize) × Bool) )

private theorem loop_run {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
    (operand operand2 : BitVec w) (acc : Carry w) (s : State) :
    (let (op1, op2, result, sat) :=
        acc; loop g.bits g.lanes is_unsigned operand operand2 op1 op2 result sat) s =
      .ok ((List.range' 0 g.lanes).foldl (step g is_unsigned operand operand2) acc)
        (mark (pack g (lane g is_unsigned operand operand2)).2
          (BtiStep.bumpsState (List.replicate g.lanes (satSites is_unsigned)).flatten s)) := by
  rcases acc with ⟨op1, op2, result, sat⟩
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (op1, op2, result, sat)
      (body g.bits is_unsigned operand operand2)) (fun v => pure v) s = _
  simp only [EStateM.bind, satForIn_run _ _ _ _ _ (body_run g is_unsigned operand operand2),
      pure, EStateM.pure, pack]

private theorem project {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
    (operand operand2 : BitVec w) (acc : Carry w) :
    ((List.range' 0 g.lanes).foldl (step g is_unsigned operand operand2) acc).2.2.1 =
      (pack g (lane g is_unsigned operand operand2)).1 :=
  pack_project g (·.2.2.1) (step g is_unsigned operand operand2)
      (lane g is_unsigned operand operand2)
    (fun _ _ => rfl) acc

def sites {w : Nat} (g : LaneShape w) (is_unsigned : Bool) : List Nat :=
  [5013, 5014, 5015, 5016] ++ (List.replicate g.lanes (satSites is_unsigned)).flatten

def value {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (d n : Fin 32) (rgs : Regs) :
    BitVec w × Bool := pack g (lane g is_unsigned (readV n w rgs) (readV d w rgs))

def model {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd d.val w g.lanes g.bits n.val
      is_unsigned

private def phases {w : Nat} (g : LaneShape w) (is_unsigned : Bool)
    (dst src : Fin 32) : SailM Unit := do
  let datasize := w
  let esize := g.bits
  let d := dst.val
  let n := src.val
  (CheckFPAdvSIMDEnabled64 ())
  let operand ← (( do ((Sail.BitVec.castWidth ) <$> (V_read n datasize)) ) : SailM
    (BitVec datasize) )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 5013)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let operand2 ← (( do ((Sail.BitVec.castWidth ) <$> (V_read d datasize)) ) : SailM
    (BitVec datasize) )
  let op1 ← (( do (undefined_int_at (← occLabel 5014) ()) ) : SailM Int )
  let op2 ← (( do (undefined_int_at (← occLabel 5015) ()) ) : SailM Int )
  let sat ← (( do (undefined_bool_at (← occLabel 5016) ()) ) : SailM Bool )
  let (op1, op2, result, sat) ← loop esize g.lanes is_unsigned operand operand2 op1 op2 result sat
  (V_set d datasize (Sail.BitVec.castWidth result))

theorem model_run {w : Nat} (g : LaneShape w) (is_unsigned : Bool) (d n : Fin 32) :
    SatResultEquation (model g is_unsigned d n) (sites g is_unsigned) d
        (value g is_unsigned d n) := by
  intro s
  have exactModel : model g is_unsigned d n = phases g is_unsigned d n := rfl
  rw [exactModel]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  have runs (operand operand2 : BitVec w) (op1 : Int) (op2 : Int) (result : BitVec w)
      (sat : Bool) (t : State) := loop_run g is_unsigned operand operand2 (op1, op2, result, sat) t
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
end SatMixedAdd

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatKernelA
