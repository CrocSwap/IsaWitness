/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize

/-! # `FormsStep` saturating narrowing kernel (D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowKernel

abbrev Shift := { amount : Int // 0 < amount }

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]


inductive Placement : Nat → Nat → Type where
  | low {w : Nat} (legal : Width w) (bound : w < 128) : Placement w w
  | high : Placement 64 128

def Placement.part {w f : Nat} : Placement w f → Nat
  | .low _ _ => 0
  | .high => 1

def shifted (x : Int) (shift : Shift) (rounding : Bool) : Int :=
  let biased := if rounding then x + Int.shiftl 1 (Sail.Int.toNatChecked (shift.val - 1)) else x
  Int.shiftr biased (Sail.Int.toNatChecked shift.val)

namespace Extract

def readLane {w : Nat} (esize : Nat) (operand : BitVec w) (i : Int) :
    SailM (BitVec (2 * esize)) :=
  Sail.BitVec.castWidth <$> Elem_read operand i (Sail.Int.toNatChecked (2 * (esize : Int)))

abbrev Carry (esize w : Nat) := BitVec (2 * esize) × BitVec w × Bool

def lane {w : Nat} (esize : Nat) (is_unsigned : Bool) (operand : BitVec (2 * w)) (i : Nat) :
    BitVec esize × Bool :=
  let raw := element operand i (2 * esize)
  let x := extendedLane is_unsigned raw
  clip esize is_unsigned x

def body (datasize esize : Nat) (is_unsigned : Bool) (operand : BitVec (2 * datasize))
    (e : Int) (acc : Carry esize datasize) : SailM (ForInStep (Carry esize datasize)) := do
  let (_, result, _) := acc
  let out ← do
    let w__0 ← readLane esize operand e
    let element := (w__0 : (BitVec (2 * esize)))
    let w__1 ← (( do (asl_Int element is_unsigned) ) : SailM Int )
    let (__tup_0, __tup_1) ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ w__1 esize is_unsigned)) )
      : SailM ((BitVec esize) × Bool) )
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
  pure (.yield out)

end Extract

namespace ExtractUnsigned

def readLane {w : Nat} (esize : Nat) (operand : BitVec w) (i : Int) :
    SailM (BitVec (2 * esize)) :=
  Sail.BitVec.castWidth <$> Elem_read operand i (Sail.Int.toNatChecked (2 * (esize : Int)))

abbrev Carry (esize w : Nat) := BitVec (2 * esize) × BitVec w × Bool

def lane {w : Nat} (esize : Nat) (operand : BitVec (2 * w)) (i : Nat) :
    BitVec esize × Bool :=
  let raw := element operand i (2 * esize)
  let x := raw.toInt
  clip esize true x

def body (datasize esize : Nat) (operand : BitVec (2 * datasize))
    (e : Int) (acc : Carry esize datasize) : SailM (ForInStep (Carry esize datasize)) := do
  let (_, result, _) := acc
  let out ← do
    let w__0 ← readLane esize operand e
    let element := (w__0 : (BitVec (2 * esize)))
    let (__tup_0, __tup_1) ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (UnsignedSatQ
        (BitVec.toInt element) esize)) ) : SailM ((BitVec esize) × Bool) )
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
  pure (.yield out)

end ExtractUnsigned

namespace Shift

def readLane {w : Nat} (esize : Nat) (operand : BitVec w) (i : Int) :
    SailM (BitVec (2 * esize)) :=
  Sail.BitVec.castWidth <$> Elem_read operand i (Sail.Int.toNatChecked (2 * (esize : Int)))

abbrev Carry (esize w : Nat) := Int × BitVec w × Bool

def lane {w : Nat} (esize : Nat) (round : Bool) (shift : Shift) (is_unsigned : Bool)
    (operand : BitVec (w * 2)) (i : Nat) :
    BitVec esize × Bool :=
  let raw := element operand i (2 * esize)
  let x := shifted (extendedLane is_unsigned raw) shift round
  clip esize is_unsigned x

def body (datasize esize : Nat) (round : Bool) (shift : Shift) (is_unsigned : Bool)
    (operand : BitVec (datasize * 2))
    (e : Int) (acc : Carry esize datasize) : SailM (ForInStep (Carry esize datasize)) := do
  let (_, result, _) := acc
  let shift := shift.val
  let out ← do
    let w__0 ← readLane esize operand e
    let w__1 ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
    let w__2 ← (( do (RShr w__1 shift round) ) : SailM Int )
    let element : Int := (w__2 : Int)
    let (__tup_0, __tup_1) ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ element esize is_unsigned))
      ) : SailM ((BitVec esize) × Bool) )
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
    (pure ((element, result, sat)))
  pure (.yield out)

end Shift

namespace ShiftUnsigned

def readLane {w : Nat} (esize : Nat) (operand : BitVec w) (i : Int) :
    SailM (BitVec (2 * esize)) :=
  Sail.BitVec.castWidth <$> Elem_read operand i (Sail.Int.toNatChecked (2 * (esize : Int)))

abbrev Carry (esize w : Nat) := Int × BitVec w × Bool

def lane {w : Nat} (esize : Nat) (round : Bool) (shift : Shift) (operand : BitVec (w * 2))
    (i : Nat) :
    BitVec esize × Bool :=
  let raw := element operand i (2 * esize)
  let x := shifted (raw.toInt) shift round
  clip esize true x

def body (datasize esize : Nat) (round : Bool) (shift : Shift) (operand : BitVec (datasize * 2))
    (e : Int) (acc : Carry esize datasize) : SailM (ForInStep (Carry esize datasize)) := do
  let (_, result, _) := acc
  let shift := shift.val
  let out ← do
    let w__0 ← readLane esize operand e
    let w__1 ← (( do (RShr (BitVec.toInt w__0) shift round) ) : SailM Int )
    let element : Int := (w__1 : Int)
    let (__tup_0, __tup_1) ← (( do
      ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (UnsignedSatQ element esize)) )
      : SailM ((BitVec esize) × Bool) )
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
  pure (.yield out)

end ShiftUnsigned



def Placement.value {w f : Nat} (p : Placement w f) (d : Fin 32) (x : BitVec w)
    (r : Regs) : BitVec f :=
  match p with
  | .low _ _ => x
  | .high => Parts.write true d x r

theorem Placement.value_run {w f : Nat} (p : Placement w f) (d : Fin 32) (x : BitVec w)
    (s : State) :
    Vpart_set d.val p.part w x s = V_set d.val f (p.value d x s.regs) s := by
  cases p with
  | high => exact Parts.write_run true d x s
  | low legal bound =>
    have reg : (((d.val : Int) ≥b 0) && ((d.val : Int) ≤b 31)) = true := by
      have lim := d.isLt
      simp [GE.ge]
      omega
    rcases legal with rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Vpart_set, Placement.part, Placement.value, reg, Bool.true_or,
        Bool.true_and,
      Int.reduceBEq, Nat.reduceBEq, Nat.reduceLT, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte, ArmFull.assert, PreSail.assert, bind, EStateM.bind, pure, EStateM.pure,
      Sail.BitVec.castWidth_eq] <;> first | rfl | omega

structure Geometry (f : Nat) where
  small : Nat
  lanes : LaneShape small
  sourceWidth : Width (2 * small)
  placement : Placement small f
  legal : Width f

def Geometry.scalar (size : BitVec 2) : Geometry (8 <<< size.toNat) where
  small := 8 <<< size.toNat
  lanes := LaneShape.scalar size
  sourceWidth := by
    unfold Width
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;> decide
  placement := .low (LaneShape.scalar size).legal (by
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;> decide)
  legal := (LaneShape.scalar size).legal

def Geometry.vector (high : Bool) (l : Layout false) : Geometry (dataSize high) := by
  cases high
  · exact ⟨64, LaneShape.vector l, dataSize_legal true, .low (dataSize_legal false) (by decide),
      dataSize_legal false⟩
  · exact ⟨64, LaneShape.vector l, dataSize_legal true, .high, dataSize_legal true⟩

private theorem twice (n : Nat) : Sail.Int.toNatChecked ((2 : Int) * n) = 2 * n := by
  unfold Sail.Int.toNatChecked
  rw [ite_eq_left (by omega)]
  omega

private theorem timesTwo (n : Nat) : Sail.Int.toNatChecked ((n : Int) * 2) = n * 2 := by
  unfold Sail.Int.toNatChecked
  rw [ite_eq_left (by omega)]
  omega

private theorem wideBound {f : Nat} (g : Geometry f) (i : Nat) (hi : i < g.lanes.lanes) :
    (i + 1) * (2 * g.lanes.bits) ≤ 2 * g.small := by
  have h := Nat.mul_le_mul_left 2 (g.lanes.inBounds i hi)
  simpa [Nat.mul_left_comm] using h

private theorem wideBoundRight {f : Nat} (g : Geometry f) (i : Nat) (hi : i < g.lanes.lanes) :
    (i + 1) * (2 * g.lanes.bits) ≤ g.small * 2 := by
  rw [Nat.mul_comm g.small]
  exact wideBound g i hi

private theorem shifted_run (x : Int) (shift : Shift) (rounding : Bool) (s : State) :
    RShr x shift.val rounding s = .ok (shifted x shift rounding) s := by
  have pos : (shift.val >b 0) = true := decide_eq_true shift.property
  cases rounding <;>
    simp only [shifted, RShr, pos, ArmFull.assert, PreSail.assert, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] <;> rfl

namespace Extract

private def readWide (n w : Nat) : SailM (BitVec (2 * w)) :=
  Sail.BitVec.castWidth <$> V_read n (Sail.Int.toNatChecked ((2 : Int) * w))

private def step {w : Nat} (esize : Nat) (is_unsigned : Bool) (operand : BitVec (2 * w))
    (acc : Carry esize w) (i : Nat) : Carry esize w :=
  let raw := element operand i (2 * esize)
  let x := extendedLane is_unsigned raw
  let out := clip esize is_unsigned x
  (raw, insert acc.2.1 i esize out.1, out.2)

private theorem body_run {f : Nat} (g : Geometry f) (is_unsigned : Bool) (operand : BitVec
    (2 * g.small))
    (i : Nat) (hi : i < g.lanes.lanes) (acc : Carry g.lanes.bits g.small) (s : State) :
    body g.small g.lanes.bits is_unsigned operand i acc s =
      .ok (.yield (step g.lanes.bits is_unsigned operand acc i))
        (mark (lane g.lanes.bits is_unsigned operand i).2 (BtiStep.bumpsState
          (satSites is_unsigned) s)) := by
  have hiRead := wideBound g i hi
  have hiWrite := g.lanes.inBounds i hi
  have elemCast : readLane g.lanes.bits operand i s = .ok (element operand i
      (2 * g.lanes.bits)) s := by
    unfold readLane
    generalize h : Sail.Int.toNatChecked (2 * (g.lanes.bits : Int)) = size
    have eq : size = 2 * g.lanes.bits := h.symm.trans (twice _)
    clear h
    subst size
    simp only [Functor.map, EStateM.map, element_run operand i (2 * g.lanes.bits) hiRead,
      Sail.BitVec.castWidth_eq]
  simp only [body, step, lane, bind, EStateM.bind, elemCast, Functor.map, EStateM.map,
    extendedLane_run (show 0 < 2 * g.lanes.bits from by
      have h := g.lanes.positive; omega), Sail.BitVec.castWidth_eq, sat_run g.lanes.positive,
    insert_run acc.2.1 i g.lanes.bits _ hiWrite, pure, EStateM.pure]
  split <;> rename_i h <;> simp only [mark, h, ↓reduceIte] <;> rfl

private def loop (datasize esize : Nat) (elements : Int) (is_unsigned : Bool)
    (operand : BitVec (2 * datasize)) (element : BitVec (2 * esize)) (result : BitVec datasize)
        (sat : Bool) :
    SailM (Carry esize datasize) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element, result, sat)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element, result, sat) := loop_vars
        loop_vars ← do
          let w__0 ← readLane esize operand e
          let element := (w__0 : (BitVec (2 * esize)))
          let w__1 ← (( do (asl_Int element is_unsigned) ) : SailM Int )
          let (__tup_0, __tup_1) ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (SatQ w__1 esize is_unsigned)) )
            : SailM ((BitVec esize) × Bool) )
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
      (pure loop_vars)) ) : SailM ((BitVec (2 * esize)) × (BitVec datasize) × Bool) )

private theorem loop_run {f : Nat} (g : Geometry f) (is_unsigned : Bool) (operand : BitVec
    (2 * g.small))
    (initial : BitVec (2 * g.lanes.bits)) (seed : BitVec g.small) (sat : Bool) (s : State) :
    loop g.small g.lanes.bits g.lanes.lanes is_unsigned operand initial seed sat s =
      .ok ((List.range' 0 g.lanes.lanes).foldl (step g.lanes.bits is_unsigned operand) (initial,
          seed, sat))
        (mark (pack g.lanes (lane g.lanes.bits is_unsigned operand)).2
          (BtiStep.bumpsState (List.replicate g.lanes.lanes
          (satSites is_unsigned)).flatten s)) := by
  change EStateM.bind (forIn (m := SailM) (RangeFold.bounds g.lanes.lanes) (initial, seed, sat)
    (body g.small g.lanes.bits is_unsigned operand)) (fun v => pure v) s = _
  simp only [EStateM.bind, satForIn_run _ _ _ _ _ (body_run g is_unsigned operand), pure,
      EStateM.pure, pack]

private theorem project {f : Nat} (g : Geometry f) (is_unsigned : Bool) (operand : BitVec
    (2 * g.small))
    (acc : Carry g.lanes.bits g.small) :
    ((List.range' 0 g.lanes.lanes).foldl (step g.lanes.bits is_unsigned operand) acc).2.1 =
      (pack g.lanes (lane g.lanes.bits is_unsigned operand)).1 :=
  pack_project g.lanes (·.2.1) (step g.lanes.bits is_unsigned operand)
      (lane g.lanes.bits is_unsigned operand)
    (fun _ _ => rfl) acc

def sites {f : Nat} (g : Geometry f) (is_unsigned : Bool) : List Nat :=
  [4968, 4969, 4970] ++ (List.replicate g.lanes.lanes (satSites is_unsigned)).flatten

def value {f : Nat} (g : Geometry f) (is_unsigned : Bool) (d n : Fin 32)
    (r : Regs) : BitVec f × Bool :=
  let out := pack g.lanes (lane g.lanes.bits is_unsigned (readV n (2 * g.small) r))
  (g.placement.value d out.1 r, out.2)

def model {f : Nat} (g : Geometry f) (is_unsigned : Bool) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd d.val g.small g.lanes.lanes
      g.lanes.bits n.val g.placement.part is_unsigned

private def phases {f : Nat} (g : Geometry f) (is_unsigned : Bool)
    (dst src : Fin 32) : SailM Unit := do
  let datasize := g.small
  let esize := g.lanes.bits
  let d := dst.val
  let n := src.val
  let part := g.placement.part
  (CheckFPAdvSIMDEnabled64 ())
  let operand ← readWide n datasize
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4968)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let element ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4969)
      (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
  let sat ← (( do (undefined_bool_at (← occLabel 4970) ()) ) : SailM Bool )
  let (_, result, _) ← loop datasize esize g.lanes.lanes is_unsigned operand element result sat
  Vpart_set d part datasize (Sail.BitVec.castWidth result)

theorem model_run {f : Nat} (g : Geometry f) (is_unsigned : Bool) (d n : Fin 32) :
    SatResultEquation (model g is_unsigned d n) (sites g is_unsigned) d
        (value g is_unsigned d n) := by
  intro s
  have exactModel : model g is_unsigned d n = phases g is_unsigned d n := rfl
  rw [exactModel]
  have legal : Width (2 * g.small) := g.sourceWidth
  have read (t : State) : readWide n.val g.small t = .ok (readV n (2 * g.small) t.regs) t := by
    unfold readWide
    generalize h : Sail.Int.toNatChecked ((2 : Int) * g.small) = size
    have eq : size = (2 * g.small) := h.symm.trans (twice _)
    clear h
    subst size
    simp only [Functor.map, EStateM.map, readV_run n (2 * g.small) legal t,
        Sail.BitVec.castWidth_eq]
  have placed (v : BitVec g.small) (sat : Bool) (ks : List Nat) (t : State) :
      g.placement.value d v (mark sat
          (BtiStep.bumpsState ks t)).regs = g.placement.value d v t.regs := by
    cases g with
    | mk w layout legal place overall =>
      cases place <;> cases sat <;> simp [mark, Placement.value, Parts.write, Parts.read,
        bumpsState_regs, setQC, readV]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      read, twice, timesTwo, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, loop_run, project, value, sites, bumps_append,
      Placement.value_run, placed]
    rfl

end Extract

namespace ExtractUnsigned

private def readWide (n w : Nat) : SailM (BitVec (2 * w)) :=
  Sail.BitVec.castWidth <$> V_read n (Sail.Int.toNatChecked ((2 : Int) * w))

private def step {w : Nat} (esize : Nat) (operand : BitVec (2 * w))
    (acc : Carry esize w) (i : Nat) : Carry esize w :=
  let raw := element operand i (2 * esize)
  let x := raw.toInt
  let out := clip esize true x
  (raw, insert acc.2.1 i esize out.1, out.2)

private theorem body_run {f : Nat} (g : Geometry f) (operand : BitVec (2 * g.small))
    (i : Nat) (hi : i < g.lanes.lanes) (acc : Carry g.lanes.bits g.small) (s : State) :
    body g.small g.lanes.bits operand i acc s =
      .ok (.yield (step g.lanes.bits operand acc i))
        (mark (lane g.lanes.bits operand i).2 (BtiStep.bumpsState (bareSites true) s)) := by
  have hiRead := wideBound g i hi
  have hiWrite := g.lanes.inBounds i hi
  have elemCast : readLane g.lanes.bits operand i s = .ok (element operand i
      (2 * g.lanes.bits)) s := by
    unfold readLane
    generalize h : Sail.Int.toNatChecked (2 * (g.lanes.bits : Int)) = size
    have eq : size = 2 * g.lanes.bits := h.symm.trans (twice _)
    clear h
    subst size
    simp only [Functor.map, EStateM.map, element_run operand i (2 * g.lanes.bits) hiRead,
      Sail.BitVec.castWidth_eq]
  simp only [body, step, lane, bind, EStateM.bind, elemCast, Functor.map, EStateM.map,
    extendedLane_run (show 0 < 2 * g.lanes.bits from by
      have h := g.lanes.positive; omega), Sail.BitVec.castWidth_eq, unsignedSat_run,
    insert_run acc.2.1 i g.lanes.bits _ hiWrite, pure, EStateM.pure]
  split <;> rename_i h <;> simp only [mark, h, ↓reduceIte] <;> rfl

private def loop (datasize esize : Nat) (elements : Int)
    (operand : BitVec (2 * datasize)) (element : BitVec (2 * esize)) (result : BitVec datasize)
        (sat : Bool) :
    SailM (Carry esize datasize) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element, result, sat)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element, result, sat) := loop_vars
        loop_vars ← do
          let w__0 ← readLane esize operand e
          let element := (w__0 : (BitVec (2 * esize)))
          let (__tup_0, __tup_1) ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (UnsignedSatQ
              (BitVec.toInt element) esize)) ) : SailM ((BitVec esize) × Bool) )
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
      (pure loop_vars)) ) : SailM ((BitVec (2 * esize)) × (BitVec datasize) × Bool) )

private theorem loop_run {f : Nat} (g : Geometry f) (operand : BitVec (2 * g.small))
    (initial : BitVec (2 * g.lanes.bits)) (seed : BitVec g.small) (sat : Bool) (s : State) :
    loop g.small g.lanes.bits g.lanes.lanes operand initial seed sat s =
      .ok ((List.range' 0 g.lanes.lanes).foldl (step g.lanes.bits operand) (initial, seed, sat))
        (mark (pack g.lanes (lane g.lanes.bits operand)).2
          (BtiStep.bumpsState (List.replicate g.lanes.lanes (bareSites true)).flatten s)) := by
  change EStateM.bind (forIn (m := SailM) (RangeFold.bounds g.lanes.lanes) (initial, seed, sat)
    (body g.small g.lanes.bits operand)) (fun v => pure v) s = _
  simp only [EStateM.bind, satForIn_run _ _ _ _ _ (body_run g operand), pure, EStateM.pure, pack]

private theorem project {f : Nat} (g : Geometry f) (operand : BitVec (2 * g.small))
    (acc : Carry g.lanes.bits g.small) :
    ((List.range' 0 g.lanes.lanes).foldl (step g.lanes.bits operand) acc).2.1 =
      (pack g.lanes (lane g.lanes.bits operand)).1 :=
  pack_project g.lanes (·.2.1) (step g.lanes.bits operand) (lane g.lanes.bits operand)
    (fun _ _ => rfl) acc

def sites {f : Nat} (g : Geometry f) : List Nat :=
  [4971, 4972, 4973] ++ (List.replicate g.lanes.lanes (bareSites true)).flatten

def value {f : Nat} (g : Geometry f) (d n : Fin 32) (r : Regs) : BitVec f × Bool :=
  let out := pack g.lanes (lane g.lanes.bits (readV n (2 * g.small) r))
  (g.placement.value d out.1 r, out.2)

def model {f : Nat} (g : Geometry f) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd d.val g.small g.lanes.lanes
      g.lanes.bits n.val g.placement.part

private def phases {f : Nat} (g : Geometry f) (dst src : Fin 32) : SailM Unit := do
  let datasize := g.small
  let esize := g.lanes.bits
  let d := dst.val
  let n := src.val
  let part := g.placement.part
  (CheckFPAdvSIMDEnabled64 ())
  let operand ← readWide n datasize
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4971)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let element ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4972)
      (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
  let sat ← (( do (undefined_bool_at (← occLabel 4973) ()) ) : SailM Bool )
  let (_, result, _) ← loop datasize esize g.lanes.lanes operand element result sat
  Vpart_set d part datasize (Sail.BitVec.castWidth result)

theorem model_run {f : Nat} (g : Geometry f) (d n : Fin 32) :
    SatResultEquation (model g d n) (sites g) d (value g d n) := by
  intro s
  have exactModel : model g d n = phases g d n := rfl
  rw [exactModel]
  have legal : Width (2 * g.small) := g.sourceWidth
  have read (t : State) : readWide n.val g.small t = .ok (readV n (2 * g.small) t.regs) t := by
    unfold readWide
    generalize h : Sail.Int.toNatChecked ((2 : Int) * g.small) = size
    have eq : size = (2 * g.small) := h.symm.trans (twice _)
    clear h
    subst size
    simp only [Functor.map, EStateM.map, readV_run n (2 * g.small) legal t,
        Sail.BitVec.castWidth_eq]
  have placed (v : BitVec g.small) (sat : Bool) (ks : List Nat) (t : State) :
      g.placement.value d v (mark sat
          (BtiStep.bumpsState ks t)).regs = g.placement.value d v t.regs := by
    cases g with
    | mk w layout legal place overall =>
      cases place <;> cases sat <;> simp [mark, Placement.value, Parts.write, Parts.read,
        bumpsState_regs, setQC, readV]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      read, twice, timesTwo, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, loop_run, project, value, sites, bumps_append,
      Placement.value_run, placed]
    rfl

end ExtractUnsigned

namespace Shift

private def readWide (n w : Nat) : SailM (BitVec (w * 2)) :=
  Sail.BitVec.castWidth <$> V_read n (Sail.Int.toNatChecked ((w : Int) * 2))

private def step {w : Nat} (esize : Nat) (round : Bool) (shift : Shift) (is_unsigned : Bool)
    (operand : BitVec (w * 2))
    (acc : Carry esize w) (i : Nat) : Carry esize w :=
  let raw := element operand i (2 * esize)
  let x := shifted (extendedLane is_unsigned raw) shift round
  let out := clip esize is_unsigned x
  (x, insert acc.2.1 i esize out.1, out.2)

private theorem body_run {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift)
    (is_unsigned : Bool) (operand : BitVec (g.small * 2))
    (i : Nat) (hi : i < g.lanes.lanes) (acc : Carry g.lanes.bits g.small) (s : State) :
    body g.small g.lanes.bits round shift is_unsigned operand i acc s =
      .ok (.yield (step g.lanes.bits round shift is_unsigned operand acc i))
        (mark (lane g.lanes.bits round shift is_unsigned operand i).2 (BtiStep.bumpsState
          (satSites is_unsigned) s)) := by
  have hiRead := wideBoundRight g i hi
  have hiWrite := g.lanes.inBounds i hi
  have elemCast : readLane g.lanes.bits operand i s = .ok (element operand i
      (2 * g.lanes.bits)) s := by
    unfold readLane
    generalize h : Sail.Int.toNatChecked (2 * (g.lanes.bits : Int)) = size
    have eq : size = 2 * g.lanes.bits := h.symm.trans (twice _)
    clear h
    subst size
    simp only [Functor.map, EStateM.map, element_run operand i (2 * g.lanes.bits) hiRead,
      Sail.BitVec.castWidth_eq]
  simp only [body, step, lane, bind, EStateM.bind, elemCast, Functor.map, EStateM.map,
    extendedLane_run (show 0 < 2 * g.lanes.bits from by
      have h :=
          g.lanes.positive; omega), Sail.BitVec.castWidth_eq, sat_run g.lanes.positive, shifted_run,
    insert_run acc.2.1 i g.lanes.bits _ hiWrite, pure, EStateM.pure]
  split <;> rename_i h <;> simp only [mark, h, ↓reduceIte] <;> rfl

private def loop (datasize esize : Nat) (elements : Int) (round : Bool) (shift : Shift)
    (is_unsigned : Bool)
    (operand : BitVec (datasize * 2)) (element : Int) (result : BitVec datasize) (sat : Bool) :
    SailM (Carry esize datasize) :=
  let shift := shift.val
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element, result, sat)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element, result, sat) := loop_vars
        loop_vars ← do
          let w__0 ← readLane esize operand e
          let w__1 ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
          let w__2 ← (( do (RShr w__1 shift round) ) : SailM Int )
          let element : Int := (w__2 : Int)
          let (__tup_0, __tup_1) ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0),
          x1)) <$> (SatQ element esize is_unsigned))
            ) : SailM ((BitVec esize) × Bool) )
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
          (pure ((element, result, sat)))
      (pure loop_vars)) ) : SailM (Int × (BitVec datasize) × Bool) )

private theorem loop_run {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift)
    (is_unsigned : Bool) (operand : BitVec (g.small * 2))
    (initial : Int) (seed : BitVec g.small) (sat : Bool) (s : State) :
    loop g.small g.lanes.bits g.lanes.lanes round shift is_unsigned operand initial seed sat s =
      .ok ((List.range' 0 g.lanes.lanes).foldl
          (step g.lanes.bits round shift is_unsigned operand) (initial, seed, sat))
        (mark (pack g.lanes (lane g.lanes.bits round shift is_unsigned operand)).2
          (BtiStep.bumpsState (List.replicate g.lanes.lanes
          (satSites is_unsigned)).flatten s)) := by
  change EStateM.bind (forIn (m := SailM) (RangeFold.bounds g.lanes.lanes) (initial, seed, sat)
    (body g.small g.lanes.bits round shift is_unsigned operand)) (fun v => pure v) s = _
  simp only [EStateM.bind, satForIn_run _ _ _ _ _ (body_run g round shift is_unsigned operand),
      pure, EStateM.pure, pack]

private theorem project {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift)
    (is_unsigned : Bool) (operand : BitVec (g.small * 2))
    (acc : Carry g.lanes.bits g.small) :
    ((List.range' 0 g.lanes.lanes).foldl
        (step g.lanes.bits round shift is_unsigned operand) acc).2.1 =
      (pack g.lanes (lane g.lanes.bits round shift is_unsigned operand)).1 :=
  pack_project g.lanes (·.2.1) (step g.lanes.bits round shift is_unsigned operand)
      (lane g.lanes.bits round shift is_unsigned operand)
    (fun _ _ => rfl) acc

def sites {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift)
    (is_unsigned : Bool) : List Nat :=
  [4942, 4943, 4944] ++ (List.replicate g.lanes.lanes (satSites is_unsigned)).flatten

def value {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift) (is_unsigned : Bool)
    (d n : Fin 32) (r : Regs) : BitVec f × Bool :=
  let out := pack g.lanes (lane g.lanes.bits round shift is_unsigned (readV n (g.small * 2) r))
  (g.placement.value d out.1 r, out.2)

def model {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift) (is_unsigned : Bool)
    (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_shift_right_narrow_uniform_sisd d.val g.small g.lanes.lanes
      g.lanes.bits n.val g.placement.part round shift.val is_unsigned

private def phases {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift) (is_unsigned : Bool)
    (dst src : Fin 32) : SailM Unit := do
  let datasize := g.small
  let esize := g.lanes.bits
  let d := dst.val
  let n := src.val
  let part := g.placement.part
  (CheckFPAdvSIMDEnabled64 ())
  let operand ← readWide n datasize
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4942)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let element ← (( do (undefined_int_at (← occLabel 4943) ()) ) : SailM Int )
  let sat ← (( do (undefined_bool_at (← occLabel 4944) ()) ) : SailM Bool )
  let (_, result,
      _) ← loop datasize esize g.lanes.lanes round shift is_unsigned operand element result sat
  Vpart_set d part datasize (Sail.BitVec.castWidth result)

theorem model_run {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift) (is_unsigned : Bool)
    (d n : Fin 32) :
    SatResultEquation (model g round shift is_unsigned d n) (sites g round shift is_unsigned) d
        (value g round shift is_unsigned d n) := by
  intro s
  have exactModel : model g round shift is_unsigned d n = phases g round shift is_unsigned d n :=
      rfl
  rw [exactModel]
  have legal : Width (g.small * 2) := by simpa [Nat.mul_comm] using g.sourceWidth
  have read (t : State) : readWide n.val g.small t = .ok (readV n (g.small * 2) t.regs) t := by
    unfold readWide
    generalize h : Sail.Int.toNatChecked ((g.small : Int) * 2) = size
    have eq : size = (g.small * 2) := h.symm.trans (timesTwo _)
    clear h
    subst size
    simp only [Functor.map, EStateM.map, readV_run n (g.small * 2) legal t,
        Sail.BitVec.castWidth_eq]
  have placed (v : BitVec g.small) (sat : Bool) (ks : List Nat) (t : State) :
      g.placement.value d v (mark sat
          (BtiStep.bumpsState ks t)).regs = g.placement.value d v t.regs := by
    cases g with
    | mk w layout legal place overall =>
      cases place <;> cases sat <;> simp [mark, Placement.value, Parts.write, Parts.read,
        bumpsState_regs, setQC, readV]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      read, twice, timesTwo, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, loop_run, project, value, sites, bumps_append,
      Placement.value_run, placed]
    rfl

end Shift

namespace ShiftUnsigned

private def readWide (n w : Nat) : SailM (BitVec (w * 2)) :=
  Sail.BitVec.castWidth <$> V_read n (Sail.Int.toNatChecked ((w : Int) * 2))

private def step {w : Nat} (esize : Nat) (round : Bool) (shift : Shift) (operand : BitVec (w * 2))
    (acc : Carry esize w) (i : Nat) : Carry esize w :=
  let raw := element operand i (2 * esize)
  let x := shifted (raw.toInt) shift round
  let out := clip esize true x
  (x, insert acc.2.1 i esize out.1, out.2)

private theorem body_run {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift)
    (operand : BitVec (g.small * 2))
    (i : Nat) (hi : i < g.lanes.lanes) (acc : Carry g.lanes.bits g.small) (s : State) :
    body g.small g.lanes.bits round shift operand i acc s =
      .ok (.yield (step g.lanes.bits round shift operand acc i))
        (mark (lane g.lanes.bits round shift operand i).2 (BtiStep.bumpsState
          (bareSites true) s)) := by
  have hiRead := wideBoundRight g i hi
  have hiWrite := g.lanes.inBounds i hi
  have elemCast : readLane g.lanes.bits operand i s = .ok (element operand i
      (2 * g.lanes.bits)) s := by
    unfold readLane
    generalize h : Sail.Int.toNatChecked (2 * (g.lanes.bits : Int)) = size
    have eq : size = 2 * g.lanes.bits := h.symm.trans (twice _)
    clear h
    subst size
    simp only [Functor.map, EStateM.map, element_run operand i (2 * g.lanes.bits) hiRead,
      Sail.BitVec.castWidth_eq]
  simp only [body, step, lane, bind, EStateM.bind, elemCast, Functor.map, EStateM.map,
    extendedLane_run (show 0 < 2 * g.lanes.bits from by
      have h := g.lanes.positive; omega), Sail.BitVec.castWidth_eq, unsignedSat_run, shifted_run,
    insert_run acc.2.1 i g.lanes.bits _ hiWrite, pure, EStateM.pure]
  split <;> rename_i h <;> simp only [mark, h, ↓reduceIte] <;> rfl

private def loop (datasize esize : Nat) (elements : Int) (round : Bool) (shift : Shift)
    (operand : BitVec (datasize * 2)) (element : Int) (result : BitVec datasize) (sat : Bool) :
    SailM (Carry esize datasize) :=
  let shift := shift.val
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element, result, sat)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element, result, sat) := loop_vars
        loop_vars ← do
          let w__0 ← readLane esize operand e
          let w__1 ← (( do (RShr (BitVec.toInt w__0) shift round) ) : SailM Int )
          let element : Int := (w__1 : Int)
          let (__tup_0, __tup_1) ← (( do
            ((fun (x0, x1) => ((Sail.BitVec.castWidth x0), x1)) <$> (UnsignedSatQ element esize)) )
            : SailM ((BitVec esize) × Bool) )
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

private theorem loop_run {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift)
    (operand : BitVec (g.small * 2))
    (initial : Int) (seed : BitVec g.small) (sat : Bool) (s : State) :
    loop g.small g.lanes.bits g.lanes.lanes round shift operand initial seed sat s =
      .ok ((List.range' 0 g.lanes.lanes).foldl (step g.lanes.bits round shift operand) (initial,
          seed, sat))
        (mark (pack g.lanes (lane g.lanes.bits round shift operand)).2
          (BtiStep.bumpsState (List.replicate g.lanes.lanes (bareSites true)).flatten s)) := by
  change EStateM.bind (forIn (m := SailM) (RangeFold.bounds g.lanes.lanes) (initial, seed, sat)
    (body g.small g.lanes.bits round shift operand)) (fun v => pure v) s = _
  simp only [EStateM.bind, satForIn_run _ _ _ _ _ (body_run g round shift operand), pure,
      EStateM.pure, pack]

private theorem project {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift)
    (operand : BitVec (g.small * 2))
    (acc : Carry g.lanes.bits g.small) :
    ((List.range' 0 g.lanes.lanes).foldl (step g.lanes.bits round shift operand) acc).2.1 =
      (pack g.lanes (lane g.lanes.bits round shift operand)).1 :=
  pack_project g.lanes (·.2.1) (step g.lanes.bits round shift operand)
      (lane g.lanes.bits round shift operand)
    (fun _ _ => rfl) acc

def sites {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift) : List Nat :=
  [4945, 4946, 4947] ++ (List.replicate g.lanes.lanes (bareSites true)).flatten

def value {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift) (d n : Fin 32)
    (r : Regs) : BitVec f × Bool :=
  let out := pack g.lanes (lane g.lanes.bits round shift (readV n (g.small * 2) r))
  (g.placement.value d out.1 r, out.2)

def model {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd d.val g.small g.lanes.lanes
      g.lanes.bits n.val g.placement.part round shift.val

private def phases {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift)
    (dst src : Fin 32) : SailM Unit := do
  let datasize := g.small
  let esize := g.lanes.bits
  let d := dst.val
  let n := src.val
  let part := g.placement.part
  (CheckFPAdvSIMDEnabled64 ())
  let operand ← readWide n datasize
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4945)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let element ← (( do (undefined_int_at (← occLabel 4946) ()) ) : SailM Int )
  let sat ← (( do (undefined_bool_at (← occLabel 4947) ()) ) : SailM Bool )
  let (_, result, _) ← loop datasize esize g.lanes.lanes round shift operand element result sat
  Vpart_set d part datasize (Sail.BitVec.castWidth result)

theorem model_run {f : Nat} (g : Geometry f) (round : Bool) (shift : Shift) (d n : Fin 32) :
    SatResultEquation (model g round shift d n) (sites g round shift) d
        (value g round shift d n) := by
  intro s
  have exactModel : model g round shift d n = phases g round shift d n := rfl
  rw [exactModel]
  have legal : Width (g.small * 2) := by simpa [Nat.mul_comm] using g.sourceWidth
  have read (t : State) : readWide n.val g.small t = .ok (readV n (g.small * 2) t.regs) t := by
    unfold readWide
    generalize h : Sail.Int.toNatChecked ((g.small : Int) * 2) = size
    have eq : size = (g.small * 2) := h.symm.trans (timesTwo _)
    clear h
    subst size
    simp only [Functor.map, EStateM.map, readV_run n (g.small * 2) legal t,
        Sail.BitVec.castWidth_eq]
  have placed (v : BitVec g.small) (sat : Bool) (ks : List Nat) (t : State) :
      g.placement.value d v (mark sat
          (BtiStep.bumpsState ks t)).regs = g.placement.value d v t.regs := by
    cases g with
    | mk w layout legal place overall =>
      cases place <;> cases sat <;> simp [mark, Placement.value, Parts.write, Parts.read,
        bumpsState_regs, setQC, readV]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      read, twice, timesTwo, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, loop_run, project, value, sites, bumps_append,
      Placement.value_run, placed]
    rfl

end ShiftUnsigned



end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowKernel
