/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongVector
public import IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongAccumulateVector.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongAccumulateVector.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongAccumulateVector
set_option autoImplicit false
set_option maxRecDepth 1024

private theorem covers (l : Layout false) : l.lanes * (2 * l.bits) = 128 := by
  have h : l.lanes * l.bits = 64 := l.covers
  rw [Nat.mul_left_comm, h]

private theorem laneBound (l : Layout false) (i : Nat) (inside : i < l.lanes) :
    (i + 1) * (2 * l.bits) ≤ 128 := by
  rw [← covers l]
  exact Nat.mul_le_mul_right _ inside

private abbrev Carry (size width : Nat) :=
  BitVec (2 * size) × Int × Int × BitVec (2 * size) × BitVec (2 * width)

private noncomputable def laneBody {datasize esize : Nat} (sub_op is_unsigned : Bool)
    (operand1 operand2 : BitVec datasize) (operand3 : BitVec (2 * datasize))
    (e : Int) (carry : Carry esize datasize) : SailM (ForInStep (Carry esize datasize)) := do
  let (_, _, _, _, result) := carry
  let out ← do
    let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let w__1 ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
    let element1 : Int := (w__1 : Int)
    let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
      (BitVec esize) )
    let w__3 ← (( do (asl_Int w__2 is_unsigned) ) : SailM Int )
    let element2 : Int := (w__3 : Int)
    let product : (BitVec (2 * esize)) :=
      (Sail.BitVec.castWidth (integer_subrange (element1 *i element2) ((2 *i esize) -i 1) 0))
    let accum ← (( do
      if (sub_op : Bool)
      then
        (do
          let w__4 ← (( do
            ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e
              (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
          let accum := ((w__4 - product) : (BitVec (2 * esize)))
          (pure (accum)))
      else
        (do
          let w__5 ← (( do
            ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e
              (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
          let accum := ((w__5 + product) : (BitVec (2 * esize)))
          (pure (accum))) ) : SailM (BitVec (2 * esize)) )
    let w__6 ← (( do
      (Elem_set result e (Sail.Int.toNatChecked ((2 *i esize))) (Sail.BitVec.castWidth accum))
      ) : SailM (BitVec (2 * datasize)) )
    let result := (w__6 : (BitVec (2 * datasize)))
    (pure ((accum, element1, element2, product, result)))
  pure (.yield out)

private def laneStep (l : Layout false) (sub unsigned : Bool) (a b : BitVec 64)
    (c : BitVec 128) (carry : Carry l.bits 64) (i : Nat) : Carry l.bits 64 :=
  (lane l sub unsigned a b c i, MultiplyLongVector.operand l unsigned a i,
    MultiplyLongVector.operand l unsigned b i, MultiplyLongVector.laneValue l unsigned a b i,
    insert carry.2.2.2.2 i (2 * l.bits) (lane l sub unsigned a b c i))

private theorem laneBody_run (l : Layout false) (sub unsigned : Bool) (a b : BitVec 64)
    (c : BitVec 128) (i : Nat) (inside : i < l.lanes) (carry : Carry l.bits 64) (s : State) :
    laneBody sub unsigned a b c i carry s = .ok (.yield (laneStep l sub unsigned a b c carry i)) s := by
  rcases carry with ⟨oldAcc, oldA, oldB, oldProduct, seed⟩
  have readA := element_run a i l.bits (l.srcBound i inside) s
  have readB := element_run b i l.bits (l.srcBound i inside) s
  have readC : EStateM.map (Sail.BitVec.castWidth (m := 2 * l.bits))
      (Elem_read c i (Sail.Int.toNatChecked (2 * (l.bits : Int)))) s =
      .ok (element c i (2 * l.bits)) s := by
    have h := element_run c i (2 * l.bits) (laneBound l i inside) s
    have width : Sail.Int.toNatChecked (2 * (l.bits : Int)) = 2 * l.bits := by
      cases l <;> rfl
    have transport (width : Nat) (same : width = 2 * l.bits) :
        EStateM.map (Sail.BitVec.castWidth (m := 2 * l.bits)) (Elem_read c i width) s =
          .ok (element c i (2 * l.bits)) s := by
      subst width
      simp only [EStateM.map, h, Sail.BitVec.castWidth_eq]
    exact transport _ width
  have product : (Sail.BitVec.castWidth
      (integer_subrange (MultiplyLongVector.operand l unsigned a i * MultiplyLongVector.operand l unsigned b i)
        (2 * (l.bits : Int) - 1) 0) : BitVec (2 * l.bits)) =
      MultiplyLongVector.laneValue l unsigned a b i := by
    cases l <;> rfl
  have write : Elem_set seed i (Sail.Int.toNatChecked (2 * (l.bits : Int)))
      (Sail.BitVec.castWidth (lane l sub unsigned a b c i)) s =
      .ok (insert seed i (2 * l.bits) (lane l sub unsigned a b c i)) s := by
    have h := insert_run seed i (2 * l.bits) (lane l sub unsigned a b c i) (laneBound l i inside) s
    cases l <;> exact h
  simp only [laneBody, bind, EStateM.bind, Functor.map, EStateM.map, readA, readB,
    Sail.BitVec.castWidth_eq, extendedLane_run l.width_pos, pure]
  simp only [MultiplyLongVector.operand] at product
  rw [product]
  cases sub <;>
    simp only [readC, laneStep, lane, accumulate, MultiplyLongVector.operand, EStateM.bind,
      Bool.false_eq_true, ↓reduceIte, EStateM.pure] at write ⊢ <;>
    rw [write]

private noncomputable def loop (l : Layout false) (sub unsigned : Bool)
    (a b : BitVec 64) (c : BitVec 128) (start : Carry l.bits 64) : SailM (Carry l.bits 64) :=
  EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) start (laneBody sub unsigned a b c)) pure

private theorem loop_run (l : Layout false) (sub unsigned : Bool) (a b : BitVec 64) (c : BitVec 128)
    (start : Carry l.bits 64) (s : State) :
    (do let out ← loop l sub unsigned a b c start; pure out.2.2.2.2 : SailM (BitVec 128)) s =
      .ok (result l sub unsigned a b c) s := by
  have positive : 0 < 2 * l.bits := by have := l.width_pos; omega
  simp only [loop, bind, EStateM.bind, RangeFold.run _ _ _ (laneBody_run l sub unsigned a b c),
    pure, EStateM.pure]
  rw [fold_project (List.range' 0 l.lanes) (fun v : Carry l.bits 64 => v.2.2.2.2)
    (laneStep l sub unsigned a b c) (fun out i => insert out i (2 * l.bits) (lane l sub unsigned a b c i))
    (by intros; rfl)]
  simp only [result, insert_aligned _ _ _ positive]
  exact congrArg (fun bits => EStateM.Result.ok bits s)
    (fold_seed (lane l sub unsigned a b c) positive (covers l) start.2.2.2.2 0)

theorem value_reads (l : Layout false) (sub unsigned high : Bool) (d n m : Fin 32) :
    ReadsRegs VectorResult.reads (value l sub unsigned high d n m) := by
  intro r other agree
  have hd := agree_Z agree d (VectorResult.reads_z d)
  have hn := agree_Z agree n (VectorResult.reads_z n)
  have hm := agree_Z agree m (VectorResult.reads_z m)
  unfold value
  rw [show readV d 128 r = readV d 128 other from by simp only [readV, hd]]
  cases high <;> simp [Parts.read, readV, hn, hm]

private theorem write_loop (l : Layout false) (sub unsigned : Bool) (d : Fin 32)
    (a b : BitVec 64) (c : BitVec 128) (start : Carry l.bits 64) (s : State) :
    (do let out ← loop l sub unsigned a b c start; V_set d.val 128 out.2.2.2.2 : SailM Unit) s =
      V_set d.val 128 (result l sub unsigned a b c) s := by
  have h := loop_run l sub unsigned a b c start s
  cases ran : loop l sub unsigned a b c start s with
  | error e t => simp [bind, EStateM.bind, ran] at h
  | ok out t =>
    simp only [bind, EStateM.bind, ran, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    obtain ⟨output, state⟩ := h
    subst t
    simp only [bind, EStateM.bind, ran, output]

private noncomputable def phases (l : Layout false) (sub unsigned high : Bool) (d n m : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth (m := 64) <$> Vpart_read n.val high.toNat 64
  let b ← Sail.BitVec.castWidth (m := 64) <$> Vpart_read m.val high.toNat 64
  let c ← Sail.BitVec.castWidth (m := 128) <$> V_read d.val 128
  let seed ← Sail.BitVec.castWidth (m := 128) <$> undefined_bitvector_at (← occLabel 4830) 128
  let left ← undefined_int_at (← occLabel 4831) ()
  let right ← undefined_int_at (← occLabel 4832) ()
  let product ← Sail.BitVec.castWidth (m := 2 * l.bits) <$>
    undefined_bitvector_at (← occLabel 4833) (Sail.Int.toNatChecked (2 * (l.bits : Int)))
  let acc ← Sail.BitVec.castWidth (m := 2 * l.bits) <$>
    undefined_bitvector_at (← occLabel 4834) (Sail.Int.toNatChecked (2 * (l.bits : Int)))
  let out ← loop l sub unsigned a b c (acc, left, right, product, seed)
  V_set d.val 128 (Sail.BitVec.castWidth out.2.2.2.2)

private theorem model_eq (l : Layout false) (sub unsigned high : Bool) (d n m : Fin 32) :
    model l sub unsigned high d n m = phases l sub unsigned high d n m := by
  unfold model execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum phases loop RangeFold.bounds laneBody
  cases l <;> rfl

theorem model_run (l : Layout false) (sub unsigned high : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (model l sub unsigned high d n m) [4830, 4831, 4832, 4833, 4834] d
      (value l sub unsigned high d n m) := by
  intro s
  rw [model_eq]
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, h]
  | ok checked t =>
    have readC (state : State) := readV_run d 128 (dataSize_legal true) state
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, h, Functor.map, EStateM.map,
      Parts.read_run high n, Parts.read_run high m, readC, Sail.BitVec.castWidth_eq,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      BtiStep.bumpsState, List.foldl, value]
    apply write_loop

end IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongAccumulateVector
