/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyAccumulate
public import IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongVector
public import IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongAccumulateVector
public import IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyLong.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyLong.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyLong
set_option autoImplicit false
set_option maxRecDepth 1024

private theorem covers (l : Layout false) : l.lanes * (2 * l.bits) = 128 := by
  have h : l.lanes * l.bits = 64 := l.covers
  rw [Nat.mul_left_comm, h]

private theorem laneBound (l : Layout false) (i : Nat) (inside : i < l.lanes) :
    (i + 1) * (2 * l.bits) ≤ 128 := by
  rw [← covers l]
  exact Nat.mul_le_mul_right _ inside

private abbrev Carry (esize datasize : Nat) :=
  Int × BitVec (2 * esize) × BitVec (2 * datasize)

private noncomputable def productBody {datasize esize : Nat} (is_unsigned : Bool)
    (operand1 : BitVec datasize) (element2 : Int) (e : Int) (carry : Carry esize datasize) :
    SailM (ForInStep (Carry esize datasize)) := do
  let (_, _, result) := carry
  let out ← do
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let w__2 ← (( do (asl_Int w__1 is_unsigned) ) : SailM Int )
    let element1 : Int := (w__2 : Int)
    let product : (BitVec (2 * esize)) :=
      (Sail.BitVec.castWidth (integer_subrange (element1 *i element2) ((2 *i esize) -i 1) 0))
    let w__3 ← (( do
      (Elem_set result e (Sail.Int.toNatChecked ((2 *i esize)))
        (Sail.BitVec.castWidth product)) ) : SailM (BitVec (2 * datasize)) )
    let result := (w__3 : (BitVec (2 * datasize)))
    (pure ((element1, product, result)))
  pure (.yield out)

private noncomputable def accumulateBody {datasize esize : Nat} (sub_op is_unsigned : Bool)
    (operand1 : BitVec datasize) (operand3 : BitVec (2 * datasize)) (element2 : Int)
    (e : Int) (carry : Carry esize datasize) : SailM (ForInStep (Carry esize datasize)) := do
  let (_, _, result) := carry
  let out ← do
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let w__2 ← (( do (asl_Int w__1 is_unsigned) ) : SailM Int )
    let element1 : Int := (w__2 : Int)
    let product : (BitVec (2 * esize)) :=
      (Sail.BitVec.castWidth (integer_subrange (element1 *i element2) ((2 *i esize) -i 1) 0))
    let result ← (( do
      if (sub_op : Bool)
      then
        (do
          let w__3 ← (( do
            ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e
              (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
          (Elem_set result e (Sail.Int.toNatChecked ((2 *i esize)))
            (Sail.BitVec.castWidth (w__3 - product))))
      else
        (do
          let w__5 ← (( do
            ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e
              (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
          (Elem_set result e (Sail.Int.toNatChecked ((2 *i esize)))
            (Sail.BitVec.castWidth (w__5 + product)))) ) : SailM (BitVec (2 * datasize)) )
    (pure ((element1, product, result)))
  pure (.yield out)

private noncomputable def laneBody {datasize esize : Nat} (mode : Option Bool) (unsigned : Bool)
    (a : BitVec datasize) (b : Int) (c : BitVec (2 * datasize)) :
    Int → Carry esize datasize → SailM (ForInStep (Carry esize datasize)) :=
  match mode with
  | none => productBody unsigned a b
  | some sub => accumulateBody sub unsigned a c b

private def laneStep (l : Layout false) (mode : Option Bool) (unsigned : Bool) (a : BitVec 64)
    (b : Int) (c : BitVec 128) (carry : Carry l.bits 64) (i : Nat) : Carry l.bits 64 :=
  (MultiplyLongVector.operand l unsigned a i, product l unsigned a b i,
    insert carry.2.2 i (2 * l.bits) (lane l mode unsigned a b c i))

private theorem laneBody_run (l : Layout false) (mode : Option Bool) (unsigned : Bool)
    (a : BitVec 64) (b : Int) (c : BitVec 128) (i : Nat) (inside : i < l.lanes)
    (carry : Carry l.bits 64) (s : State) :
    laneBody mode unsigned a b c i carry s = .ok (.yield (laneStep l mode unsigned a b c carry i)) s := by
  rcases carry with ⟨oldA, oldProduct, seed⟩
  have readA := element_run a i l.bits (l.srcBound i inside) s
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
  have castProduct : (Sail.BitVec.castWidth
      (integer_subrange (MultiplyLongVector.operand l unsigned a i * b)
        (2 * (l.bits : Int) - 1) 0) : BitVec (2 * l.bits)) = product l unsigned a b i := by
    cases l <;> rfl
  have write : Elem_set seed i (Sail.Int.toNatChecked (2 * (l.bits : Int)))
      (Sail.BitVec.castWidth (lane l mode unsigned a b c i)) s =
      .ok (insert seed i (2 * l.bits) (lane l mode unsigned a b c i)) s := by
    have h := insert_run seed i (2 * l.bits) (lane l mode unsigned a b c i) (laneBound l i inside) s
    cases l <;> exact h
  simp only [MultiplyLongVector.operand] at castProduct
  simp only [EStateM.map] at readC
  cases mode with
  | none =>
    simp only [laneBody, productBody, bind, EStateM.bind, Functor.map, EStateM.map,
      readA, Sail.BitVec.castWidth_eq, extendedLane_run l.width_pos, pure, castProduct,
      laneStep, lane, MultiplyLongVector.operand] at write ⊢
    rw [write]
    rfl
  | some sub =>
    cases sub <;>
      simp only [laneBody, accumulateBody, bind, EStateM.bind, Functor.map, EStateM.map,
        readA, Sail.BitVec.castWidth_eq, extendedLane_run l.width_pos, pure, castProduct,
        Bool.false_eq_true, ↓reduceIte, readC, laneStep, lane, MultiplyLongAccumulateVector.accumulate,
        MultiplyLongVector.operand, EStateM.pure] at write ⊢ <;>
      rw [write]

private noncomputable def loop (l : Layout false) (mode : Option Bool) (unsigned : Bool)
    (a : BitVec 64) (b : Int) (c : BitVec 128) (start : Carry l.bits 64) : SailM (Carry l.bits 64) :=
  EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) start (laneBody mode unsigned a b c)) pure

private theorem loop_run (l : Layout false) (mode : Option Bool) (unsigned : Bool) (a : BitVec 64)
    (b : Int) (c : BitVec 128) (start : Carry l.bits 64) (s : State) :
    (do let out ← loop l mode unsigned a b c start; pure out.2.2 : SailM (BitVec 128)) s =
      .ok (result l mode unsigned a b c) s := by
  have positive : 0 < 2 * l.bits := by have := l.width_pos; omega
  simp only [loop, bind, EStateM.bind, RangeFold.run _ _ _ (laneBody_run l mode unsigned a b c),
    pure, EStateM.pure]
  rw [fold_project (List.range' 0 l.lanes) (fun v : Carry l.bits 64 => v.2.2)
    (laneStep l mode unsigned a b c) (fun out i => insert out i (2 * l.bits) (lane l mode unsigned a b c i))
    (by intros; rfl)]
  simp only [result, insert_aligned _ _ _ positive]
  exact congrArg (fun bits => EStateM.Result.ok bits s)
    (fold_seed (lane l mode unsigned a b c) positive (covers l) start.2.2 0)

theorem value_reads (l : Layout false) (source : Source l) (mode : Option Bool)
    (unsigned high : Bool) (d n : Fin 32) :
    ReadsRegs VectorResult.reads (value l source mode unsigned high d n) := by
  intro r other agree
  have hd := agree_Z agree d (VectorResult.reads_z d)
  have hn := agree_Z agree n (VectorResult.reads_z n)
  have hm := agree_Z agree source.register (VectorResult.reads_z source.register)
  cases mode <;> cases high <;> simp [value, Parts.read, readV, hd, hn, hm]

private theorem write_loop (l : Layout false) (mode : Option Bool) (unsigned : Bool) (d : Fin 32)
    (a : BitVec 64) (b : Int) (c : BitVec 128) (start : Carry l.bits 64) (s : State) :
    (do let out ← loop l mode unsigned a b c start; V_set d.val 128 out.2.2 : SailM Unit) s =
      V_set d.val 128 (result l mode unsigned a b c) s := by
  have h := loop_run l mode unsigned a b c start s
  cases ran : loop l mode unsigned a b c start s with
  | error e t => simp [bind, EStateM.bind, ran] at h
  | ok out t =>
    simp only [bind, EStateM.bind, ran, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    obtain ⟨output, state⟩ := h
    subst t
    simp only [bind, EStateM.bind, ran, output]

private noncomputable def phases (l : Layout false) (source : Source l) (mode : Option Bool)
    (unsigned high : Bool) (d n : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth (m := 64) <$> Vpart_read n.val high.toNat 64
  let indexed ← Sail.BitVec.castWidth (m := dataSize source.wide) <$>
    V_read source.register.val (dataSize source.wide)
  let c ← match mode with
    | none => pure 0
    | some _ => Sail.BitVec.castWidth (m := 128) <$> V_read d.val 128
  let seed ← Sail.BitVec.castWidth (m := 128) <$> undefined_bitvector_at (← occLabel (sites mode).1) 128
  let prior ← undefined_int_at (← occLabel (sites mode).2.1) ()
  let priorProduct ← Sail.BitVec.castWidth (m := 2 * l.bits) <$>
    undefined_bitvector_at (← occLabel (sites mode).2.2) (Sail.Int.toNatChecked (2 * (l.bits : Int)))
  let selected ← Sail.BitVec.castWidth (m := l.bits) <$> Elem_read indexed source.index l.bits
  let b ← asl_Int selected unsigned
  let out ← loop l mode unsigned a b c (prior, priorProduct, seed)
  V_set d.val 128 (Sail.BitVec.castWidth out.2.2)

private theorem model_eq (l : Layout false) (source : Source l) (mode : Option Bool)
    (unsigned high : Bool) (d n : Fin 32) :
    model l source mode unsigned high d n = phases l source mode unsigned high d n := by
  cases mode with
  | none =>
    unfold model execute_aarch64_instrs_vector_arithmetic_binary_element_mul_long phases
      loop RangeFold.bounds laneBody productBody
    cases l <;> rfl
  | some sub =>
    unfold model execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long phases
      loop RangeFold.bounds laneBody accumulateBody
    cases l <;> rfl

theorem model_run (l : Layout false) (source : Source l) (mode : Option Bool)
    (unsigned high : Bool) (d n : Fin 32) :
    VectorResult.ResultEquation (model l source mode unsigned high d n)
      [(sites mode).1, (sites mode).2.1, (sites mode).2.2] d
      (value l source mode unsigned high d n) := by
  intro s
  rw [model_eq]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok op t =>
    have readD (state : State) := readV_run d 128 (dataSize_legal true) state
    have readM (state : State) := readV_run source.register (dataSize source.wide) (dataSize_legal source.wide) state
    have readIndex (state : State) := element_run
      (readV source.register (dataSize source.wide) t.regs) source.index l.bits source.within state
    cases mode <;>
      simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map, EStateM.map,
        Parts.read_run high n, readM, readD, readIndex, Sail.BitVec.castWidth_eq, extendedLane_run l.width_pos,
        occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt,
        get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, BtiStep.bumpsState,
        List.foldl, value, sites] <;>
      apply write_loop

end IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyLong
