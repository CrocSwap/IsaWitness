/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.LongReduce
public import IsaWitness.Std.Forms.VectorArithmetic.Parts
public import IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongVector.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongVector.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongVector
set_option autoImplicit false

private theorem doubledCovers (layout : Layout false) : layout.lanes * (2 * layout.bits) = 128 := by
  have covers : layout.lanes * layout.bits = 64 := layout.covers
  rw [Nat.mul_left_comm, covers]

private theorem doubledBound (layout : Layout false) (i : Nat) (hi : i < layout.lanes) :
    (i + 1) * (2 * layout.bits) ≤ 128 := by
  rw [← doubledCovers layout]
  exact Nat.mul_le_mul_right _ hi

private theorem doubledPositive (layout : Layout false) : 0 < 2 * layout.bits := by
  have h := layout.width_pos
  omega

private theorem doubledNat (layout : Layout false) :
    Sail.Int.toNatChecked (2 * (layout.bits : Int)) = 2 * layout.bits := by
  cases layout <;> rfl

private abbrev Carry (width : Nat) := Int × Int × BitVec width

private noncomputable def laneBody {width size : Nat} (unsigned : Bool) (a b : BitVec width)
    (i : Int) (acc : Carry (2 * width)) : SailM (ForInStep (Carry (2 * width))) := do
  let (_, _, result) := acc
  let left ← (Sail.BitVec.castWidth (m := size) <$> Elem_read a i size : SailM (BitVec size))
  let left ← asl_Int left unsigned
  let right ← (Sail.BitVec.castWidth (m := size) <$> Elem_read b i size : SailM (BitVec size))
  let right ← asl_Int right unsigned
  let product := Sail.BitVec.castWidth (integer_subrange (left * right) (2 * (size : Int) - 1) 0)
  let result ← Elem_set result i (Sail.Int.toNatChecked (2 * (size : Int))) product
  pure (.yield (left, right, result))

private def laneStep (layout : Layout false) (unsigned : Bool) (a b : BitVec 64)
    (acc : Carry 128) (i : Nat) : Carry 128 :=
  (operand layout unsigned a i, operand layout unsigned b i,
    insert acc.2.2 i (2 * layout.bits) (laneValue layout unsigned a b i))

private theorem laneBody_run (layout : Layout false) (unsigned : Bool) (a b : BitVec 64)
    (i : Nat) (inside : i < layout.lanes) (acc : Carry 128) (s : State) :
    laneBody (size := layout.bits) unsigned a b i acc s =
      .ok (.yield (laneStep layout unsigned a b acc i)) s := by
  rcases acc with ⟨priorA, priorB, seed⟩
  have readA := element_run a i layout.bits (layout.srcBound i inside) s
  have readB := element_run b i layout.bits (layout.srcBound i inside) s
  have write := insert_run seed i (2 * layout.bits) (laneValue layout unsigned a b i)
    (doubledBound layout i inside) s
  have castLane :
      (Sail.BitVec.castWidth (integer_subrange (operand layout unsigned a i * operand layout unsigned b i)
        (2 * (layout.bits : Int) - 1) 0) : BitVec (Sail.Int.toNatChecked (2 * (layout.bits : Int)))) =
      Sail.BitVec.castWidth (laneValue layout unsigned a b i) := by
    cases layout <;> rfl
  have castWrite :
      Elem_set seed (i : Int) (Sail.Int.toNatChecked (2 * (layout.bits : Int)))
        (Sail.BitVec.castWidth (laneValue layout unsigned a b i)) s =
        Elem_set seed (i : Int) (2 * layout.bits) (laneValue layout unsigned a b i) s := by
    cases layout <;> rfl
  simp only [laneBody, bind, EStateM.bind, Functor.map, EStateM.map, readA, readB,
    Sail.BitVec.castWidth_eq, extendedLane_run layout.width_pos, pure, EStateM.pure]
  simp only [operand] at castLane
  rw [castLane, castWrite, write]
  rfl

private noncomputable def rawLoop (datasize esize : Nat) (elements : Int) (is_unsigned : Bool)
    (operand1 operand2 : BitVec datasize) (element1 element2 : Int) (result : BitVec (2 * datasize)) :
    SailM (Carry (2 * datasize)) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, result) := loop_vars
        loop_vars ← do
          let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
            (BitVec esize) )
          let w__1 ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
          let element1 : Int := (w__1 : Int)
          let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
            (BitVec esize) )
          let w__3 ← (( do (asl_Int w__2 is_unsigned) ) : SailM Int )
          let element2 : Int := (w__3 : Int)
          let w__4 ← (( do
            (Elem_set result e (Sail.Int.toNatChecked ((2 *i esize)))
              (Sail.BitVec.castWidth (integer_subrange (element1 *i element2) ((2 *i esize) -i 1) 0)))
            ) : SailM (BitVec (2 * datasize)) )
          let result := (w__4 : (BitVec (2 * datasize)))
          (pure ((element1, element2, result)))
      (pure loop_vars)) ) : SailM (Int × Int × (BitVec (2 * datasize))) )

private noncomputable def loop (layout : Layout false) (unsigned : Bool) (a b : BitVec 64)
    (start : Carry 128) : SailM (Carry 128) :=
  rawLoop 64 layout.bits layout.lanes unsigned a b start.1 start.2.1 start.2.2

private theorem loop_run (layout : Layout false) (unsigned : Bool) (a b : BitVec 64)
    (start : Carry 128) (s : State) :
    (do let out ← loop layout unsigned a b start; pure out.2.2 : SailM (BitVec 128)) s =
      .ok (result layout unsigned a b) s := by
  have unfoldLoop : loop layout unsigned a b start =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds layout.lanes) start
        (laneBody (size := layout.bits) unsigned a b)) pure := by
    rcases start with ⟨left, right, seed⟩
    rfl
  simp only [unfoldLoop, bind, EStateM.bind, RangeFold.run _ _ _ (laneBody_run layout unsigned a b),
    pure, EStateM.pure]
  rw [fold_project (List.range' 0 layout.lanes) (fun v : Carry 128 => v.2.2)
    (laneStep layout unsigned a b)
    (fun r i => insert r i (2 * layout.bits) (laneValue layout unsigned a b i))
    (by intros; rfl)]
  simp only [result, insert_aligned _ _ _ (doubledPositive layout)]
  exact congrArg (fun bits => EStateM.Result.ok bits s)
    (fold_seed (laneValue layout unsigned a b) (doubledPositive layout) (doubledCovers layout) start.2.2 0)

theorem value_reads (layout : Layout false) (unsigned high : Bool) (n m : Fin 32) :
    ReadsRegs VectorResult.reads (value layout unsigned high n m) := by
  intro r other agree
  have hn := agree_Z agree n (VectorResult.reads_z n)
  have hm := agree_Z agree m (VectorResult.reads_z m)
  cases high <;> simp [value, Parts.read, readV, hn, hm]

private theorem write_loop (layout : Layout false) (unsigned : Bool) (d : Fin 32) (a b : BitVec 64)
    (start : Carry 128) (s : State) :
    (do let out ← loop layout unsigned a b start; V_set d.val 128 out.2.2 : SailM Unit) s =
      V_set d.val 128 (result layout unsigned a b) s := by
  have h := loop_run layout unsigned a b start s
  cases computed : loop layout unsigned a b start s with
  | error e t => simp [bind, EStateM.bind, computed] at h
  | ok v t =>
    simp only [bind, EStateM.bind, computed, pure, EStateM.pure] at h
    have val := (EStateM.Result.ok.inj h).1
    have state := (EStateM.Result.ok.inj h).2
    subst t
    simp only [bind, EStateM.bind, computed, val]

private noncomputable def phases (layout : Layout false) (unsigned high : Bool) (d n m : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth (m := 64) <$> Vpart_read n.val high.toNat 64
  let b ← Sail.BitVec.castWidth (m := 64) <$> Vpart_read m.val high.toNat 64
  let seed ← Sail.BitVec.castWidth (m := 128) <$> undefined_bitvector_at (← occLabel 4852) 128
  let priorA ← undefined_int_at (← occLabel 4853) ()
  let priorB ← undefined_int_at (← occLabel 4854) ()
  let out ← loop layout unsigned a b (priorA, priorB, seed)
  V_set d.val 128 out.2.2

theorem model_run (layout : Layout false) (unsigned high : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (model layout unsigned high d n m) [4852, 4853, 4854] d
      (value layout unsigned high n m) := by
  intro s
  rw [show model layout unsigned high d n m = phases layout unsigned high d n m from
    by cases layout <;> rfl]
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, h]
  | ok checked t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, h, Functor.map, EStateM.map,
      Parts.read_run high n, Parts.read_run high m, Sail.BitVec.castWidth_eq,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      BtiStep.bumpsState, List.foldl, value]
    exact write_loop layout unsigned d _ _ _ _

end IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongVector
end
