/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` SMULL/UMULL/SMLAL/SMLSL/UMLAL/UMLSL vector (6 forms; D937 /
    D969)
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
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulLongVec

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

namespace MultiplyLongVector
set_option autoImplicit false

def operand (layout : Layout false) (unsigned : Bool) (v : BitVec 64) (i : Nat) : Int :=
  extendedLane unsigned (element v i layout.bits)

def laneValue (layout : Layout false) (unsigned : Bool) (a b : BitVec 64) (i : Nat) :
    BitVec (2 * layout.bits) :=
  lowBits (2 * layout.bits) (operand layout unsigned a i * operand layout unsigned b i)

def result (layout : Layout false) (unsigned : Bool) (a b : BitVec 64) : BitVec 128 :=
  (List.range' 0 layout.lanes).foldl (fun result i =>
    insert result i (2 * layout.bits) (laneValue layout unsigned a b i)) 0

def value (layout : Layout false) (unsigned high : Bool) (n m : Fin 32) (r : Regs) : BitVec 128 :=
  result layout unsigned (Parts.read high n r) (Parts.read high m r)

noncomputable def model (layout : Layout false) (unsigned high : Bool) (d n m : Fin 32) : SailM
    Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product
    d.val 64 layout.lanes layout.bits m.val n.val high.toNat unsigned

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
      (Sail.BitVec.castWidth (integer_subrange (operand layout unsigned a i * operand layout
          unsigned b i)
        (2 * (layout.bits : Int) - 1) 0) : BitVec (Sail.Int.toNatChecked (2 * (layout.bits :
            Int)))) =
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
    (operand1 operand2 : BitVec datasize) (element1 element2 : Int) (result : BitVec (2 *
        datasize)) :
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
              (Sail.BitVec.castWidth (integer_subrange (element1 *i element2) ((2 *i esize) -i 1)
                  0)))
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
  simp only [unfoldLoop, bind, EStateM.bind, v10RangeFoldRunN _ _ _ (laneBody_run layout unsigned
      a b),
    pure, EStateM.pure]
  rw [fold_project (List.range' 0 layout.lanes) (fun v : Carry 128 => v.2.2)
    (laneStep layout unsigned a b)
    (fun r i => insert r i (2 * layout.bits) (laneValue layout unsigned a b i))
    (by intros; rfl)]
  simp only [result, insert_aligned _ _ _ (doubledPositive layout)]
  exact congrArg (fun bits => EStateM.Result.ok bits s)
    (fold_seed (laneValue layout unsigned a b) (doubledPositive layout) (doubledCovers layout)
        start.2.2 0)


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
  let seed ← Sail.BitVec.castWidth (m := 128) <$> undefined_bitvector_at (← PreSail.occLabel 4852)
      128
  let priorA ← undefined_int_at (← PreSail.occLabel 4853) ()
  let priorB ← undefined_int_at (← PreSail.occLabel 4854) ()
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

end MultiplyLongVector

namespace MultiplyLongAccumulateVector
set_option autoImplicit false
set_option maxRecDepth 1024

def accumulate {width : Nat} (sub : Bool) (acc product : BitVec width) : BitVec width :=
  if sub then acc - product else acc + product

def lane (l : Layout false) (sub unsigned : Bool) (a b : BitVec 64)
    (acc : BitVec 128) (i : Nat) : BitVec (2 * l.bits) :=
  accumulate sub (element acc i (2 * l.bits)) (MultiplyLongVector.laneValue l unsigned a b i)

def result (l : Layout false) (sub unsigned : Bool) (a b : BitVec 64)
    (c : BitVec 128) : BitVec 128 :=
  (List.range' 0 l.lanes).foldl (fun out i => insert out i (2 * l.bits) (lane l sub unsigned a b c
      i)) 0

def value (l : Layout false) (sub unsigned high : Bool) (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  result l sub unsigned (Parts.read high n r) (Parts.read high m r) (readV d 128 r)

noncomputable def model (l : Layout false) (sub unsigned high : Bool) (d n m : Fin 32) : SailM
    Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum
    d.val 64 l.lanes l.bits m.val n.val high.toNat sub unsigned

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
    laneBody sub unsigned a b c i carry s = .ok (.yield (laneStep l sub unsigned a b c carry i)) s
        := by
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
      (integer_subrange (MultiplyLongVector.operand l unsigned a i * MultiplyLongVector.operand l
          unsigned b i)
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
  EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) start (laneBody sub unsigned a b c))
      pure

private theorem loop_run (l : Layout false) (sub unsigned : Bool) (a b : BitVec 64) (c : BitVec 128)
    (start : Carry l.bits 64) (s : State) :
    (do let out ← loop l sub unsigned a b c start; pure out.2.2.2.2 : SailM (BitVec 128)) s =
      .ok (result l sub unsigned a b c) s := by
  have positive : 0 < 2 * l.bits := by have := l.width_pos; omega
  simp only [loop, bind, EStateM.bind, v10RangeFoldRunN _ _ _ (laneBody_run l sub unsigned a b c),
    pure, EStateM.pure]
  rw [fold_project (List.range' 0 l.lanes) (fun v : Carry l.bits 64 => v.2.2.2.2)
    (laneStep l sub unsigned a b c) (fun out i => insert out i (2 * l.bits) (lane l sub unsigned a
        b c i))
    (by intros; rfl)]
  simp only [result, insert_aligned _ _ _ positive]
  exact congrArg (fun bits => EStateM.Result.ok bits s)
    (fold_seed (lane l sub unsigned a b c) positive (covers l) start.2.2.2.2 0)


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
  let seed ← Sail.BitVec.castWidth (m := 128) <$> undefined_bitvector_at (← PreSail.occLabel 4830)
      128
  let left ← undefined_int_at (← PreSail.occLabel 4831) ()
  let right ← undefined_int_at (← PreSail.occLabel 4832) ()
  let product ← Sail.BitVec.castWidth (m := 2 * l.bits) <$>
    undefined_bitvector_at (← PreSail.occLabel 4833) (Sail.Int.toNatChecked (2 * (l.bits : Int)))
  let acc ← Sail.BitVec.castWidth (m := 2 * l.bits) <$>
    undefined_bitvector_at (← PreSail.occLabel 4834) (Sail.Int.toNatChecked (2 * (l.bits : Int)))
  let out ← loop l sub unsigned a b c (acc, left, right, product, seed)
  V_set d.val 128 (Sail.BitVec.castWidth out.2.2.2.2)

private theorem model_eq (l : Layout false) (sub unsigned high : Bool) (d n m : Fin 32) :
    model l sub unsigned high d n m = phases l sub unsigned high d n m := by
  unfold model execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum phases loop
      RangeFold.bounds laneBody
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

end MultiplyLongAccumulateVector

def wideningLayout (wide : Bool) (size : BitVec 2) : Option (Layout wide) :=
  if size == 3#2 then none else Layout.fromEncoding size wide

def mullProg (uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [4852, 4853, 4854] d (MultiplyLongVector.value l uns (q == 1#1) n m)

def mlalProg (sub uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [4830, 4831, 4832, 4833, 4834] d
      (MultiplyLongAccumulateVector.value l sub uns (q == 1#1) d n m)

private noncomputable def mullModelFor (uns : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => MultiplyLongVector.model l uns (q == 1#1) d n m

private noncomputable def mlalModelFor (sub uns : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => MultiplyLongAccumulateVector.model l sub uns (q == 1#1) d n m

private theorem mullModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    mullModelFor uns size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (mullProg uns size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : wideningLayout false size with
  | none => simp only [mullModelFor, mullProg, h]; rfl
  | some l =>
    simp only [mullModelFor, mullProg, h]
    exact hVR.result_run (dataSize_legal true)
      (MultiplyLongVector.model_run l uns (q == 1#1) d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem mlalModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (sub uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    mlalModelFor sub uns size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (mlalProg sub uns size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : wideningLayout false size with
  | none => simp only [mlalModelFor, mlalProg, h]; rfl
  | some l =>
    simp only [mlalModelFor, mlalProg, h]
    exact hVR.result_run (dataSize_legal true)
      (MultiplyLongAccumulateVector.model_run l sub uns (q == 1#1) d n m) _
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

theorem step_smull_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product
      = Form.value
      Form.smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (mullProg false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep (m := mullModelFor false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
    ready hbti ?_ (mullModelFor_run ready false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨16, by change 16 < 34; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E20C000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 863 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1)
        _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product,
      mullModelFor, MultiplyLongVector.model, wideningLayout, Layout.fromEncoding, Layout.bits,
      Layout.lanes, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_umull_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product
      = Form.value
      Form.umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (mullProg true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep (m := mullModelFor true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat,
      rm.isLt⟩)
    ready hbti ?_ (mullModelFor_run ready true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨17, by change 17 < 34; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E20C000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 864 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1)
        _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product,
      mullModelFor, MultiplyLongVector.model, wideningLayout, Layout.fromEncoding, Layout.bits,
      Layout.lanes, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_smlal_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum
      = Form.value
      Form.smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (mlalProg false false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep (m := mlalModelFor false false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
    ready hbti ?_ (mlalModelFor_run ready false false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
        rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨4, by change 4 < 34; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E208000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 849 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 0#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum
    (fld word 0 5) (fld word 5 5) (fld word 13 1) (fld word 16 5) (fld word 22 2) (fld word 29 1)
        (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum,
      mlalModelFor, MultiplyLongAccumulateVector.model, wideningLayout, Layout.fromEncoding,
          Layout.bits,
      Layout.lanes, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_smlsl_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum
      = Form.value
      Form.smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (mlalProg true false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep (m := mlalModelFor true false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
    ready hbti ?_ (mlalModelFor_run ready true false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
        rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨5, by change 5 < 34; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E20A000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 850 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 1#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum
    (fld word 0 5) (fld word 5 5) (fld word 13 1) (fld word 16 5) (fld word 22 2) (fld word 29 1)
        (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum,
      mlalModelFor, MultiplyLongAccumulateVector.model, wideningLayout, Layout.fromEncoding,
          Layout.bits,
      Layout.lanes, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_umlal_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum
      = Form.value
      Form.umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (mlalProg false true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep (m := mlalModelFor false true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
    ready hbti ?_ (mlalModelFor_run ready false true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
        rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨6, by change 6 < 34; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E208000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 851 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 0#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum
    (fld word 0 5) (fld word 5 5) (fld word 13 1) (fld word 16 5) (fld word 22 2) (fld word 29 1)
        (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum,
      mlalModelFor, MultiplyLongAccumulateVector.model, wideningLayout, Layout.fromEncoding,
          Layout.bits,
      Layout.lanes, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_umlsl_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum
      = Form.value
      Form.umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (mlalProg true true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep (m := mlalModelFor true true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
    ready hbti ?_ (mlalModelFor_run ready true true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨7, by change 7 < 34; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E20A000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 852 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 1#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum
    (fld word 0 5) (fld word 5 5) (fld word 13 1) (fld word 16 5) (fld word 22 2) (fld word 29 1)
        (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum,
      mlalModelFor, MultiplyLongAccumulateVector.model, wideningLayout, Layout.fromEncoding,
          Layout.bits,
      Layout.lanes, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl


end IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulLongVec
