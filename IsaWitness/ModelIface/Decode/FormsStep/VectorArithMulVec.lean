/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` MUL/PMUL/MLA/MLS vector (4 forms; ported D937 / D969)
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
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulVec

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

namespace Multiply

inductive Operation : Nat → Type where
  | integer (bits : Nat) : Operation bits
  | polynomial : Operation 8

def Operation.poly {bits : Nat} : Operation bits → Bool
  | .integer _ => false
  | .polynomial => true

def polynomial8 (a b : BitVec 8) : BitVec 8 :=
  let wide := b.zeroExtend 16
  let product := (List.range' 0 8).foldl (fun result i =>
    if a.getLsbD i then result ^^^ (wide <<< i) else result) 0
  product.extractLsb' 0 8

def calculate {bits : Nat} (op : Operation bits) (a b : BitVec bits) : BitVec bits :=
  match op with
  | .integer n => lowBits n ((a.toNat : Int) * b.toNat)
  | .polynomial => polynomial8 a b

def lane {w : Nat} (g : Shape w) (op : Operation g.bits) (a b : BitVec w) (i : Nat) : BitVec
    g.bits :=
  calculate op (element a i g.bits) (element b i g.bits)

def value {w : Nat} (g : Shape w) (op : Operation g.bits) (n m : Fin 32) (r : Regs) : BitVec w :=
  g.packed (lane g op (readV n w r) (readV m w r))

noncomputable def model {w : Nat} (g : Shape w) (op : Operation g.bits) (d n m : Fin 32) : SailM
    Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product d.val w g.lanes g.bits
      m.val n.val op.poly


private def polyBody (a b : BitVec 8) (i : Int) (result : BitVec 16) :
    Id (ForInStep (BitVec 16)) :=
  pure (.yield (if (BitVec.setWidth 1 (BitVec.join1 [BitVec.access a (Sail.Int.toNatChecked i)]))
      == 1#1 then
    result ^^^ (b.zeroExtend 16 <<< i) else result))

private def polyStep (a b : BitVec 8) (result : BitVec 16) (i : Nat) : BitVec 16 :=
  if a.getLsbD i then result ^^^ (b.zeroExtend 16 <<< i) else result

private theorem polyLoop (a b : BitVec 8) :
    (forIn (m := Id) (RangeFold.bounds 8) (0 : BitVec 16) (polyBody a b)) =
      (List.range' 0 8).foldl (polyStep a b) 0 := by
  have body (i : Nat) (hi : i < 8) (result : BitVec 16) :
      polyBody a b i result = pure (.yield (polyStep a b result i)) := by
    have nat : Sail.Int.toNatChecked (i : Int) = i := by simp
    have tested : ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access a i])) == 1#1) = a.getLsbD i :=
        by
      rw [IsaWitness.ModelIface.Decode.singletonAccess a i hi]
      cases a.getLsbD i <;> rfl
    unfold polyBody polyStep
    rw [nat, tested]
    rfl
  have atIndex (remaining i : Nat) (count : i + remaining = 8) (acc : BitVec 16)
      (modular : (↑i - (RangeFold.bounds 8).start) % (RangeFold.bounds 8).step = 0) :
      IntRange.forIn'.loop (m := Id) (RangeFold.bounds 8) (fun j _ r => polyBody a b j r) acc i
          modular =
        (List.range' i remaining).foldl (polyStep a b) acc := by
    induction remaining generalizing i acc with
    | zero =>
      have beyond : ¬ (i : Int) ∈ RangeFold.bounds 8 := by rw [hRF.mem_bounds]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right beyond]
      rfl
    | succ left ih =>
      have before : i < 8 := by omega
      have inside : (i : Int) ∈ RangeFold.bounds 8 := hRF.mem_bounds.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left inside, body i before]
      simp only [List.range'_succ, List.foldl_cons]
      exact ih (i + 1) (by omega) (polyStep a b acc i) (by simp [RangeFold.bounds])
  exact atIndex 8 0 rfl 0 (by simp [RangeFold.bounds])

private theorem polynomial8_sail (a b : BitVec 8) :
    (Sail.BitVec.castWidth (Sail.BitVec.extractLsb (PolynomialMult a b) 7 0) : BitVec 8) =
      polynomial8 a b := by
  have shape : PolynomialMult a b =
      forIn (m := Id) (RangeFold.bounds 8) (0 : BitVec 16) (polyBody a b) := by
    unfold PolynomialMult polyBody
    simp only [Sail.BitVec.length, Sail.BitVec.castWidth_eq, Zeros, Sail.BitVec.zeroExtend]
    rfl
  rw [shape, polyLoop]
  rfl

private theorem calculate_sail {bits : Nat} (op : Operation bits) (a b : BitVec bits) :
    (if op.poly then Sail.BitVec.castWidth (Sail.BitVec.extractLsb (PolynomialMult a b)
       (Sail.Int.toNatChecked ((bits : Int) -i 1)) 0)
     else Sail.BitVec.castWidth (integer_subrange ((a.toNat : Int) *i b.toNat) ((bits : Int) -i 1)
         0)) =
      calculate op a b := by
  cases op
  · rfl
  · exact polynomial8_sail a b

private abbrev Carry (e w : Nat) := BitVec e × BitVec e × BitVec e × BitVec w

private def laneStep {w : Nat} (g : Shape w) (op : Operation g.bits) (a b : BitVec w)
    (acc : Carry g.bits w) (i : Nat) : Carry g.bits w :=
  (element a i g.bits, element b i g.bits, lane g op a b i,
    insert acc.2.2.2 i g.bits (lane g op a b i))

private noncomputable def laneBody {datasize esize : Nat} (poly : Bool) (operand1 operand2 :
    BitVec datasize)
    (e : Int) (acc : Carry esize datasize) : SailM (ForInStep (Carry esize datasize)) := do
  let (_, _, _, result) := acc
  let out ← do
    let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let element1 := (w__0 : (BitVec esize))
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
      (BitVec esize) )
    let element2 := (w__1 : (BitVec esize))
    let product : (BitVec esize) :=
      if (poly : Bool)
      then
        (Sail.BitVec.castWidth (Sail.BitVec.extractLsb (PolynomialMult element1 element2)
          (Sail.Int.toNatChecked ((esize -i 1))) 0))
      else
        (Sail.BitVec.castWidth (integer_subrange
          ((BitVec.toNat element1) *i (BitVec.toNat element2)) (esize -i 1) 0))
    let w__2 ← (( do (Elem_set result e esize (Sail.BitVec.castWidth product)) ) : SailM
      (BitVec datasize) )
    let result := (w__2 : (BitVec datasize))
    (pure ((element1, element2, product, result)))

  pure (.yield out)

private theorem lane_run {w : Nat} (g : Shape w) (op : Operation g.bits) (a b : BitVec w)
    (i : Nat) (inside : i < g.lanes) (acc : Carry g.bits w) (s : State) :
    laneBody op.poly a b i acc s = .ok (.yield (laneStep g op a b acc i)) s := by
  have fit := g.inBounds i inside
  simp only [laneBody, laneStep, lane, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run a i g.bits fit, element_run b i g.bits fit, Sail.BitVec.castWidth_eq,
    calculate_sail, insert_run acc.2.2.2 i g.bits _ fit, pure, EStateM.pure]

private noncomputable def loop {datasize esize : Nat} (elements : Int) (poly : Bool)
    (operand1 operand2 : BitVec datasize) (element1 element2 product : BitVec esize)
    (result : BitVec datasize) : SailM (Carry esize datasize) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, product, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, product, result) := loop_vars
        loop_vars ← do
          let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
            (BitVec esize) )
          let element1 := (w__0 : (BitVec esize))
          let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
            (BitVec esize) )
          let element2 := (w__1 : (BitVec esize))
          let product : (BitVec esize) :=
            if (poly : Bool)
            then
              (Sail.BitVec.castWidth (Sail.BitVec.extractLsb (PolynomialMult element1 element2)
                (Sail.Int.toNatChecked ((esize -i 1))) 0))
            else
              (Sail.BitVec.castWidth (integer_subrange
                ((BitVec.toNat element1) *i (BitVec.toNat element2)) (esize -i 1) 0))
          let w__2 ← (( do (Elem_set result e esize (Sail.BitVec.castWidth product)) ) : SailM
            (BitVec datasize) )
          let result := (w__2 : (BitVec datasize))
          (pure ((element1, element2, product, result)))
      (pure loop_vars)) ) : SailM
    ((BitVec esize) × (BitVec esize) × (BitVec esize) × (BitVec datasize)) )

private theorem loop_run {w : Nat} (g : Shape w) (op : Operation g.bits) (a b seed : BitVec w)
    (initialA initialB initialProduct : BitVec g.bits) (s : State) :
    (do let out ← loop g.lanes op.poly a b initialA initialB initialProduct seed
        pure out.2.2.2 : SailM (BitVec w)) s = .ok (g.packed (lane g op a b)) s := by
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (initialA, initialB, initialProduct, seed)
      (laneBody op.poly a b)) (fun v => pure v)) (fun v => pure v.2.2.2) s = _
  simp only [EStateM.bind, v10RangeFoldRunN _ _ _ (lane_run g op a b), pure, EStateM.pure]
  have projected := fold_project (List.range' 0 g.lanes) (fun v => v.2.2.2) (laneStep g op a b)
    (fun acc i => insert acc i g.bits (lane g op a b i)) (fun _ _ => rfl)
    (initialA, initialB, initialProduct, seed)
  exact congrArg (fun v => EStateM.Result.ok v s) (projected.trans (shape_fold_packed g _ seed))


private noncomputable def write {w : Nat} (g : Shape w) (op : Operation g.bits) (d : Fin 32)
    (a b seed : BitVec w) (initialA initialB initialProduct : BitVec g.bits) : SailM Unit := do
  let out ← loop g.lanes op.poly a b initialA initialB initialProduct seed
  V_set d.val w (Sail.BitVec.castWidth out.2.2.2)

private theorem write_run {w : Nat} (g : Shape w) (op : Operation g.bits) (d : Fin 32) (a b seed :
    BitVec w)
    (initialA initialB initialProduct : BitVec g.bits) (s : State) :
    write g op d a b seed initialA initialB initialProduct s = V_set d.val w (g.packed (lane g op
        a b)) s := by
  have h := loop_run g op a b seed initialA initialB initialProduct s
  cases ran : loop g.lanes op.poly a b initialA initialB initialProduct seed s with
  | error e t =>
    simp only [bind, EStateM.bind, ran] at h
    cases h
  | ok result t =>
    simp only [bind, EStateM.bind, ran, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    obtain ⟨out, state⟩ := h
    subst t
    simp only [write, bind, EStateM.bind, ran, Sail.BitVec.castWidth_eq, out]

private noncomputable def phases {w : Nat} (g : Shape w) (op : Operation g.bits) (d n m : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth (m := w) <$> V_read n.val w
  let b ← Sail.BitVec.castWidth (m := w) <$> V_read m.val w
  let seed ← (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← PreSail.occLabel 4664)
    (Sail.Int.toNatChecked (w : Int))) : SailM (BitVec w))
  let initialA ← (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← PreSail.occLabel 4665)
    (Sail.Int.toNatChecked (g.bits : Int))) : SailM (BitVec g.bits))
  let initialB ← (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← PreSail.occLabel 4666)
    (Sail.Int.toNatChecked (g.bits : Int))) : SailM (BitVec g.bits))
  let initialProduct ← (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← PreSail.occLabel 4667)
    (Sail.Int.toNatChecked (g.bits : Int))) : SailM (BitVec g.bits))
  write g op d a b seed initialA initialB initialProduct

private theorem phases_eq {w : Nat} (g : Shape w) (op : Operation g.bits) (d n m : Fin 32) :
    model g op d n m = phases g op d n m := rfl

theorem model_run {w : Nat} (g : Shape w) (op : Operation g.bits) (d n m : Fin 32) :
    VectorResult.ResultEquation (model g op d n m) [4664, 4665, 4666, 4667] d (value g op n m) := by
  intro s
  rw [phases_eq]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, read, occLabel_run, PreSail.undefined_bitvector_at,
          PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      write_run, value, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl


end Multiply

namespace MultiplyAccumulate

def product {w : Nat} (g : Shape w) (a b : BitVec w) (i : Nat) : BitVec g.bits :=
  lowBits g.bits ((element a i g.bits).toNat * (element b i g.bits).toNat : Int)

def lane {w : Nat} (g : Shape w) (sub : Bool) (a b c : BitVec w) (i : Nat) : BitVec g.bits :=
  let acc := element c i g.bits
  let p := product g a b i
  if sub then acc - p else acc + p

def value {w : Nat} (g : Shape w) (sub : Bool) (d n m : Fin 32) (r : Regs) : BitVec w :=
  g.packed (lane g sub (readV n w r) (readV m w r) (readV d w r))

noncomputable def model {w : Nat} (g : Shape w) (sub : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum d.val w g.lanes g.bits
      m.val n.val sub


private abbrev Carry (e w : Nat) := BitVec e × BitVec e × BitVec e × BitVec w

private def laneStep {w : Nat} (g : Shape w) (sub : Bool) (a b c : BitVec w)
    (acc : Carry g.bits w) (i : Nat) : Carry g.bits w :=
  (element a i g.bits, element b i g.bits, product g a b i,
    insert acc.2.2.2 i g.bits (lane g sub a b c i))

private noncomputable def laneBody {datasize esize : Nat} (sub_op : Bool) (operand1 operand2
    operand3 : BitVec datasize)
    (e : Int) (acc : Carry esize datasize) : SailM (ForInStep (Carry esize datasize)) := do
  let (_, _, _, result) := acc
  let out ← do
    let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let element1 := (w__0 : (BitVec esize))
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
      (BitVec esize) )
    let element2 := (w__1 : (BitVec esize))
    let product : (BitVec esize) :=
      (Sail.BitVec.castWidth (integer_subrange
        ((BitVec.toNat element1) *i (BitVec.toNat element2)) (esize -i 1) 0))
    let result ← (( do
      if (sub_op : Bool)
      then
        (do
          let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e esize)) ) :
            SailM (BitVec esize) )
          (Elem_set result e esize (Sail.BitVec.castWidth (w__2 - product))))
      else
        (do
          let w__4 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e esize)) ) :
            SailM (BitVec esize) )
          (Elem_set result e esize (Sail.BitVec.castWidth (w__4 + product)))) ) : SailM
      (BitVec datasize) )
    (pure ((element1, element2, product, result)))

  pure (.yield out)

private theorem lane_run {w : Nat} (g : Shape w) (sub : Bool) (a b c : BitVec w)
    (i : Nat) (inside : i < g.lanes) (acc : Carry g.bits w) (s : State) :
    laneBody sub a b c i acc s = .ok (.yield (laneStep g sub a b c acc i)) s := by
  have fit := g.inBounds i inside
  cases sub <;>
    simp only [laneBody, laneStep, lane, product, lowBits, bind, EStateM.bind, Functor.map,
        EStateM.map,
      element_run a i g.bits fit, element_run b i g.bits fit, element_run c i g.bits fit,
      Sail.BitVec.castWidth_eq, insert_run acc.2.2.2 i g.bits _ fit, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, pure, EStateM.pure] <;> rfl

private noncomputable def loop {datasize esize : Nat} (elements : Int) (sub_op : Bool)
    (operand1 operand2 operand3 : BitVec datasize) (element1 element2 product : BitVec esize)
    (result : BitVec datasize) : SailM (Carry esize datasize) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, product, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, product, result) := loop_vars
        loop_vars ← do
          let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
            (BitVec esize) )
          let element1 := (w__0 : (BitVec esize))
          let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e esize)) ) : SailM
            (BitVec esize) )
          let element2 := (w__1 : (BitVec esize))
          let product : (BitVec esize) :=
            (Sail.BitVec.castWidth (integer_subrange
              ((BitVec.toNat element1) *i (BitVec.toNat element2)) (esize -i 1) 0))
          let result ← (( do
            if (sub_op : Bool)
            then
              (do
                let w__2 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e esize)) ) :
                  SailM (BitVec esize) )
                (Elem_set result e esize (Sail.BitVec.castWidth (w__2 - product))))
            else
              (do
                let w__4 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand3 e esize)) ) :
                  SailM (BitVec esize) )
                (Elem_set result e esize (Sail.BitVec.castWidth (w__4 + product)))) ) : SailM
            (BitVec datasize) )
          (pure ((element1, element2, product, result)))
      (pure loop_vars)) ) : SailM
    ((BitVec esize) × (BitVec esize) × (BitVec esize) × (BitVec datasize)) )

private theorem loop_run {w : Nat} (g : Shape w) (sub : Bool) (a b c seed : BitVec w)
    (initialA initialB initialProduct : BitVec g.bits) (s : State) :
    (do let out ← loop g.lanes sub a b c initialA initialB initialProduct seed
        pure out.2.2.2 : SailM (BitVec w)) s = .ok (g.packed (lane g sub a b c)) s := by
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (initialA, initialB, initialProduct, seed)
      (laneBody sub a b c)) (fun v => pure v)) (fun v => pure v.2.2.2) s = _
  simp only [EStateM.bind, v10RangeFoldRunN _ _ _ (lane_run g sub a b c), pure, EStateM.pure]
  have projected := fold_project (List.range' 0 g.lanes) (fun v => v.2.2.2) (laneStep g sub a b c)
    (fun acc i => insert acc i g.bits (lane g sub a b c i)) (fun _ _ => rfl)
    (initialA, initialB, initialProduct, seed)
  exact congrArg (fun v => EStateM.Result.ok v s) (projected.trans (shape_fold_packed g _ seed))


private noncomputable def write {w : Nat} (g : Shape w) (sub : Bool) (d : Fin 32)
    (a b c seed : BitVec w) (initialA initialB initialProduct : BitVec g.bits) : SailM Unit := do
  let out ← loop g.lanes sub a b c initialA initialB initialProduct seed
  V_set d.val w (Sail.BitVec.castWidth out.2.2.2)

private theorem write_run {w : Nat} (g : Shape w) (sub : Bool) (d : Fin 32) (a b c seed : BitVec w)
    (initialA initialB initialProduct : BitVec g.bits) (s : State) :
    write g sub d a b c seed initialA initialB initialProduct s = V_set d.val w (g.packed (lane g
        sub a b c)) s := by
  have h := loop_run g sub a b c seed initialA initialB initialProduct s
  cases ran : loop g.lanes sub a b c initialA initialB initialProduct seed s with
  | error e t =>
    simp only [bind, EStateM.bind, ran] at h
    cases h
  | ok result t =>
    simp only [bind, EStateM.bind, ran, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    obtain ⟨out, state⟩ := h
    subst t
    simp only [write, bind, EStateM.bind, ran, Sail.BitVec.castWidth_eq, out]

private noncomputable def phases {w : Nat} (g : Shape w) (sub : Bool) (d n m : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth (m := w) <$> V_read n.val w
  let b ← Sail.BitVec.castWidth (m := w) <$> V_read m.val w
  let c ← Sail.BitVec.castWidth (m := w) <$> V_read d.val w
  let seed ← (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← PreSail.occLabel 4647)
    (Sail.Int.toNatChecked (w : Int))) : SailM (BitVec w))
  let initialA ← (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← PreSail.occLabel 4648)
    (Sail.Int.toNatChecked (g.bits : Int))) : SailM (BitVec g.bits))
  let initialB ← (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← PreSail.occLabel 4649)
    (Sail.Int.toNatChecked (g.bits : Int))) : SailM (BitVec g.bits))
  let initialProduct ← (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← PreSail.occLabel 4650)
    (Sail.Int.toNatChecked (g.bits : Int))) : SailM (BitVec g.bits))
  write g sub d a b c seed initialA initialB initialProduct

private theorem phases_eq {w : Nat} (g : Shape w) (sub : Bool) (d n m : Fin 32) :
    model g sub d n m = phases g sub d n m := rfl

theorem model_run {w : Nat} (g : Shape w) (sub : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (model g sub d n m) [4647, 4648, 4649, 4650] d (value g sub d n m)
        := by
  intro s
  rw [phases_eq]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, read, occLabel_run, PreSail.undefined_bitvector_at,
          PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      write_run, value, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl


end MultiplyAccumulate

def mulLayout (wide : Bool) (size : BitVec 2) : Option (Layout wide) :=
  if size == 3#2 then none else Layout.fromEncoding size wide

def pmulLayout (wide : Bool) (size : BitVec 2) : Option (Layout wide) :=
  if size == 0#2 then some (.byte wide) else none

def mulProg (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match mulLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [4664, 4665, 4666, 4667] d (Multiply.value (.vector l) (.integer
      l.bits) n m)

def pmulProg (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  if size == 0#2 then
    VectorResult.prog [4664, 4665, 4666, 4667] d (Multiply.value (.vector (.byte (q == 1#1)))
        .polynomial n m)
  else .raise (fun _ => .Error_Undefined ())

def mlaProg (sub : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match mulLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [4647, 4648, 4649, 4650] d (MultiplyAccumulate.value (.vector l)
      sub d n m)

private noncomputable def mulModelFor (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : SailM
    Unit :=
  match mulLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => Multiply.model (.vector l) (.integer l.bits) d n m

private noncomputable def pmulModelFor (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : SailM
    Unit :=
  if size == 0#2 then Multiply.model (.vector (.byte (q == 1#1))) .polynomial d n m
  else sailThrow (.Error_Undefined ())

private noncomputable def mlaModelFor (sub : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin
    32) : SailM Unit :=
  match mulLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => MultiplyAccumulate.model (.vector l) sub d n m

private theorem mulModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    mulModelFor size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (mulProg size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : mulLayout (q == 1#1) size with
  | none => simp only [mulModelFor, mulProg, h]; rfl
  | some l =>
    simp only [mulModelFor, mulProg, h]
    exact hVR.result_run (dataSize_legal (q == 1#1)) (Multiply.model_run (.vector l) (.integer
        l.bits) d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem pmulModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    pmulModelFor size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (pmulProg size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  by_cases h : (size == 0#2) = true
  · simp only [pmulModelFor, pmulProg, h, ↓reduceIte]
    exact hVR.result_run (dataSize_legal (q == 1#1)) (Multiply.model_run (.vector (.byte (q ==
        1#1))) .polynomial d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])
  · simp only [pmulModelFor, pmulProg, h, ↓reduceIte]; rfl

private theorem mlaModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (sub : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    mlaModelFor sub size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (mlaProg sub size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : mulLayout (q == 1#1) size with
  | none => simp only [mlaModelFor, mlaProg, h]; rfl
  | some l =>
    simp only [mlaModelFor, mlaProg, h]
    exact hVR.result_run (dataSize_legal (q == 1#1))
      (MultiplyAccumulate.model_run (.vector l) sub d n m) _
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

theorem step_mul_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product
      = Form.value
      Form.mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (mulProg size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep (m := mulModelFor size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat,
      rm.isLt⟩)
    ready hbti ?_ (mulModelFor_run ready size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat,
        rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨31, by change 31 < 42; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E209C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 704 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1)
        _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product,
      mulModelFor, mulLayout, Multiply.model, Layout.fromEncoding, Layout.bits, Layout.lanes,
      Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_pmul {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product
      = Form.value
      Form.pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (pmulProg size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep (m := pmulModelFor size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat,
      rm.isLt⟩)
    ready hbti ?_ (pmulModelFor_run ready size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨32, by change 32 < 42; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E209C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 705 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1)
        _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product,
      pmulModelFor, pmulLayout, Multiply.model, Layout.fromEncoding, Layout.bits, Layout.lanes,
      Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_mla_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum
      = Form.value
      Form.mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (mlaProg false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep (m := mlaModelFor false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat,
      rm.isLt⟩)
    ready hbti ?_ (mlaModelFor_run ready false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨27, by change 27 < 42; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E209400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 692 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1)
        _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum,
      mlaModelFor, mulLayout, MultiplyAccumulate.model, Layout.fromEncoding, Layout.bits,
          Layout.lanes,
      Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_mls_vec {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum
      = Form.value
      Form.mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (mlaProg true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep (m := mlaModelFor true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat,
      rm.isLt⟩)
    ready hbti ?_ (mlaModelFor_run ready true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨28, by change 28 < 42; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E209400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 693 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1)
        _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum,
      mlaModelFor, mulLayout, MultiplyAccumulate.model, Layout.fromEncoding, Layout.bits,
          Layout.lanes,
      Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl


end IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulVec
