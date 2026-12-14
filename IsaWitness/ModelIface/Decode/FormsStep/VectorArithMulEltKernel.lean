/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulLongVec
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# `FormsStep` kernel for `VectorArithmetic` indexed multiply (9 forms; ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulLongVec
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulEltKernel

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

theorem bit2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have upper : x.toNat < 4 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases vals with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

theorem bit1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))


namespace IndexedMultiplyAccumulate

structure Source {w : Nat} (g : Shape w) where
  wide : Bool
  index : Nat
  within : (index + 1) * g.bits ≤ dataSize wide
  register : Fin 32

structure Selection (wide : Bool) where
  layout : Layout wide
  source : Source (Shape.vector layout)

def product {w : Nat} (g : Shape w) (a : BitVec w) (b : Int) (i : Nat) : BitVec g.bits :=
  lowBits g.bits (((element a i g.bits).toNat : Int) * b)

def lane {w : Nat} (g : Shape w) (sub : Bool) (a : BitVec w) (b : Int) (c : BitVec w) (i : Nat) :
    BitVec g.bits :=
  let acc := element c i g.bits
  let p := product g a b i
  if sub then acc - p else acc + p

def sourceValue {w : Nat} {g : Shape w} (source : Source g) (r : Regs) : Int :=
  (element (readV source.register (dataSize source.wide) r) source.index g.bits).toNat

def value {w : Nat} (g : Shape w) (source : Source g) (sub : Bool) (d n : Fin 32) (r : Regs) :
    BitVec w :=
  g.packed (lane g sub (readV n w r) (sourceValue source r) (readV d w r))

noncomputable def model {w : Nat} (g : Shape w) (source : Source g) (sub : Bool) (d n : Fin 32) :
    SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int d.val w g.lanes g.bits
    (dataSize source.wide) source.index source.register.val n.val sub


theorem halfBound (wide : Bool) (h l m : BitVec 1) :
    (((h +++ l) +++ m).toNat + 1) * (Shape.vector (Layout.half wide)).bits ≤ dataSize (h == 1#1)
        := by
  rcases bit1_cases h with rfl | rfl <;>
    rcases bit1_cases l with rfl | rfl <;>
    rcases bit1_cases m with rfl | rfl <;> cases wide <;> decide

theorem wordBound (wide : Bool) (h l : BitVec 1) :
    ((h +++ l).toNat + 1) * (Shape.vector (Layout.word wide)).bits ≤ dataSize (h == 1#1) := by
  rcases bit1_cases h with rfl | rfl <;>
    rcases bit1_cases l with rfl | rfl <;> cases wide <;> decide

def select (wide : Bool) (size : BitVec 2) (h l m : BitVec 1) (rm : BitVec 4) :
    Option (Selection wide) :=
  match size.toNat with
  | 1 =>
    let reg := 0#1 +++ rm
    some ⟨.half wide, ⟨h == 1#1, ((h +++ l) +++ m).toNat, halfBound wide h l m, ⟨reg.toNat,
        reg.isLt⟩⟩⟩
  | 2 =>
    let reg := m +++ rm
    some ⟨.word wide, ⟨h == 1#1, (h +++ l).toNat, wordBound wide h l, ⟨reg.toNat, reg.isLt⟩⟩⟩
  | _ => none

private abbrev Carry (e w : Nat) := Int × BitVec e × BitVec w

private def laneStep {w : Nat} (g : Shape w) (sub : Bool) (a : BitVec w) (b : Int) (c : BitVec w)
    (acc : Carry g.bits w) (i : Nat) : Carry g.bits w :=
  ((element a i g.bits).toNat, product g a b i,
    insert acc.2.2 i g.bits (lane g sub a b c i))

private noncomputable def laneBody {datasize esize : Nat} (sub_op : Bool)
    (operand1 : BitVec datasize) (element2 : Int) (operand3 : BitVec datasize)
    (e : Int) (acc : Carry esize datasize) : SailM (ForInStep (Carry esize datasize)) := do
  let (_, _, result) := acc
  let out ← do
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let element1 : Int := ((BitVec.toNat w__1) : Int)
    let product : (BitVec esize) :=
      (Sail.BitVec.castWidth (integer_subrange (element1 *i element2) (esize -i 1) 0))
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
    (pure ((element1, product, result)))

  pure (.yield out)

private theorem lane_run {w : Nat} (g : Shape w) (sub : Bool) (a : BitVec w) (b : Int) (c : BitVec
    w)
    (i : Nat) (inside : i < g.lanes) (acc : Carry g.bits w) (s : State) :
    laneBody sub a b c i acc s = .ok (.yield (laneStep g sub a b c acc i)) s := by
  have fit := g.inBounds i inside
  cases sub <;>
    simp only [laneBody, laneStep, lane, product, lowBits, bind, EStateM.bind, Functor.map,
        EStateM.map,
      element_run a i g.bits fit, element_run c i g.bits fit,
      Sail.BitVec.castWidth_eq, insert_run acc.2.2 i g.bits _ fit, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, pure, EStateM.pure] <;> rfl

private noncomputable def loop {datasize esize : Nat} (elements : Int) (sub_op : Bool)
    (operand1 : BitVec datasize) (element2 : Int) (operand3 : BitVec datasize)
    (element1 : Int) (product : BitVec esize) (result : BitVec datasize) : SailM (Carry esize
        datasize) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, product, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, product, result) := loop_vars
        loop_vars ← do
          let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
            (BitVec esize) )
          let element1 : Int := ((BitVec.toNat w__1) : Int)
          let product : (BitVec esize) :=
            (Sail.BitVec.castWidth (integer_subrange (element1 *i element2) (esize -i 1) 0))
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
          (pure ((element1, product, result)))
      (pure loop_vars)) ) : SailM (Int × (BitVec esize) × (BitVec datasize)) )

private theorem loop_run {w : Nat} (g : Shape w) (sub : Bool) (a : BitVec w) (b : Int) (c seed :
    BitVec w)
    (initialA : Int) (initialProduct : BitVec g.bits) (s : State) :
    (do let out ← loop g.lanes sub a b c initialA initialProduct seed
        pure out.2.2 : SailM (BitVec w)) s = .ok (g.packed (lane g sub a b c)) s := by
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (initialA, initialProduct, seed)
      (laneBody sub a b c)) (fun v => pure v)) (fun v => pure v.2.2) s = _
  simp only [EStateM.bind, v10RangeFoldRunN _ _ _ (lane_run g sub a b c), pure, EStateM.pure]
  have projected := fold_project (List.range' 0 g.lanes) (fun v => v.2.2) (laneStep g sub a b c)
    (fun acc i => insert acc i g.bits (lane g sub a b c i)) (fun _ _ => rfl)
    (initialA, initialProduct, seed)
  exact congrArg (fun v => EStateM.Result.ok v s) (projected.trans (shape_fold_packed g _ seed))


private noncomputable def write {w : Nat} (g : Shape w) (sub : Bool) (d : Fin 32)
    (a : BitVec w) (b : Int) (c seed : BitVec w) (initialA : Int) (initialProduct : BitVec g.bits)
        : SailM Unit := do
  let out ← loop g.lanes sub a b c initialA initialProduct seed
  V_set d.val w (Sail.BitVec.castWidth out.2.2)

private theorem write_run {w : Nat} (g : Shape w) (sub : Bool) (d : Fin 32) (a : BitVec w) (b :
    Int) (c seed : BitVec w)
    (initialA : Int) (initialProduct : BitVec g.bits) (s : State) :
    write g sub d a b c seed initialA initialProduct s = V_set d.val w (g.packed (lane g sub a b
        c)) s := by
  have h := loop_run g sub a b c seed initialA initialProduct s
  cases ran : loop g.lanes sub a b c initialA initialProduct seed s with
  | error e t =>
    simp only [bind, EStateM.bind, ran] at h
    cases h
  | ok result t =>
    simp only [bind, EStateM.bind, ran, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    obtain ⟨out, state⟩ := h
    subst t
    simp only [write, bind, EStateM.bind, ran, Sail.BitVec.castWidth_eq, out]

private noncomputable def phases {w : Nat} (g : Shape w) (source : Source g) (sub : Bool) (d n :
    Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth (m := w) <$> V_read n.val w
  let b ← Sail.BitVec.castWidth (m := dataSize source.wide) <$> V_read source.register.val
      (dataSize source.wide)
  let c ← Sail.BitVec.castWidth (m := w) <$> V_read d.val w
  let seed ← (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← PreSail.occLabel 4651)
    (Sail.Int.toNatChecked (w : Int))) : SailM (BitVec w))
  let initialA ← undefined_int_at (← PreSail.occLabel 4652) ()
  let initialProduct ← (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← PreSail.occLabel 4653)
    (Sail.Int.toNatChecked (g.bits : Int))) : SailM (BitVec g.bits))
  let selected ← (Sail.BitVec.castWidth <$> Elem_read b (source.index : Int) g.bits : SailM
      (BitVec g.bits))
  write g sub d a selected.toNat c seed initialA initialProduct

private theorem phases_eq {w : Nat} (g : Shape w) (source : Source g) (sub : Bool) (d n : Fin 32) :
    model g source sub d n = phases g source sub d n := rfl

theorem model_run {w : Nat} (g : Shape w) (source : Source g) (sub : Bool) (d n : Fin 32) :
    VectorResult.ResultEquation (model g source sub d n) [4651, 4652, 4653] d (value g source sub
        d n) := by
  intro s
  rw [phases_eq]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  have indexedRead (t : State) := readV_run source.register (dataSize source.wide) (dataSize_legal
      source.wide) t
  have selected (r : Regs) (t : State) :=
    element_run (readV source.register (dataSize source.wide) r) source.index g.bits source.within t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, read, indexedRead, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
          pure, EStateM.pure,
      Sail.BitVec.castWidth_eq, selected, write_run, value, sourceValue, BtiStep.bumpsState,
      List.foldl_cons, List.foldl_nil] <;> rfl


end IndexedMultiplyAccumulate

open IndexedMultiplyAccumulate

namespace IndexedMultiply

open IndexedMultiplyAccumulate (Source)

def product {w : Nat} (g : Shape w) (a : BitVec w) (b : Int) (i : Nat) : BitVec g.bits :=
  lowBits g.bits (((element a i g.bits).toNat : Int) * b)

def sourceValue {w : Nat} {g : Shape w} (source : Source g) (r : Regs) : Int :=
  (element (readV source.register (dataSize source.wide) r) source.index g.bits).toNat

def value {w : Nat} (g : Shape w) (source : Source g) (n : Fin 32) (r : Regs) : BitVec w :=
  g.packed (product g (readV n w r) (sourceValue source r))

noncomputable def model {w : Nat} (g : Shape w) (source : Source g) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_element_mul_int d.val w g.lanes g.bits
    (dataSize source.wide) source.index source.register.val n.val


open IndexedMultiplyAccumulate (Source)

private abbrev Carry (e w : Nat) := Int × BitVec e × BitVec w

private def laneStep {w : Nat} (g : Shape w) (a : BitVec w) (b : Int)
    (acc : Carry g.bits w) (i : Nat) : Carry g.bits w :=
  ((element a i g.bits).toNat, product g a b i,
    insert acc.2.2 i g.bits (product g a b i))

private noncomputable def laneBody {datasize esize : Nat}     (operand1 : BitVec datasize)
    (element2 : Int)
    (e : Int) (acc : Carry esize datasize) : SailM (ForInStep (Carry esize datasize)) := do
  let (_, _, result) := acc
  let out ← do
    let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
      (BitVec esize) )
    let element1 : Int := ((BitVec.toNat w__1) : Int)
    let product : (BitVec esize) :=
      (Sail.BitVec.castWidth (integer_subrange (element1 *i element2) (esize -i 1) 0))
    let w__2 ← (( do (Elem_set result e esize (Sail.BitVec.castWidth product)) ) : SailM
      (BitVec datasize) )
    let result := (w__2 : (BitVec datasize))
    (pure ((element1, product, result)))

  pure (.yield out)

private theorem lane_run {w : Nat} (g : Shape w) (a : BitVec w) (b : Int)
    (i : Nat) (inside : i < g.lanes) (acc : Carry g.bits w) (s : State) :
    laneBody a b i acc s = .ok (.yield (laneStep g a b acc i)) s := by
  have fit := g.inBounds i inside
  simp only [laneBody, laneStep, product, lowBits, bind, EStateM.bind, Functor.map, EStateM.map,
      element_run a i g.bits fit,
      Sail.BitVec.castWidth_eq, insert_run acc.2.2 i g.bits _ fit, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, pure, EStateM.pure] <;> rfl

private noncomputable def loop {datasize esize : Nat} (elements : Int)     (operand1 : BitVec
    datasize) (element2 : Int)
    (element1 : Int) (product : BitVec esize) (result : BitVec datasize) : SailM (Carry esize
        datasize) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, product, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, product, result) := loop_vars
        loop_vars ← do
          let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand1 e esize)) ) : SailM
            (BitVec esize) )
          let element1 : Int := ((BitVec.toNat w__1) : Int)
          let product : (BitVec esize) :=
            (Sail.BitVec.castWidth (integer_subrange (element1 *i element2) (esize -i 1) 0))
          let w__2 ← (( do (Elem_set result e esize (Sail.BitVec.castWidth product)) ) : SailM
            (BitVec datasize) )
          let result := (w__2 : (BitVec datasize))
          (pure ((element1, product, result)))
      (pure loop_vars)) ) : SailM (Int × (BitVec esize) × (BitVec datasize)) )

private theorem loop_run {w : Nat} (g : Shape w) (a : BitVec w) (b : Int) (seed : BitVec w)
    (initialA : Int) (initialProduct : BitVec g.bits) (s : State) :
    (do let out ← loop g.lanes a b initialA initialProduct seed
        pure out.2.2 : SailM (BitVec w)) s = .ok (g.packed (product g a b)) s := by
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (initialA, initialProduct, seed)
      (laneBody a b)) (fun v => pure v)) (fun v => pure v.2.2) s = _
  simp only [EStateM.bind, v10RangeFoldRunN _ _ _ (lane_run g a b), pure, EStateM.pure]
  have projected := fold_project (List.range' 0 g.lanes) (fun v => v.2.2) (laneStep g a b)
    (fun acc i => insert acc i g.bits (product g a b i)) (fun _ _ => rfl)
    (initialA, initialProduct, seed)
  exact congrArg (fun v => EStateM.Result.ok v s) (projected.trans (shape_fold_packed g _ seed))


private noncomputable def write {w : Nat} (g : Shape w) (d : Fin 32)
    (a : BitVec w) (b : Int) (seed : BitVec w) (initialA : Int) (initialProduct : BitVec g.bits) :
        SailM Unit := do
  let out ← loop g.lanes a b initialA initialProduct seed
  V_set d.val w (Sail.BitVec.castWidth out.2.2)

private theorem write_run {w : Nat} (g : Shape w) (d : Fin 32) (a : BitVec w) (b : Int) (seed :
    BitVec w)
    (initialA : Int) (initialProduct : BitVec g.bits) (s : State) :
    write g d a b seed initialA initialProduct s = V_set d.val w (g.packed (product g a b)) s := by
  have h := loop_run g a b seed initialA initialProduct s
  cases ran : loop g.lanes a b initialA initialProduct seed s with
  | error e t =>
    simp only [bind, EStateM.bind, ran] at h
    cases h
  | ok result t =>
    simp only [bind, EStateM.bind, ran, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    obtain ⟨out, state⟩ := h
    subst t
    simp only [write, bind, EStateM.bind, ran, Sail.BitVec.castWidth_eq, out]

private noncomputable def phases {w : Nat} (g : Shape w) (source : Source g) (d n : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth (m := w) <$> V_read n.val w
  let b ← Sail.BitVec.castWidth (m := dataSize source.wide) <$> V_read source.register.val
      (dataSize source.wide)
  let seed ← (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← PreSail.occLabel 4668)
    (Sail.Int.toNatChecked (w : Int))) : SailM (BitVec w))
  let initialA ← undefined_int_at (← PreSail.occLabel 4669) ()
  let initialProduct ← (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← PreSail.occLabel 4670)
    (Sail.Int.toNatChecked (g.bits : Int))) : SailM (BitVec g.bits))
  let selected ← (Sail.BitVec.castWidth <$> Elem_read b (source.index : Int) g.bits : SailM
      (BitVec g.bits))
  write g d a selected.toNat seed initialA initialProduct

private theorem phases_eq {w : Nat} (g : Shape w) (source : Source g) (d n : Fin 32) :
    model g source d n = phases g source d n := rfl

theorem model_run {w : Nat} (g : Shape w) (source : Source g) (d n : Fin 32) :
    VectorResult.ResultEquation (model g source d n) [4668, 4669, 4670] d (value g source n) := by
  intro s
  rw [phases_eq]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  have indexedRead (t : State) := readV_run source.register (dataSize source.wide) (dataSize_legal
      source.wide) t
  have selected (r : Regs) (t : State) :=
    element_run (readV source.register (dataSize source.wide) r) source.index g.bits source.within t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, read, indexedRead, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
          pure, EStateM.pure,
      Sail.BitVec.castWidth_eq, selected, write_run, value, sourceValue, BtiStep.bumpsState,
      List.foldl_cons, List.foldl_nil] <;> rfl


end IndexedMultiply

namespace IndexedMultiplyLong
set_option autoImplicit false
set_option maxRecDepth 1024

abbrev Source (l : Layout false) := IndexedMultiplyAccumulate.Source (Shape.vector l)

def product (l : Layout false) (unsigned : Bool) (arg : BitVec 64) (scalar : Int) (i : Nat) :
    BitVec (2 * l.bits) :=
  lowBits (2 * l.bits) (MultiplyLongVector.operand l unsigned arg i * scalar)

def lane (l : Layout false) (mode : Option Bool) (unsigned : Bool) (arg : BitVec 64)
    (scalar : Int) (acc : BitVec 128) (i : Nat) : BitVec (2 * l.bits) :=
  let p := product l unsigned arg scalar i
  match mode with
  | none => p
  | some sub => MultiplyLongAccumulateVector.accumulate sub (element acc i (2 * l.bits)) p

def result (l : Layout false) (mode : Option Bool) (unsigned : Bool) (a : BitVec 64)
    (b : Int) (c : BitVec 128) : BitVec 128 :=
  (List.range' 0 l.lanes).foldl (fun out i => insert out i (2 * l.bits) (lane l mode unsigned a b
      c i)) 0

def sites (mode : Option Bool) : Nat × Nat × Nat :=
  match mode with
  | none => (4855, 4856, 4857)
  | some _ => (4835, 4836, 4837)

def value (l : Layout false) (source : Source l) (mode : Option Bool) (unsigned high : Bool)
    (d n : Fin 32) (r : Regs) : BitVec 128 :=
  let scalar := extendedLane unsigned (element (readV source.register (dataSize source.wide) r)
    source.index l.bits)
  let c := match mode with | none => 0 | some _ => readV d 128 r
  result l mode unsigned (Parts.read high n r) scalar c

noncomputable def model (l : Layout false) (source : Source l) (mode : Option Bool)
    (unsigned high : Bool) (d n : Fin 32) : SailM Unit :=
  match mode with
  | none =>
    execute_aarch64_instrs_vector_arithmetic_binary_element_mul_long d.val 64 l.lanes l.bits
      (dataSize source.wide) source.index source.register.val n.val high.toNat unsigned
  | some sub =>
    execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long d.val 64 l.lanes l.bits
      (dataSize source.wide) source.index source.register.val n.val high.toNat sub unsigned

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
    laneBody mode unsigned a b c i carry s = .ok (.yield (laneStep l mode unsigned a b c carry i))
        s := by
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
        Bool.false_eq_true, ↓reduceIte, readC, laneStep, lane,
            MultiplyLongAccumulateVector.accumulate,
        MultiplyLongVector.operand, EStateM.pure] at write ⊢ <;>
      rw [write]

private noncomputable def loop (l : Layout false) (mode : Option Bool) (unsigned : Bool)
    (a : BitVec 64) (b : Int) (c : BitVec 128) (start : Carry l.bits 64) : SailM (Carry l.bits 64)
        :=
  EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) start (laneBody mode unsigned a b
      c)) pure

private theorem loop_run (l : Layout false) (mode : Option Bool) (unsigned : Bool) (a : BitVec 64)
    (b : Int) (c : BitVec 128) (start : Carry l.bits 64) (s : State) :
    (do let out ← loop l mode unsigned a b c start; pure out.2.2 : SailM (BitVec 128)) s =
      .ok (result l mode unsigned a b c) s := by
  have positive : 0 < 2 * l.bits := by have := l.width_pos; omega
  simp only [loop, bind, EStateM.bind, v10RangeFoldRunN _ _ _ (laneBody_run l mode unsigned a b c),
    pure, EStateM.pure]
  rw [fold_project (List.range' 0 l.lanes) (fun v : Carry l.bits 64 => v.2.2)
    (laneStep l mode unsigned a b c) (fun out i => insert out i (2 * l.bits) (lane l mode unsigned
        a b c i))
    (by intros; rfl)]
  simp only [result, insert_aligned _ _ _ positive]
  exact congrArg (fun bits => EStateM.Result.ok bits s)
    (fold_seed (lane l mode unsigned a b c) positive (covers l) start.2.2 0)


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
  let seed ← Sail.BitVec.castWidth (m := 128) <$> undefined_bitvector_at (← PreSail.occLabel
      (sites mode).1) 128
  let prior ← undefined_int_at (← PreSail.occLabel (sites mode).2.1) ()
  let priorProduct ← Sail.BitVec.castWidth (m := 2 * l.bits) <$>
    undefined_bitvector_at (← PreSail.occLabel (sites mode).2.2) (Sail.Int.toNatChecked (2 *
        (l.bits : Int)))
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
    have readM (state : State) := readV_run source.register (dataSize source.wide) (dataSize_legal
        source.wide) state
    have readIndex (state : State) := element_run
      (readV source.register (dataSize source.wide) t.regs) source.index l.bits source.within state
    cases mode <;>
      simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
          EStateM.map,
        Parts.read_run high n, readM, readD, readIndex, Sail.BitVec.castWidth_eq, extendedLane_run
            l.width_pos,
        occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt,
        get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, BtiStep.bumpsState,
        List.foldl, value, sites] <;>
      apply write_loop

end IndexedMultiplyLong

def draws (mode : Option Bool) : List Nat :=
  [(IndexedMultiplyLong.sites mode).1, (IndexedMultiplyLong.sites mode).2.1,
   (IndexedMultiplyLong.sites mode).2.2]

def mulEltProg (size : BitVec 2) (q h l m : BitVec 1) (rm : BitVec 4) (d n : Fin 32) : Prog :=
  match IndexedMultiplyAccumulate.select (q == 1#1) size h l m rm with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => VectorResult.prog [4668, 4669, 4670] d (IndexedMultiply.value (.vector c.layout)
      c.source n)

def mlaEltProg (sub : Bool) (size : BitVec 2) (q h l m : BitVec 1) (rm : BitVec 4) (d n : Fin 32)
    : Prog :=
  match IndexedMultiplyAccumulate.select (q == 1#1) size h l m rm with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => VectorResult.prog [4651, 4652, 4653] d (IndexedMultiplyAccumulate.value (.vector
      c.layout) c.source sub d n)

def mlongEltProg (mode : Option Bool) (uns : Bool) (size : BitVec 2) (q h l m : BitVec 1)
    (rm : BitVec 4) (d n : Fin 32) : Prog :=
  match IndexedMultiplyAccumulate.select false size h l m rm with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => VectorResult.prog (draws mode) d
      (IndexedMultiplyLong.value c.layout c.source mode uns (q == 1#1) d n)

noncomputable def mulEltModelFor (size : BitVec 2) (q h l m : BitVec 1) (rm : BitVec 4)
    (d n : Fin 32) : SailM Unit :=
  match IndexedMultiplyAccumulate.select (q == 1#1) size h l m rm with
  | none => sailThrow (.Error_Undefined ())
  | some c => IndexedMultiply.model (.vector c.layout) c.source d n

noncomputable def mlaEltModelFor (sub : Bool) (size : BitVec 2) (q h l m : BitVec 1)
    (rm : BitVec 4) (d n : Fin 32) : SailM Unit :=
  match IndexedMultiplyAccumulate.select (q == 1#1) size h l m rm with
  | none => sailThrow (.Error_Undefined ())
  | some c => IndexedMultiplyAccumulate.model (.vector c.layout) c.source sub d n

noncomputable def mlongEltModelFor (mode : Option Bool) (uns : Bool) (size : BitVec 2)
    (q h l m : BitVec 1) (rm : BitVec 4) (d n : Fin 32) : SailM Unit :=
  match IndexedMultiplyAccumulate.select false size h l m rm with
  | none => sailThrow (.Error_Undefined ())
  | some c => IndexedMultiplyLong.model c.layout c.source mode uns (q == 1#1) d n

theorem mulEltModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (pre : List Nat) (size : BitVec 2) (q h l m : BitVec 1) (rm : BitVec 4) (d n : Fin 32) :
    mulEltModelFor size q h l m rm d n
      (BtiStep.bumpsState pre { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (mulEltProg size q h l m rm d n).run
      (BtiStep.bumpsState pre { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hs : IndexedMultiplyAccumulate.select (q == 1#1) size h l m rm with
  | none => simp only [mulEltModelFor, mulEltProg, hs]; rfl
  | some c =>
    simp only [mulEltModelFor, mulEltProg, hs]
    exact hVR.result_run (dataSize_legal (q == 1#1))
      (IndexedMultiply.model_run (.vector c.layout) c.source d n) _
      (hRdy.preparedConfig ready form.seeIndex pre)

theorem mlaEltModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (pre : List Nat) (sub : Bool) (size : BitVec 2) (q h l m : BitVec 1) (rm : BitVec 4)
    (d n : Fin 32) :
    mlaEltModelFor sub size q h l m rm d n
      (BtiStep.bumpsState pre { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (mlaEltProg sub size q h l m rm d n).run
      (BtiStep.bumpsState pre { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hs : IndexedMultiplyAccumulate.select (q == 1#1) size h l m rm with
  | none => simp only [mlaEltModelFor, mlaEltProg, hs]; rfl
  | some c =>
    simp only [mlaEltModelFor, mlaEltProg, hs]
    exact hVR.result_run (dataSize_legal (q == 1#1))
      (IndexedMultiplyAccumulate.model_run (.vector c.layout) c.source sub d n) _
      (hRdy.preparedConfig ready form.seeIndex pre)

theorem mlongEltModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (pre : List Nat) (mode : Option Bool) (uns : Bool) (size : BitVec 2)
    (q h l m : BitVec 1) (rm : BitVec 4) (d n : Fin 32) :
    mlongEltModelFor mode uns size q h l m rm d n
      (BtiStep.bumpsState pre { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (mlongEltProg mode uns size q h l m rm d n).run
      (BtiStep.bumpsState pre { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hs : IndexedMultiplyAccumulate.select false size h l m rm with
  | none => simp only [mlongEltModelFor, mlongEltProg, hs]; rfl
  | some c =>
    simp only [mlongEltModelFor, mlongEltProg, hs]
    exact hVR.result_run (dataSize_legal true)
      (IndexedMultiplyLong.model_run c.layout c.source mode uns (q == 1#1) d n) _
      (hRdy.preparedConfig ready form.seeIndex pre)

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulEltKernel
