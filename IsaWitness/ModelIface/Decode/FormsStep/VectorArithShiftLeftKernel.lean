/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# `FormsStep` kernel for `VectorArithmetic` SHL/SLI/SRI/SHRN/RSHRN/SSHLL/USHLL (10 forms; D937 /
    D969)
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
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeftKernel

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem widths (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

theorem immh_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  have upper : x.toNat < 16 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨
      x.toNat = 4 ∨ x.toNat = 5 ∨ x.toNat = 6 ∨ x.toNat = 7 ∨
      x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 11 ∨
      x.toNat = 12 ∨ x.toNat = 13 ∨ x.toNat = 14 ∨ x.toNat = 15 := by omega
  rcases vals with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    · have hx : x = BitVec.ofNat 4 x.toNat := by simp
      rw [hx, h]; decide

theorem width1 : _shl_int_general 8 (HighestSetBit (1#4)) = 8 := by decide +kernel
theorem width2 : _shl_int_general 8 (HighestSetBit (2#4)) = 16 := by decide +kernel
theorem width3 : _shl_int_general 8 (HighestSetBit (3#4)) = 16 := by decide +kernel
theorem width4 : _shl_int_general 8 (HighestSetBit (4#4)) = 32 := by decide +kernel
theorem width5 : _shl_int_general 8 (HighestSetBit (5#4)) = 32 := by decide +kernel
theorem width6 : _shl_int_general 8 (HighestSetBit (6#4)) = 32 := by decide +kernel
theorem width7 : _shl_int_general 8 (HighestSetBit (7#4)) = 32 := by decide +kernel
theorem width8 : _shl_int_general 8 (HighestSetBit (8#4)) = 64 := by decide +kernel
theorem width9 : _shl_int_general 8 (HighestSetBit (9#4)) = 64 := by decide +kernel
theorem width10 : _shl_int_general 8 (HighestSetBit (10#4)) = 64 := by decide +kernel
theorem width11 : _shl_int_general 8 (HighestSetBit (11#4)) = 64 := by decide +kernel
theorem width12 : _shl_int_general 8 (HighestSetBit (12#4)) = 64 := by decide +kernel
theorem width13 : _shl_int_general 8 (HighestSetBit (13#4)) = 64 := by decide +kernel
theorem width14 : _shl_int_general 8 (HighestSetBit (14#4)) = 64 := by decide +kernel
theorem width15 : _shl_int_general 8 (HighestSetBit (15#4)) = 64 := by decide +kernel

namespace ShiftLeft

def lane {wide : Bool} (l : Layout wide) (shift : Int)
    (operand : BitVec (dataSize wide)) (i : Nat) : BitVec l.bits :=
  element operand i l.bits <<< shift

def value {wide : Bool} (l : Layout wide) (shift : Int) (n : Fin 32) (r : Regs) :
    BitVec (dataSize wide) := packed l (lane l shift (readV n (dataSize wide) r))

noncomputable def model {wide : Bool} (l : Layout wide) (shift : Int) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_shift_left_sisd d.val (dataSize wide) l.lanes l.bits n.val shift


private noncomputable def body {w : Nat} (datasize esize : Nat) (shift : Int)
    (operand : BitVec datasize) (e : Int)
    (result : BitVec w) : SailM (ForInStep (BitVec w)) := do
  let next ← do
    ArmFull.assert ((esize : Int) ≥b 0) "sail-inputs/15-instrs64.sail:44325.38-44325.39"
    ArmFull.assert (((e *i esize) ≤b (((e *i esize) +i esize) -i 1)) || ((! ((e ≥b 0) && (((e +i
        1) *i esize) ≤b (datasize : Int)))) || (! ((((((datasize : Int) == 8) || ((datasize : Int)
        == 16)) || ((datasize : Int) == 32)) || ((datasize : Int) == 64)) || ((datasize : Int) ==
        128))))) "sail-inputs/15-instrs64.sail:44326.179-44326.180"
    let w__0 ← (( do
      ((Sail.BitVec.castWidth ) <$> (Elem_read operand e (esize))) ) :
      SailM (BitVec (esize)) )
    (Elem_set result e (esize)
      (Sail.BitVec.castWidth (w__0 <<< shift)))
  pure (.yield next)

private theorem body_run {wide : Bool} (l : Layout wide) (shift : Int)
    (operand : BitVec (dataSize wide)) (i : Nat) (hi : i < l.lanes)
    (result : BitVec (dataSize wide)) (s : State) :
    body (dataSize wide) l.bits shift operand i result s =
      .ok (.yield (insert result i l.bits (lane l shift operand i))) s := by
  have inside := l.srcBound i hi
  have nonneg : ((l.bits : Int) ≥b 0) = true := by simp
  have ordered : (((i : Int) * (l.bits : Int)) ≤b
      (((i : Int) * (l.bits : Int)) + (l.bits : Int) - 1)) = true := by
    have := l.width_pos
    simp <;> omega
  have read := element_run operand i l.bits inside s
  have write := insert_run result i l.bits (lane l shift operand i) inside s
  simp only [body, ArmFull.assert, PreSail.assert, nonneg, ordered, Bool.true_or,
    Bool.true_eq, ↓reduceIte, bind, EStateM.bind, Functor.map, EStateM.map,
    read, Sail.BitVec.castWidth_eq, pure, EStateM.pure]
  rw [show element operand i l.bits <<< shift = lane l shift operand i from rfl, write]

private noncomputable def loop (datasize esize : Nat) (elements shift : Int)
    (operand result : BitVec datasize) : SailM (BitVec datasize) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := result
      for e in [loop_e_lower:loop_e_upper:1]i do
        let result := loop_vars
        loop_vars ← do
          ArmFull.assert ((esize : Int) ≥b 0) "sail-inputs/15-instrs64.sail:44325.38-44325.39"
          ArmFull.assert (((e *i esize) ≤b (((e *i esize) +i esize) -i 1)) || ((! ((e ≥b 0) &&
              (((e +i 1) *i esize) ≤b (datasize : Int)))) || (! ((((((datasize : Int) == 8) ||
              ((datasize : Int) == 16)) || ((datasize : Int) == 32)) || ((datasize : Int) == 64))
              || ((datasize : Int) == 128))))) "sail-inputs/15-instrs64.sail:44326.179-44326.180"
          let w__0 ← (( do
            ((Sail.BitVec.castWidth ) <$> (Elem_read operand e (esize))) ) :
            SailM (BitVec (esize)) )
          (Elem_set result e (esize)
            (Sail.BitVec.castWidth (w__0 <<< shift)))
      (pure loop_vars)) ) : SailM (BitVec (datasize)) )

private theorem loop_run {wide : Bool} (l : Layout wide) (shift : Int)
    (operand result : BitVec (dataSize wide)) (s : State) :
    loop (dataSize wide) l.bits l.lanes shift operand result s =
      .ok (packed l (lane l shift operand)) s := by
  change EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) result
    (body (dataSize wide) l.bits shift operand)) (fun v => pure v) s = _
  simp only [EStateM.bind, v10RangeFoldRunN _ _ _ (body_run l shift operand), EStateM.pure,
    pure]
  exact congrArg (fun v => EStateM.Result.ok v s) (shape_fold_packed (.vector l) _ result)


private noncomputable def phases {wide : Bool} (l : Layout wide) (shift : Int) (d n : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let input ← Sail.BitVec.castWidth (m := dataSize wide) <$> V_read n.val (dataSize wide)
  let seed ← Sail.BitVec.castWidth (m := dataSize wide) <$>
    undefined_bitvector_at (← PreSail.occLabel 4799) (dataSize wide)
  let result ← loop (dataSize wide) l.bits l.lanes shift input seed
  V_set d.val (dataSize wide) (Sail.BitVec.castWidth result)

theorem model_run {wide : Bool} (l : Layout wide) (shift : Int) (d n : Fin 32) :
    VectorResult.ResultEquation (model l shift d n) [4799] d (value l shift n) := by
  intro s
  have same : model l shift d n = phases l shift d n := by cases wide <;> rfl
  rw [same]
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, h]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, h, Functor.map,
      EStateM.map, readV_run n (dataSize wide) (dataSize_legal wide), occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq, loop_run,
      value, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl

end ShiftLeft

namespace ShiftLeftScalar

def lane {w : Nat} (l : Shape w) (shift : Int)
    (operand : BitVec w) (i : Nat) : BitVec l.bits :=
  element operand i l.bits <<< shift

def value {w : Nat} (l : Shape w) (shift : Int) (n : Fin 32) (r : Regs) :
    BitVec w := l.packed (lane l shift (readV n w r))

noncomputable def model {w : Nat} (l : Shape w) (shift : Int) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_shift_left_sisd d.val w l.lanes l.bits n.val shift


private noncomputable def body {w : Nat} (datasize esize : Nat) (shift : Int)
    (operand : BitVec datasize) (e : Int)
    (result : BitVec w) : SailM (ForInStep (BitVec w)) := do
  let next ← do
    ArmFull.assert ((esize : Int) ≥b 0) "sail-inputs/15-instrs64.sail:44325.38-44325.39"
    ArmFull.assert (((e *i esize) ≤b (((e *i esize) +i esize) -i 1)) || ((! ((e ≥b 0) && (((e +i
        1) *i esize) ≤b (datasize : Int)))) || (! ((((((datasize : Int) == 8) || ((datasize : Int)
        == 16)) || ((datasize : Int) == 32)) || ((datasize : Int) == 64)) || ((datasize : Int) ==
        128))))) "sail-inputs/15-instrs64.sail:44326.179-44326.180"
    let w__0 ← (( do
      ((Sail.BitVec.castWidth ) <$> (Elem_read operand e (esize))) ) :
      SailM (BitVec (esize)) )
    (Elem_set result e (esize)
      (Sail.BitVec.castWidth (w__0 <<< shift)))
  pure (.yield next)

private theorem body_run {w : Nat} (l : Shape w) (shift : Int)
    (operand : BitVec w) (i : Nat) (hi : i < l.lanes)
    (result : BitVec w) (s : State) :
    body w l.bits shift operand i result s =
      .ok (.yield (insert result i l.bits (lane l shift operand i))) s := by
  have inside := l.inBounds i hi
  have nonneg : ((l.bits : Int) ≥b 0) = true := by simp
  have ordered : (((i : Int) * (l.bits : Int)) ≤b
      (((i : Int) * (l.bits : Int)) + (l.bits : Int) - 1)) = true := by
    have := l.width_pos
    simp <;> omega
  have read := element_run operand i l.bits inside s
  have write := insert_run result i l.bits (lane l shift operand i) inside s
  simp only [body, ArmFull.assert, PreSail.assert, nonneg, ordered, Bool.true_or,
    Bool.true_eq, ↓reduceIte, bind, EStateM.bind, Functor.map, EStateM.map,
    read, Sail.BitVec.castWidth_eq, pure, EStateM.pure]
  rw [show element operand i l.bits <<< shift = lane l shift operand i from rfl, write]

private noncomputable def loop (datasize esize : Nat) (elements shift : Int)
    (operand result : BitVec datasize) : SailM (BitVec datasize) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := result
      for e in [loop_e_lower:loop_e_upper:1]i do
        let result := loop_vars
        loop_vars ← do
          ArmFull.assert ((esize : Int) ≥b 0) "sail-inputs/15-instrs64.sail:44325.38-44325.39"
          ArmFull.assert (((e *i esize) ≤b (((e *i esize) +i esize) -i 1)) || ((! ((e ≥b 0) &&
              (((e +i 1) *i esize) ≤b (datasize : Int)))) || (! ((((((datasize : Int) == 8) ||
              ((datasize : Int) == 16)) || ((datasize : Int) == 32)) || ((datasize : Int) == 64))
              || ((datasize : Int) == 128))))) "sail-inputs/15-instrs64.sail:44326.179-44326.180"
          let w__0 ← (( do
            ((Sail.BitVec.castWidth ) <$> (Elem_read operand e (esize))) ) :
            SailM (BitVec (esize)) )
          (Elem_set result e (esize)
            (Sail.BitVec.castWidth (w__0 <<< shift)))
      (pure loop_vars)) ) : SailM (BitVec (datasize)) )

private theorem loop_run {w : Nat} (l : Shape w) (shift : Int)
    (operand result : BitVec w) (s : State) :
    loop w l.bits l.lanes shift operand result s =
      .ok (l.packed (lane l shift operand)) s := by
  change EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) result
    (body w l.bits shift operand)) (fun v => pure v) s = _
  simp only [EStateM.bind, v10RangeFoldRunN _ _ _ (body_run l shift operand), EStateM.pure,
    pure, shape_fold_packed l]


private noncomputable def phases (esize : Nat) (elements : Int) (shift : Int) (d n : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let input ← Sail.BitVec.castWidth (m := 64) <$> V_read n.val 64
  let seed ← Sail.BitVec.castWidth (m := 64) <$>
    undefined_bitvector_at (← PreSail.occLabel 4799) 64
  let result ← loop 64 esize elements shift input seed
  V_set d.val 64 (Sail.BitVec.castWidth result)

set_option maxHeartbeats 800000 in
private theorem scalar_phases (esize : Nat) (elements shift : Int) (d n : Fin 32) :
    execute_aarch64_instrs_vector_shift_left_sisd d.val 64 elements esize n.val shift =
      phases esize elements shift d n := rfl

set_option maxHeartbeats 800000 in
theorem model_run (shift : Int) (d n : Fin 32) :
    VectorResult.ResultEquation (model .scalar shift d n) [4799] d (value .scalar shift n) := by
  intro s
  have same : model .scalar shift d n = phases 64 1 shift d n :=
    scalar_phases 64 1 shift d n
  have loopScalar (operand seed : BitVec 64) (t : State) :
      loop 64 64 1 shift operand seed t =
        .ok (Shape.scalar.packed (lane .scalar shift operand)) t :=
    loop_run .scalar shift operand seed t
  rw [same]
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, h]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, h, Functor.map,
      EStateM.map, readV_run n 64 (Shape.legal .scalar), occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq, loopScalar,
      value, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl

end ShiftLeftScalar

namespace ShiftInsert

def seedSite (right : Bool) : Nat := if right then 4978 else 4806
def laneSite (right : Bool) : Nat := if right then 4979 else 4807

def shiftBits {w : Nat} (right : Bool) (x : BitVec w) (shift : Int) : BitVec w :=
  if right then x >>> shift else x <<< shift

def mask (esize : Nat) (right : Bool) (shift : Int) : BitVec esize :=
  shiftBits right (Ones (n := esize)) shift

def lane {w : Nat} (g : Shape w) (right : Bool) (shift : Int)
    (operand dst : BitVec w) (i : Nat) : BitVec g.bits :=
  element dst i g.bits &&& ~~~(mask g.bits right shift) |||
    shiftBits right (element operand i g.bits) shift

def value {w : Nat} (g : Shape w) (right : Bool) (shift : Int)
    (d n : Fin 32) (r : Regs) : BitVec w :=
  g.packed (lane g right shift (readV n w r) (readV d w r))

noncomputable def model {w : Nat} (g : Shape w) (right : Bool) (shift : Int) (d n : Fin 32) :
    SailM Unit :=
  if right then execute_aarch64_instrs_vector_shift_right_insert_sisd d.val w g.lanes g.bits n.val
      shift
  else execute_aarch64_instrs_vector_shift_left_insert_sisd d.val w g.lanes g.bits n.val shift


private def location (right : Bool) (index : Nat) : String :=
  match index with
  | 0 => if right then "sail-inputs/15-instrs64.sail:49719.56-49719.57" else
      "sail-inputs/15-instrs64.sail:44507.56-44507.57"
  | 1 => if right then "sail-inputs/15-instrs64.sail:49723.34-49723.35" else
      "sail-inputs/15-instrs64.sail:44511.34-44511.35"
  | 2 => if right then "sail-inputs/15-instrs64.sail:49727.198-49727.199" else
      "sail-inputs/15-instrs64.sail:44515.198-44515.199"
  | _ => ""

private abbrev Carry (esize w : Nat) := BitVec w × BitVec esize

private noncomputable def body (datasize esize : Nat) (right : Bool) (shift : Int)
    (operand operand2 : BitVec datasize) (mask : BitVec esize) (e : Int) (acc : Carry esize
        datasize) :
    SailM (ForInStep (Carry esize datasize)) := do
  let (result, shifted) := acc
  let next ← do
    ArmFull.assert (((e *i esize) ≤b (((e *i esize) +i esize) -i 1)) || ((! ((e ≥b 0) && (((e +i
        1) *i esize) ≤b datasize))) || ((! (esize ≥b 0)) || (! (((((datasize == 8) || (datasize ==
        16)) || (datasize == 32)) || (datasize == 64)) || (datasize == 128)))))) (location right 2)
    let w__0 ← (( do
      ((Sail.BitVec.castWidth ) <$> (Elem_read operand e (esize))) ) :
      SailM (BitVec (esize)) )
    let shifted := ((shiftBits right w__0 shift) : (BitVec (esize)))
    let w__1 ← (( do
      ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e (esize))) )
      : SailM (BitVec (esize)) )
    let w__2 ← (( do
      (Elem_set result e (esize)
        (Sail.BitVec.castWidth ((w__1 &&& (Complement.complement mask)) ||| shifted))) ) :
      SailM (BitVec (datasize)) )
    let result := (w__2 : (BitVec (datasize)))
    (pure ((result, shifted)))
  pure (.yield next)

private def step {w : Nat} (g : Shape w) (right : Bool) (shift : Int) (a b : BitVec w)
    (acc : Carry g.bits w) (i : Nat) : Carry g.bits w :=
  (insert acc.1 i g.bits (lane g right shift a b i),
    shiftBits right (element a i g.bits) shift)

private theorem body_run {w : Nat} (g : Shape w) (right : Bool) (shift : Int) (a b : BitVec w)
    (i : Nat) (hi : i < g.lanes) (acc : Carry g.bits w) (s : State) :
    body w g.bits right shift a b (mask g.bits right shift) i acc s =
      .ok (.yield (step g right shift a b acc i)) s := by
  have bounds := g.inBounds i hi
  have ordered : (((i : Int) * g.bits) ≤b (((i : Int) * g.bits) + g.bits - 1)) = true := by
    apply decide_eq_true
    have hp := g.width_pos
    omega
  simp only [body, step, lane, mask, bind, EStateM.bind, Functor.map, EStateM.map,
    ordered, Bool.true_or, ArmFull.assert, PreSail.assert, ↓reduceIte,
    element_run a i g.bits bounds, element_run b i g.bits bounds,
    Sail.BitVec.castWidth_eq, insert_run acc.1 i g.bits _ bounds, pure, EStateM.pure] <;> rfl

private noncomputable def loop (datasize esize : Nat) (elements : Int) (right : Bool) (shift : Int)
    (operand operand2 result : BitVec datasize) (mask shifted : BitVec esize) :
    SailM (Carry esize datasize) :=
  (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (result, shifted)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (result, shifted) := loop_vars
        loop_vars ← do
          ArmFull.assert (((e *i esize) ≤b (((e *i esize) +i esize) -i 1)) || ((! ((e ≥b 0) &&
              (((e +i 1) *i esize) ≤b datasize))) || ((! (esize ≥b 0)) || (! (((((datasize == 8)
              || (datasize == 16)) || (datasize == 32)) || (datasize == 64)) || (datasize ==
              128)))))) (location right 2)
          let w__0 ← (( do
            ((Sail.BitVec.castWidth ) <$> (Elem_read operand e (esize))) ) :
            SailM (BitVec (esize)) )
          let shifted := ((shiftBits right w__0 shift) : (BitVec (esize)))
          let w__1 ← (( do
            ((Sail.BitVec.castWidth ) <$> (Elem_read operand2 e (esize))) )
            : SailM (BitVec (esize)) )
          let w__2 ← (( do
            (Elem_set result e (esize)
              (Sail.BitVec.castWidth ((w__1 &&& (Complement.complement mask)) ||| shifted))) ) :
            SailM (BitVec (datasize)) )
          let result := (w__2 : (BitVec (datasize)))
          (pure ((result, shifted)))
      (pure loop_vars)) ) : SailM
    ((BitVec (datasize)) × (BitVec (esize)))
    )

private theorem loop_run {w : Nat} (g : Shape w) (right : Bool) (shift : Int)
    (a b seed : BitVec w) (prev : BitVec g.bits) (s : State) :
    loop w g.bits g.lanes right shift a b seed (mask g.bits right shift) prev s =
      .ok ((List.range' 0 g.lanes).foldl (step g right shift a b) (seed, prev)) s := by
  change EStateM.bind (forIn (m := SailM) (RangeFold.bounds g.lanes) (seed, prev)
    (body w g.bits right shift a b (mask g.bits right shift))) (fun v => pure v) s = _
  simp only [EStateM.bind, v10RangeFoldRunN _ _ _ (body_run g right shift a b), pure, EStateM.pure]

private theorem project {w : Nat} (g : Shape w) (right : Bool) (shift : Int) (a b : BitVec w)
    (seed : Carry g.bits w) :
    ((List.range' 0 g.lanes).foldl (step g right shift a b) seed).1 =
      g.packed (lane g right shift a b) := by
  rw [fold_project _ Prod.fst (step g right shift a b)
    (fun acc i => insert acc i g.bits (lane g right shift a b i)) (fun _ _ => rfl)]
  exact shape_fold_packed g _ _


private noncomputable def phases {w : Nat} (g : Shape w) (right : Bool) (shift : Int) (dst src :
    Fin 32) :
    SailM Unit := do
  let datasize := w
  let esize := g.bits
  let d := dst.val
  let n := src.val
  (CheckFPAdvSIMDEnabled64 ())
  ArmFull.assert (((((datasize == 8) || (datasize == 16)) || (datasize == 32)) || (datasize ==
      64)) || (datasize == 128)) (location right 0)
  let operand ← (( do ((Sail.BitVec.castWidth ) <$> (V_read n (datasize)))
    ) : SailM (BitVec (datasize)) )
  let operand2 ← (( do
    ((Sail.BitVec.castWidth ) <$> (V_read d (datasize))) ) : SailM
    (BitVec (datasize)) )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← PreSail.occLabel (seedSite right))
      (datasize))) ) : SailM
    (BitVec (datasize)) )
  ArmFull.assert (esize ≥b 0) (location right 1)
  let mask := mask esize right shift
  let shifted ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← PreSail.occLabel (laneSite right))
      (esize))) ) : SailM (BitVec (esize)) )
  let (result, _) ← loop w g.bits g.lanes right shift operand operand2 result mask shifted
  V_set d w result

private def legalSailWidth (w : Nat) : Bool :=
  ((((w == 8) || (w == 16)) || (w == 32)) || (w == 64)) ||
    (w == 128)

private theorem legalWidth {w : Nat} (h : Width w) : legalSailWidth w = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem model_run {w : Nat} (g : Shape w) (right : Bool) (shift : Int) (d n : Fin 32) :
    VectorResult.ResultEquation (model g right shift d n) [seedSite right, laneSite right] d
      (value g right shift d n) := by
  intro s
  have exactModel : model g right shift d n = phases g right shift d n := by
    cases right <;>
      simp only [model, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    all_goals cases g
    all_goals try (rename_i wide layout; cases layout <;> (try cases wide))
    all_goals
      simp (config := {decide := true}) only [phases, loop,
          execute_aarch64_instrs_vector_shift_left_insert_sisd,
          execute_aarch64_instrs_vector_shift_right_insert_sisd, shiftBits,
        location, seedSite, laneSite, Shape.bits, Shape.lanes, Layout.bits, Layout.lanes,
        Layout.pairs, dataSize, mask, Sail.BitVec.castWidth_eq, Bool.false_eq_true, Bool.true_eq,
            ↓reduceIte] <;> rfl
  rw [exactModel]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  have dat := legalWidth g.legal
  unfold legalSailWidth at dat
  have sz : (g.bits ≥b (0 : Nat)) = true := by simp
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      dat, sz, ArmFull.assert, PreSail.assert, ↓reduceIte, Functor.map, EStateM.map, read,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      loop_run, project, value, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl

end ShiftInsert


namespace RightNarrow

abbrev Shift := {amount : Int // 0 < amount}

def shiftValue (value : Int) (shift : Shift) (rounding : Bool) : Int :=
  let biased := if rounding then value + Int.shiftl 1 (Sail.Int.toNatChecked (shift.val - 1)) else
      value
  Int.shiftr biased (Sail.Int.toNatChecked shift.val)

def elementValue (l : Layout false) (shift : Shift) (rounding : Bool) (operand : BitVec 128) (i :
    Nat) :
    Int := shiftValue ((element operand i (2 * l.bits)).toNat : Int) shift rounding

def laneValue (l : Layout false) (shift : Shift) (rounding : Bool) (operand : BitVec 128) (i :
    Nat) :
    BitVec (l.bits) :=
  let elt := elementValue l shift rounding operand i
  lowBits l.bits elt

def packedResult (l : Layout false) (shift : Shift) (rounding : Bool) (operand : BitVec 128) :
    BitVec 64 :=
  (List.range' 0 l.lanes).foldl
    (fun r i => insert r i (l.bits) (laneValue l shift rounding operand i)) 0

def valueWithRounding (l : Layout false) (shift : Shift) (rounding : Bool) (high : Bool) (d n :
    Fin 32) (r : Regs) :
    BitVec (dataSize high) := (Parts.write high d (packedResult l shift rounding (readV n 128 r)) r)

noncomputable def modelWithRounding (l : Layout false) (shift : Shift) (rounding : Bool) (high :
    Bool) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_shift_right_narrow_logical d.val 64 l.lanes l.bits n.val
      high.toNat rounding shift.val

/-- Preserve the unrounded SHRN entry points. -/
abbrev value (l : Layout false) (shift : Shift) := valueWithRounding l shift false

noncomputable abbrev model (l : Layout false) (shift : Shift) := modelWithRounding l shift false

end RightNarrow


private theorem doubleCovers (l : Layout false) : l.lanes * (2 * l.bits) = 128 := by
  have covers : l.lanes * l.bits = 64 := l.covers
  rw [Nat.mul_left_comm, covers]

private theorem doubleBound (l : Layout false) (i : Nat) (hi : i < l.lanes) :
    (i + 1) * (2 * l.bits) ≤ 128 := by
  rw [← doubleCovers l]
  exact Nat.mul_le_mul_right _ hi

namespace RightNarrow

private theorem shift_run (value : Int) (shift : Shift) (rounding : Bool) (s : State) :
    RShr value shift.val rounding s = .ok (shiftValue value shift rounding) s := by
  have pos : (shift.val >b 0) = true := decide_eq_true shift.property
  cases rounding <;>
    simp only [shiftValue, RShr, pos, ArmFull.assert, PreSail.assert, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] <;> rfl

private noncomputable def body (esize : Nat) (shift : Shift) (rounding : Bool) (operand : BitVec
    128)
    (i : Int) (acc : Int × BitVec 64) :
    SailM (ForInStep (Int × BitVec 64)) := do
  let (_, result) := acc
  let w__0 ← (( do
    ((Sail.BitVec.castWidth ) <$> (Elem_read operand i
      (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
  let w__1 ← (( do (RShr (BitVec.toNat w__0) shift.val rounding) ) : SailM Int )
  let element : Int := (w__1 : Int)
  let w__2 ← (( do
    (Elem_set result i esize
      (Sail.BitVec.castWidth (integer_subrange element (esize -i 1) 0))) ) : SailM
    (BitVec 64) )
  let result := (w__2 : (BitVec 64))
  pure (.yield (element, result))

private def step (l : Layout false) (shift : Shift) (rounding : Bool) (operand : BitVec 128) (i :
    Nat)
    (acc : Int × BitVec 64) : Int × BitVec 64 :=
  (elementValue l shift rounding operand i, insert acc.2 i (l.bits) (laneValue l shift rounding
      operand i))

private theorem body_run (l : Layout false) (shift : Shift) (rounding : Bool) (operand : BitVec
    128) (i : Nat)
    (hi : i < l.lanes) (acc : Int × BitVec 64) (s : State) :
    body l.bits shift rounding operand i acc s = .ok (.yield (step l shift rounding operand i
        acc)) s := by
  have read := element_run operand i (2 * l.bits) (doubleBound l i hi) s
  have write := insert_run acc.2 i (l.bits) (laneValue l shift rounding operand i) (l.srcBound i
      hi) s
  have scale : Sail.Int.toNatChecked (2 * (l.bits : Int)) = 2 * l.bits := by cases l <;> rfl

  have rawRead :
      (((Sail.BitVec.castWidth (m := 2 * l.bits)) <$>
        Elem_read operand (i : Int) (Sail.Int.toNatChecked (2 * (l.bits : Int)))) : SailM _) s =
      .ok (element operand i (2 * l.bits)) s := by
    generalize h : Sail.Int.toNatChecked (2 * (l.bits : Int)) = size
    have eq : size = 2 * l.bits := h.symm.trans scale
    clear h
    subst size
    simp only [Functor.map, EStateM.map, read, Sail.BitVec.castWidth_eq]
  rcases acc with ⟨prior, result⟩
  simp only [body, bind, EStateM.bind, rawRead, Sail.BitVec.castWidth_eq,
    extendedLane_run l.width_pos, pure, EStateM.pure, shift_run]
  have laneEq : (Sail.BitVec.castWidth (integer_subrange (elementValue l shift rounding operand i)
      ((l.bits : Int) - 1) 0) : BitVec (l.bits)) =
      laneValue l shift rounding operand i := by
    simp only [laneValue, elementValue, lowBits, Int.natCast_mul] <;> rfl
  simp only [elementValue] at laneEq
  rw [laneEq, write]
  rfl

private noncomputable def loop (datasize esize : Nat) (elements : Int) (shift : Shift) (rounding :
    Bool)
    (operand : BitVec (2 * datasize))
    (element : Int) (result : BitVec datasize) :
    SailM (Int × BitVec datasize) :=
  (( do
      let loop_e_lower : Nat := 0
      let loop_e_upper : Int := (elements -i 1)
      (do
        let mut loop_vars := (element, result)
        for e in [loop_e_lower:loop_e_upper:1]i do
          let (element, result) := loop_vars
          loop_vars ← do
            let w__0 ← (( do
              ((Sail.BitVec.castWidth ) <$> (Elem_read operand e
                (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
            let w__1 ← (( do (RShr (BitVec.toNat w__0) shift.val rounding) ) : SailM Int )
            let element : Int := (w__1 : Int)
            let w__2 ← (( do
              (Elem_set result e esize
                (Sail.BitVec.castWidth (integer_subrange element (esize -i 1) 0))) ) : SailM
              (BitVec datasize) )
            let result := (w__2 : (BitVec datasize))
            (pure ((element, result)))
        (pure loop_vars)) ) : SailM (Int × (BitVec datasize)) )

private theorem loop_run (l : Layout false) (shift : Shift) (rounding : Bool) (operand : BitVec 128)
    (initial : Int) (seed : BitVec 64) (s : State) :
    (do let (_, v) ← loop 64 l.bits l.lanes shift rounding operand initial seed
        pure v : SailM (BitVec 64)) s = .ok (packedResult l shift rounding operand) s := by
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds l.lanes) (initial, seed) (body l.bits shift rounding
        operand))
    (fun v => pure v)) (fun v => pure v.2) s = _
  simp only [EStateM.bind, v10RangeFoldRunN _ _ _ (body_run l shift rounding operand), pure,
      EStateM.pure]
  rw [fold_project _ Prod.snd _ (fun r i => insert r i (l.bits) (laneValue l shift rounding
      operand i))
    (by intros; rfl)]
  simp only [packedResult, insert_aligned _ _ _ (show 0 < l.bits from by
    have h := l.width_pos; omega)]
  exact congrArg (fun bits => EStateM.Result.ok bits s)
    (fold_seed (laneValue l shift rounding operand) (by have h := l.width_pos; omega)
      (l.covers) seed 0)


private noncomputable def finish (l : Layout false) (shift : Shift) (rounding : Bool) (high :
    Bool) (d : Fin 32)
    (operand : BitVec 128) (initial : Int) (seed : BitVec 64) : SailM Unit := do
  let (_, result) ← loop 64 l.bits l.lanes shift rounding operand initial seed
  Vpart_set d.val high.toNat 64 (Sail.BitVec.castWidth result)

private noncomputable def phases (l : Layout false) (shift : Shift) (rounding : Bool) (high :
    Bool) (d n : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let input ← Sail.BitVec.castWidth (m := 128) <$> (V_read n.val 128)
  let seed ← Sail.BitVec.castWidth (m := 64) <$>
    undefined_bitvector_at (← PreSail.occLabel 4740) 64
  let initial ← undefined_int_at (← PreSail.occLabel 4741) ()
  finish l shift rounding high d input initial seed

private theorem finish_run (l : Layout false) (shift : Shift) (rounding : Bool) (high : Bool) (d :
    Fin 32)
    (operand : BitVec 128) (initial : Int) (seed : BitVec 64) (s : State) :
    finish l shift rounding high d operand initial seed s =
      V_set d.val (dataSize high) (Parts.write high d (packedResult l shift rounding operand)
          s.regs) s := by
  have ran := loop_run l shift rounding operand initial seed s
  simp only [bind, EStateM.bind, pure, EStateM.pure] at ran
  cases hx : loop 64 l.bits l.lanes shift rounding operand initial seed s with
  | error e t => simp [hx] at ran
  | ok v t =>
    rw [hx] at ran
    have hv := (EStateM.Result.ok.inj ran).1
    have same := (EStateM.Result.ok.inj ran).2
    subst t
    simp only [finish, bind, EStateM.bind, hx, Sail.BitVec.castWidth_eq, hv, Parts.write_run]

private theorem phases_eq (l : Layout false) (shift : Shift) (rounding : Bool) (high : Bool) (d n
    : Fin 32) :
    modelWithRounding l shift rounding high d n = phases l shift rounding high d n := by
  rfl

theorem modelWithRounding_run (l : Layout false) (shift : Shift) (rounding : Bool) (high : Bool)
    (d n : Fin 32) :
    VectorResult.ResultEquation (modelWithRounding l shift rounding high d n) [4740, 4741] d
      (valueWithRounding l shift rounding high d n) := by
  intro s
  have scale : Sail.Int.toNatChecked (2 * (l.bits : Int)) = 2 * l.bits := by cases l <;> rfl
  rw [phases_eq]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
      EStateM.map, readV_run n 128 (dataSize_legal true), occLabel_run,
          PreSail.undefined_bitvector_at,
      PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq, scale,
      valueWithRounding, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
    rw [finish_run] <;> rfl



theorem model_run (l : Layout false) (shift : Shift) (high : Bool) (d n : Fin 32) :
    VectorResult.ResultEquation (model l shift high d n) [4740, 4741] d (value l shift high d n) :=
  modelWithRounding_run l shift false high d n

end RightNarrow


def immhLayout (immh : BitVec 4) : (wide : Bool) → Option (Layout wide)
  | true =>
    if immh == 0#4 then none
    else if immh.getLsbD 3 then some .doubleword
    else if immh.getLsbD 2 then some (.word true)
    else if immh.getLsbD 1 then some (.half true)
    else some (.byte true)
  | false =>
    if immh == 0#4 then none
    else if immh.getLsbD 3 then none
    else if immh.getLsbD 2 then some (.word false)
    else if immh.getLsbD 1 then some (.half false)
    else some (.byte false)

def immhNarrowLayout (immh : BitVec 4) : Option (Layout false) :=
  if immh == 0#4 then none
  else if immh.getLsbD 3 then none
  else if immh.getLsbD 2 then some (.word false)
  else if immh.getLsbD 1 then some (.half false)
  else some (.byte false)

def leftAmount (immh : BitVec 4) (immb : BitVec 3) : Int :=
  ((BitVec.append immh immb).toNat : Int) - (_shl_int_general 8 (HighestSetBit immh))

def rightAmount (immh : BitVec 4) (immb : BitVec 3) : Int :=
  (2 * (_shl_int_general 8 (HighestSetBit immh))) - ((BitVec.append immh immb).toNat : Int)

def laneWidth (hi : BitVec 4) : Int :=
  if hi.toNat ≥ 8 then 64 else if hi.toNat ≥ 4 then 32 else if hi.toNat ≥ 2 then 16 else 8

def narrowShift (hi : BitVec 4) (lo : BitVec 3) : RightNarrow.Shift :=
  ⟨2 * laneWidth hi - ((hi +++ lo).toNat : Int), by
    revert hi lo; decide +kernel⟩

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftLeftKernel
