/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# `FormsStep` kernel for `VectorArithmetic` immediate right shifts (D934 / D937)

Proves `shiftRightModel_run` once for all 16 forms (`Srshr`, `Srsra`, `Sshr`, `Ssra`, `Urshr`,
`Ursra`, `Ushr`, `Usra`, scalar + vector), plus the shared guard.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel

/-- Earlier `VectorLogicalImm` guards (`bic_imm`, `movi`, `mvni`, `orr_imm`, SEE 82..85) all force
    bits 22..19 (`immh`) = `0#4`. Any `immh ≠ 0#4` form rejects all four simultaneously. -/
def asimdimmGuards : List Guard := [
  .both (.slice 31 1 0#1) (.both (.slice 19 11 1504#11) (.slice 10 3 5#3)),
  .both (.slice 31 1 0#1) (.both (.slice 19 10 480#10) (.slice 10 2 1#2)),
  .both (.slice 31 1 0#1) (.both (.slice 19 11 1504#11) (.slice 10 2 1#2)),
  .both (.slice 31 1 0#1) (.both (.slice 19 11 480#11) (.slice 10 3 5#3))]

private theorem slice_low4_ne {w : BitVec 32} {k : Nat} {tag : BitVec k}
    (hk : 4 ≤ k) (htag : tag.extractLsb' 0 4 = 0#4) (hne : w.extractLsb' 19 4 ≠ 0#4) :
    (w.extractLsb' 19 k == tag) = false := by
  cases h : (w.extractLsb' 19 k == tag) with
  | false => rfl
  | true =>
    exfalso
    apply hne
    have heq : w.extractLsb' 19 k = tag := beq_iff_eq.mp h
    rw [← htag, ← heq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hik : i < k := by omega
    simp [BitVec.getLsbD_extractLsb', hi, hik]

theorem rejects_asimdimm {word : BitVec 32} (hne : word.extractLsb' 19 4 ≠ 0#4) :
    Rejects word asimdimmGuards := by
  have h1 : (word.extractLsb' 19 11 == 1504#11) = false :=
    slice_low4_ne (by decide) (by decide) hne
  have h2 : (word.extractLsb' 19 10 == 480#10) = false :=
    slice_low4_ne (by decide) (by decide) hne
  have h3 : (word.extractLsb' 19 11 == 480#11) = false :=
    slice_low4_ne (by decide) (by decide) hne
  intro g hg
  simp only [asimdimmGuards, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [Guard.test, h1, h2, h3, Bool.false_and, Bool.and_false]

def laneWidth (hi : BitVec 4) : Int :=
  if hi.toNat < 2 then 8
  else if hi.toNat < 4 then 16
  else if hi.toNat < 8 then 32
  else 64

def shiftAmount (hi : BitVec 4) (lo : BitVec 3) : Int :=
  laneWidth hi * 2 - (hi +++ lo).toNat

def scalarShape (hi : BitVec 4) : Option (Shape 64) :=
  if hi.toNat < 8 then none else some .scalar

def vectorShape (hi : BitVec 4) (q : BitVec 1) : Option (Shape (dataSize (q == 1#1))) :=
  Option.map Shape.vector
    (if hi.toNat < 2 then some (.byte (q == 1#1))
     else if hi.toNat < 4 then some (.half (q == 1#1))
     else if hi.toNat < 8 then some (.word (q == 1#1))
     else Layout.fromEncoding 3#2 (q == 1#1))

def shiftedInt (x : Int) (shift : Int) (round : Bool) : Int :=
  if round then
    Int.shiftr (x + Int.shiftl 1 (Sail.Int.toNatChecked (shift - 1)))
      (Sail.Int.toNatChecked shift)
  else
    Int.shiftr x (Sail.Int.toNatChecked shift)

def shiftRightLane {w : Nat} (l : Shape w) (shift : Int) (round isUnsigned : Bool)
    (a b : BitVec w) (i : Nat) : BitVec l.bits :=
  VectorLanes.element b i l.bits +
    lowBits l.bits
      (shiftedInt (extendedLane isUnsigned (VectorLanes.element a i l.bits)) shift round)

def shiftRightValue {w : Nat} (l : Shape w) (shift : Int) (accumulate round isUnsigned : Bool)
    (d n : Fin 32) (r : Regs) : BitVec w :=
  l.packed (shiftRightLane l shift round isUnsigned (SimdReg.readV n w r)
    (if accumulate then SimdReg.readV d w r else 0))

def shiftRightModel {w : Nat} (l : Shape w) (shift : Int) (accumulate round isUnsigned : Bool)
    (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_shift_right_sisd
    accumulate d.val w l.lanes l.bits n.val round shift isUnsigned

private theorem fold_project {α β γ : Type} (xs : List γ) (proj : α → β)
    (stepA : α → γ → α) (stepB : β → γ → β)
    (comm : ∀ a x, proj (stepA a x) = stepB (proj a) x) (init : α) :
    proj (xs.foldl stepA init) = xs.foldl stepB (proj init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, comm]

private theorem extendedLane_run {n : Nat} (pos : 0 < n) (isUnsigned : Bool) (x : BitVec n)
    (s : State) :
    asl_Int x isUnsigned s = .ok (extendedLane isUnsigned x) s := by
  cases isUnsigned <;>
    simp [asl_Int, extendedLane, bind, EStateM.bind, pure, EStateM.pure, ArmFull.assert,
      PreSail.assert, Sail.BitVec.length, pos] <;> rfl

private theorem rshr_run (x shift : Int) (hpos : 0 < shift) (round : Bool) (s : State) :
    RShr x shift round s = .ok (shiftedInt x shift round) s := by
  have hgt : (shift >b 0) = true := by simp [gt_iff_lt, hpos]
  simp only [RShr, shiftedInt, ArmFull.assert, PreSail.assert, hgt, ↓reduceIte,
    bind, EStateM.bind, pure, EStateM.pure]

private theorem datasize_ok {w : Nat} (l : Shape w) :
    (((((w : Int) == 8) || ((w : Int) == 16)) || ((w : Int) == 32)) ||
      ((w : Int) == 64)) || ((w : Int) == 128) = true := by
  rcases l.legal with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem toNatChecked_nat (n : Nat) : Sail.Int.toNatChecked (n : Int) = n := by simp

private theorem element_run_shape {w : Nat} (l : Shape w)
    (r : BitVec (Sail.Int.toNatChecked (w : Int))) (i : Nat)
    (h : (i + 1) * l.bits ≤ w) (s : State) :
    Elem_read r i (Sail.Int.toNatChecked (l.bits : Int)) s =
      .ok (Sail.BitVec.castWidth (VectorLanes.element (Sail.BitVec.castWidth (m := w) r) i l.bits))
        s := by
  cases l with
  | scalar => exact element_run r i 64 h s
  | vector v =>
    cases v with
    | doubleword => exact element_run r i 64 h s
    | byte => cases ‹Bool› <;> exact element_run r i 8 h s
    | half => cases ‹Bool› <;> exact element_run r i 16 h s
    | word => cases ‹Bool› <;> exact element_run r i 32 h s

private theorem insert_run_shape {w : Nat} (l : Shape w)
    (r : BitVec (Sail.Int.toNatChecked (w : Int))) (i : Nat)
    (v : BitVec (Sail.Int.toNatChecked (l.bits : Int))) (h : (i + 1) * l.bits ≤ w) (s : State) :
    Elem_set r i (Sail.Int.toNatChecked (l.bits : Int)) v s =
      .ok (Sail.BitVec.castWidth (VectorLanes.insert (Sail.BitVec.castWidth (m := w) r) i l.bits
        (Sail.BitVec.castWidth (m := l.bits) v))) s := by
  cases l with
  | scalar => exact insert_run r i 64 v h s
  | vector v' =>
    cases v' with
    | doubleword => exact insert_run r i 64 v h s
    | byte => cases ‹Bool› <;> exact insert_run r i 8 v h s
    | half => cases ‹Bool› <;> exact insert_run r i 16 v h s
    | word => cases ‹Bool› <;> exact insert_run r i 32 v h s

private theorem extendedLane_run_shape {w : Nat} (l : Shape w) (isUnsigned : Bool)
    (x : BitVec (Sail.Int.toNatChecked (l.bits : Int))) (s : State) :
    asl_Int x isUnsigned s =
      .ok (extendedLane isUnsigned (Sail.BitVec.castWidth (m := l.bits) x)) s := by
  cases l with
  | scalar => exact extendedLane_run (by decide : 0 < 64) isUnsigned x s
  | vector v =>
    cases v with
    | doubleword => exact extendedLane_run (by decide : 0 < 64) isUnsigned x s
    | byte => cases ‹Bool› <;> exact extendedLane_run (by decide : 0 < 8) isUnsigned x s
    | half => cases ‹Bool› <;> exact extendedLane_run (by decide : 0 < 16) isUnsigned x s
    | word => cases ‹Bool› <;> exact extendedLane_run (by decide : 0 < 32) isUnsigned x s

private theorem readV_run_shape {w : Nat} (l : Shape w) (n : Fin 32) (s : State) :
    V_read n.val (Sail.Int.toNatChecked (w : Int)) s =
      .ok (Sail.BitVec.castWidth (SimdReg.readV n w s.regs)) s := by
  have h64 : SimdReg.Width 64 := (Shape.vector (.byte false)).legal
  have h128 : SimdReg.Width 128 := (Shape.vector .doubleword).legal
  cases l with
  | scalar => exact readV_run n 64 h64 s
  | vector v =>
    cases v with
    | doubleword => exact readV_run n 128 h128 s
    | byte => cases ‹Bool› <;> first | exact readV_run n 64 h64 s | exact readV_run n 128 h128 s
    | half => cases ‹Bool› <;> first | exact readV_run n 64 h64 s | exact readV_run n 128 h128 s
    | word => cases ‹Bool› <;> first | exact readV_run n 64 h64 s | exact readV_run n 128 h128 s

private abbrev ShiftAcc (datasize : Int) := Int × BitVec (Sail.Int.toNatChecked datasize)

private noncomputable def shiftRightBody (esize datasize : Int) (shift : Int)
    (round isUnsigned : Bool) (a b : BitVec (Sail.Int.toNatChecked datasize)) (e : Int)
    (acc : ShiftAcc datasize) : SailM (ForInStep (ShiftAcc datasize)) := do
  let (element, result) := acc
  let next ← do
    ArmFull.assert (esize ≥b 0) "sail-inputs/15-instrs64.sail:49799.38-49799.39"
    ArmFull.assert (((e *i esize) ≤b (((e *i esize) +i esize) -i 1)) ||
      ((! ((e ≥b 0) && (((e +i 1) *i esize) ≤b datasize))) ||
      (! (((((datasize == 8) || (datasize == 16)) || (datasize == 32)) ||
        (datasize == 64)) || (datasize == 128)))))
      "sail-inputs/15-instrs64.sail:49800.179-49800.180"
    let w__1 ← ((do ((Sail.BitVec.castWidth) <$>
      (Elem_read a e (Sail.Int.toNatChecked esize)))) :
        SailM (BitVec (Sail.Int.toNatChecked esize)))
    let w__2 ← ((do (asl_Int w__1 isUnsigned)) : SailM Int)
    let w__3 ← ((do (RShr w__2 shift round)) : SailM Int)
    let element : Int := (w__3 : Int)
    let w__4 ← ((do ((Sail.BitVec.castWidth) <$>
      (Elem_read b e (Sail.Int.toNatChecked esize)))) :
        SailM (BitVec (Sail.Int.toNatChecked esize)))
    let w__5 ← ((do (Elem_set result e (Sail.Int.toNatChecked esize)
      (Sail.BitVec.castWidth (w__4 + (Sail.BitVec.castWidth
        (integer_subrange element (esize -i 1) 0)))))) :
        SailM (BitVec (Sail.Int.toNatChecked datasize)))
    let result := (w__5 : BitVec (Sail.Int.toNatChecked datasize))
    pure (element, result)
  pure (.yield next)

private def shiftRightStep {w : Nat} (l : Shape w) (shift : Int) (round isUnsigned : Bool)
    (a b : BitVec w) (i : Nat) (st : Int × BitVec w) : Int × BitVec w :=
  (shiftedInt (extendedLane isUnsigned (VectorLanes.element a i l.bits)) shift round,
    VectorLanes.insert st.2 i l.bits (shiftRightLane l shift round isUnsigned a b i))

private theorem shiftRightBody_run {w : Nat} (l : Shape w) (shift : Int) (hpos : 0 < shift)
    (round isUnsigned : Bool) (a b : BitVec w) (i : Nat) (hi : i < l.lanes)
    (st : Int × BitVec w) (s : State) :
    shiftRightBody l.bits w shift round isUnsigned a b i st s =
      .ok (.yield (shiftRightStep l shift round isUnsigned a b i st)) s := by
  have inside := l.inBounds i hi
  have hge0 : ((l.bits : Int) ≥b 0) = true := by
    have := l.width_pos; simp only [decide_eq_true_eq]; omega
  have hlo : (((i : Int) *i (l.bits : Int)) ≤b ((((i : Int) *i (l.bits : Int)) +i (l.bits : Int))
      -i 1)) = true := by
    have := l.width_pos
    change decide ((i : Int) * l.bits ≤ (i : Int) * l.bits + l.bits - 1) = true
    simp only [decide_eq_true_eq]; omega
  simp only [shiftRightBody, shiftRightStep, shiftRightLane, lowBits,
    ArmFull.assert, PreSail.assert, hge0, hlo, Bool.true_or, ↓reduceIte,
    bind, EStateM.bind, Functor.map, EStateM.map,
    element_run_shape l a i inside, element_run_shape l b i inside,
    extendedLane_run_shape l, rshr_run _ shift hpos round,
    insert_run_shape l st.2 i _ inside, Sail.BitVec.castWidth_eq, pure, EStateM.pure]
  cases l with
  | scalar => rfl
  | vector v =>
    cases v with
    | doubleword => rfl
    | byte => cases ‹Bool› <;> rfl
    | half => cases ‹Bool› <;> rfl
    | word => cases ‹Bool› <;> rfl

private noncomputable def shiftRightLoop (esize datasize elements : Int) (shift : Int)
    (round isUnsigned : Bool) (a b : BitVec (Sail.Int.toNatChecked datasize))
    (initial : ShiftAcc datasize) : SailM (ShiftAcc datasize) :=
  let (element, result) := initial
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element, result) := loop_vars
        loop_vars ← do
          ArmFull.assert (esize ≥b 0) "sail-inputs/15-instrs64.sail:49799.38-49799.39"
          ArmFull.assert (((e *i esize) ≤b (((e *i esize) +i esize) -i 1)) ||
            ((! ((e ≥b 0) && (((e +i 1) *i esize) ≤b datasize))) ||
            (! (((((datasize == 8) || (datasize == 16)) || (datasize == 32)) ||
              (datasize == 64)) || (datasize == 128)))))
            "sail-inputs/15-instrs64.sail:49800.179-49800.180"
          let w__1 ← ((do ((Sail.BitVec.castWidth) <$>
            (Elem_read a e (Sail.Int.toNatChecked esize)))) :
              SailM (BitVec (Sail.Int.toNatChecked esize)))
          let w__2 ← ((do (asl_Int w__1 isUnsigned)) : SailM Int)
          let w__3 ← ((do (RShr w__2 shift round)) : SailM Int)
          let element : Int := (w__3 : Int)
          let w__4 ← ((do ((Sail.BitVec.castWidth) <$>
            (Elem_read b e (Sail.Int.toNatChecked esize)))) :
              SailM (BitVec (Sail.Int.toNatChecked esize)))
          let w__5 ← ((do (Elem_set result e (Sail.Int.toNatChecked esize)
            (Sail.BitVec.castWidth (w__4 + (Sail.BitVec.castWidth
              (integer_subrange element (esize -i 1) 0)))))) :
              SailM (BitVec (Sail.Int.toNatChecked datasize)))
          let result := (w__5 : BitVec (Sail.Int.toNatChecked datasize))
          pure (element, result)
      pure loop_vars)) : SailM (Int × BitVec (Sail.Int.toNatChecked datasize)))

private noncomputable def shiftRightWrite {w : Nat} (l : Shape w) (shift : Int)
    (round isUnsigned : Bool) (d : Fin 32) (a b : BitVec w) (initial : Int × BitVec w) :
    SailM Unit := do
  let final ← shiftRightLoop l.bits w l.lanes shift round isUnsigned a b initial
  V_set d.val (Sail.Int.toNatChecked (w : Int)) (Sail.BitVec.castWidth final.2)

private theorem shiftRightWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (shift : Int) (hpos : 0 < shift) (round isUnsigned : Bool)
    (d : Fin 32) (a b : BitVec w) (el : Int) (seed : BitVec w) (s : State) :
    shiftRightWrite l shift round isUnsigned d a b (el, seed) s =
      V_set d.val w (l.packed (shiftRightLane l shift round isUnsigned a b)) s := by
  have loop : shiftRightLoop l.bits w l.lanes shift round isUnsigned a b (el, seed) =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) (el, seed)
        (shiftRightBody l.bits w shift round isUnsigned a b)) (fun v => pure v) := rfl
  have run := rangeFold_run l.lanes (shiftRightBody l.bits w shift round isUnsigned a b)
    (shiftRightStep l shift round isUnsigned a b) (el, seed) s
    (fun i hi st => shiftRightBody_run l shift hpos round isUnsigned a b i hi st s)
  have proj := fold_project (List.range' 0 l.lanes) (fun (a : Int × BitVec w) => a.2)
    (fun st i => shiftRightStep l shift round isUnsigned a b i st)
    (fun r i => VectorLanes.insert r i l.bits (shiftRightLane l shift round isUnsigned a b i))
    (by intros; rfl) (el, seed)
  have hfold := proj.trans (shape_fold_packed l (shiftRightLane l shift round isUnsigned a b) seed)
  unfold shiftRightWrite
  change EStateM.bind (shiftRightLoop l.bits w l.lanes shift round isUnsigned a b (el, seed))
    (fun final => V_set d.val (Sail.Int.toNatChecked (w : Int)) (Sail.BitVec.castWidth final.2)) s =
    _
  rw [loop]
  simp only [bind, EStateM.bind, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  cases l with
  | scalar => erw [run]; dsimp only; exact congrArg (fun v => V_set d.val 64 v s) hfold
  | vector v =>
    cases v with
    | doubleword => erw [run]; dsimp only; exact congrArg (fun v => V_set d.val 128 v s) hfold
    | byte =>
      cases ‹Bool› <;> (erw [run]; dsimp only; exact congrArg (fun v => V_set d.val _ v s) hfold)
    | half =>
      cases ‹Bool› <;> (erw [run]; dsimp only; exact congrArg (fun v => V_set d.val _ v s) hfold)
    | word =>
      cases ‹Bool› <;> (erw [run]; dsimp only; exact congrArg (fun v => V_set d.val _ v s) hfold)

private noncomputable def shiftRightPhases {w : Nat} (l : Shape w) (shift : Int)
    (accumulate round isUnsigned : Bool) (d n : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  ArmFull.assert ((((((w : Int) == 8) || ((w : Int) == 16)) || ((w : Int) == 32)) ||
    ((w : Int) == 64)) || ((w : Int) == 128)) "sail-inputs/15-instrs64.sail:49792.56-49792.57"
  let a ← ((do ((Sail.BitVec.castWidth) <$> (V_read n.val (Sail.Int.toNatChecked (w : Int))))) :
    SailM (BitVec w))
  let result ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4980)
    (Sail.Int.toNatChecked (w : Int))))) : SailM (BitVec w))
  let el ← ((do (undefined_int_at (← PreSail.occLabel 4981) ())) : SailM Int)
  let b ← ((do
    if (accumulate : Bool) then
      (do ((Sail.BitVec.castWidth) <$> (V_read d.val (Sail.Int.toNatChecked (w : Int)))))
    else (pure (Sail.BitVec.castWidth (Zeros (n := Sail.Int.toNatChecked (w : Int)))))) :
      SailM (BitVec w))
  shiftRightWrite l shift round isUnsigned d a b (el, result)

theorem shiftRightModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (shift : Int) (hpos : 0 < shift)
    (accumulate round isUnsigned : Bool) (d n : Fin 32) :
    VectorResult.ResultEquation (shiftRightModel l shift accumulate round isUnsigned d n)
      [4980, 4981] d (shiftRightValue l shift accumulate round isUnsigned d n) := by
  change VectorResult.ResultEquation (shiftRightPhases l shift accumulate round isUnsigned d n)
    [4980, 4981] d (shiftRightValue l shift accumulate round isUnsigned d n)
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp only [shiftRightPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    cases accumulate <;>
      simp only [shiftRightPhases, CheckFPAdvSIMDEnabled64, ArmFull.assert, PreSail.assert,
        datasize_ok l, ↓reduceIte, Bool.false_eq_true, bind, EStateM.bind, checked,
        Functor.map, EStateM.map, readV_run_shape l n, readV_run_shape l d,
        occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt,
        get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
        shiftRightWrite_run l shift hpos round isUnsigned, shiftRightValue,
        BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, Zeros] <;>
      (cases l with
       | scalar => rfl
       | vector v =>
         cases v with
         | doubleword => rfl
         | byte => cases ‹Bool› <;> rfl
         | half => cases ‹Bool› <;> rfl
         | word => cases ‹Bool› <;> rfl)

theorem shiftAmount_pos (hi : BitVec 4) (lo : BitVec 3) (hne : hi ≠ 0#4) :
    0 < shiftAmount hi lo := by
  revert hi lo hne; decide

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel
