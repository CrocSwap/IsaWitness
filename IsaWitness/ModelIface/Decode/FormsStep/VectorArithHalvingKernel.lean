/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# `FormsStep` kernel for `VectorArithmetic` halving add/sub & pairwise add (D934 / D937)

Proves `halvingAddModel_run`, `halvingSubModel_run`, `roundHalvingAddModel_run`, and
`addPairModel_run` once for all 7 forms (`Shadd`, `Uhadd`, `Shsub`, `Uhsub`, `Srhadd`, `Urhadd`,
`AddpVector`).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithHalvingKernel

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

/-! ## 1. Halving add (`Shadd`, `Uhadd`; 2 forms) -/

def halvingAddLane {w : Nat} (l : Shape w) (isUnsigned : Bool) (a b : BitVec w) (i : Nat) :
    BitVec l.bits :=
  lowBits l.bits (Int.shiftr
    (extendedLane isUnsigned (VectorLanes.element a i l.bits) +
      extendedLane isUnsigned (VectorLanes.element b i l.bits)) 1)

def halvingAddValue {w : Nat} (l : Shape w) (isUnsigned : Bool) (n m : Fin 32) (r : Regs) :
    BitVec w :=
  l.packed (halvingAddLane l isUnsigned (SimdReg.readV n w r) (SimdReg.readV m w r))

def halvingAddModel {w : Nat} (l : Shape w) (isUnsigned : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating
    d.val w l.lanes l.bits m.val n.val isUnsigned

private abbrev AddAcc (datasize : Nat) := Int × Int × BitVec datasize × Int

private noncomputable def halvingAddBody {esize datasize : Nat} (isUnsigned : Bool)
    (a b : BitVec datasize) (e : Int) (acc : AddAcc datasize) :
    SailM (ForInStep (AddAcc datasize)) := do
  let (element1, element2, result, sum) := acc
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) : SailM (BitVec esize))
    let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
    let element1 : Int := (w__1 : Int)
    let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) : SailM (BitVec esize))
    let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
    let element2 : Int := (w__3 : Int)
    let sum : Int := Int.shiftr (element1 +i element2) 1
    let w__4 ← ((do (Elem_set result e esize
      (Sail.BitVec.castWidth (integer_subrange sum (esize -i 1) 0)))) :
        SailM (BitVec datasize))
    let result := (w__4 : BitVec datasize)
    pure (element1, element2, result, sum)
  pure (.yield next)

private def halvingAddStep {w : Nat} (l : Shape w) (isUnsigned : Bool) (a b : BitVec w) (i : Nat)
    (st : AddAcc w) : AddAcc w :=
  let x := extendedLane isUnsigned (VectorLanes.element a i l.bits)
  let y := extendedLane isUnsigned (VectorLanes.element b i l.bits)
  (x, y, VectorLanes.insert st.2.2.1 i l.bits (halvingAddLane l isUnsigned a b i),
    Int.shiftr (x + y) 1)

private theorem halvingAddBody_run {w : Nat} (l : Shape w) (isUnsigned : Bool) (a b : BitVec w)
    (i : Nat) (hi : i < l.lanes) (st : AddAcc w) (s : State) :
    halvingAddBody (esize := l.bits) isUnsigned a b i st s =
      .ok (.yield (halvingAddStep l isUnsigned a b i st)) s := by
  have inside := l.inBounds i hi
  simp only [halvingAddBody, halvingAddStep, halvingAddLane, lowBits,
    bind, EStateM.bind, Functor.map, EStateM.map, element_run a i l.bits inside,
    element_run b i l.bits inside, extendedLane_run l.width_pos,
    insert_run st.2.2.1 i l.bits _ inside, Sail.BitVec.castWidth_eq, pure, EStateM.pure]

private noncomputable def halvingAddLoop {esize datasize : Nat} (elements : Int) (isUnsigned : Bool)
    (a b : BitVec datasize) (initial : AddAcc datasize) : SailM (AddAcc datasize) :=
  let (element1, element2, result, sum) := initial
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, result, sum)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, result, sum) := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) :
            SailM (BitVec esize))
          let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
          let element1 : Int := (w__1 : Int)
          let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) :
            SailM (BitVec esize))
          let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
          let element2 : Int := (w__3 : Int)
          let sum : Int := Int.shiftr (element1 +i element2) 1
          let w__4 ← ((do (Elem_set result e esize
            (Sail.BitVec.castWidth (integer_subrange sum (esize -i 1) 0)))) :
              SailM (BitVec datasize))
          let result := (w__4 : BitVec datasize)
          pure (element1, element2, result, sum)
      pure loop_vars)) : SailM (Int × Int × BitVec datasize × Int))

private noncomputable def halvingAddWrite {w : Nat} (l : Shape w) (isUnsigned : Bool) (d : Fin 32)
    (a b : BitVec w) (initial : AddAcc w) : SailM Unit := do
  let final ← halvingAddLoop (esize := l.bits) l.lanes isUnsigned a b initial
  V_set d.val w (Sail.BitVec.castWidth final.2.2.1)

private theorem halvingAddWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (isUnsigned : Bool) (d : Fin 32) (a b : BitVec w)
    (e1 e2 : Int) (seed : BitVec w) (sm : Int) (s : State) :
    halvingAddWrite l isUnsigned d a b (e1, e2, seed, sm) s =
      V_set d.val w (l.packed (halvingAddLane l isUnsigned a b)) s := by
  have loop : halvingAddLoop (esize := l.bits) l.lanes isUnsigned a b (e1, e2, seed, sm) =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) (e1, e2, seed, sm)
        (halvingAddBody (esize := l.bits) isUnsigned a b)) (fun v => pure v) := rfl
  have run := rangeFold_run l.lanes (halvingAddBody (esize := l.bits) isUnsigned a b)
    (halvingAddStep l isUnsigned a b) (e1, e2, seed, sm) s
    (fun i hi st => halvingAddBody_run l isUnsigned a b i hi st s)
  unfold halvingAddWrite
  simp only [loop, bind, EStateM.bind, run, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  have proj := fold_project (List.range' 0 l.lanes) (fun (a : AddAcc w) => a.2.2.1)
    (fun st i => halvingAddStep l isUnsigned a b i st)
    (fun r i => VectorLanes.insert r i l.bits (halvingAddLane l isUnsigned a b i))
    (by intros; rfl) (e1, e2, seed, sm)
  rw [proj, shape_fold_packed]

private noncomputable def halvingAddPhases {w : Nat} (l : Shape w) (isUnsigned : Bool)
    (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← ((do ((Sail.BitVec.castWidth) <$> (V_read n.val w))) : SailM (BitVec w))
  let b ← ((do ((Sail.BitVec.castWidth) <$> (V_read m.val w))) : SailM (BitVec w))
  let result ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4795)
    (Sail.Int.toNatChecked (w : Int))))) : SailM (BitVec w))
  let e1 ← ((do (undefined_int_at (← PreSail.occLabel 4796) ())) : SailM Int)
  let e2 ← ((do (undefined_int_at (← PreSail.occLabel 4797) ())) : SailM Int)
  let sm ← ((do (undefined_int_at (← PreSail.occLabel 4798) ())) : SailM Int)
  halvingAddWrite l isUnsigned d a b (e1, e2, result, sm)

theorem halvingAddModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (isUnsigned : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (halvingAddModel l isUnsigned d n m)
      [4795, 4796, 4797, 4798] d (halvingAddValue l isUnsigned n m) := by
  change VectorResult.ResultEquation (halvingAddPhases l isUnsigned d n m)
    [4795, 4796, 4797, 4798] d (halvingAddValue l isUnsigned n m)
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp only [halvingAddPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [halvingAddPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, readV_run n w l.legal, readV_run m w l.legal, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      halvingAddWrite_run, halvingAddValue, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

/-! ## 2. Halving sub (`Shsub`, `Uhsub`; 2 forms) -/

def halvingSubLane {w : Nat} (l : Shape w) (isUnsigned : Bool) (a b : BitVec w) (i : Nat) :
    BitVec l.bits :=
  lowBits l.bits (Int.shiftr
    (extendedLane isUnsigned (VectorLanes.element a i l.bits) -
      extendedLane isUnsigned (VectorLanes.element b i l.bits)) 1)

def halvingSubValue {w : Nat} (l : Shape w) (isUnsigned : Bool) (n m : Fin 32) (r : Regs) :
    BitVec w :=
  l.packed (halvingSubLane l isUnsigned (SimdReg.readV n w r) (SimdReg.readV m w r))

def halvingSubModel {w : Nat} (l : Shape w) (isUnsigned : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int
    d.val w l.lanes l.bits m.val n.val isUnsigned

private abbrev SubAcc (datasize : Nat) := Int × Int × Int × BitVec datasize

private noncomputable def halvingSubBody {esize datasize : Nat} (isUnsigned : Bool)
    (a b : BitVec datasize) (e : Int) (acc : SubAcc datasize) :
    SailM (ForInStep (SubAcc datasize)) := do
  let (diff, element1, element2, result) := acc
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) : SailM (BitVec esize))
    let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
    let element1 : Int := (w__1 : Int)
    let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) : SailM (BitVec esize))
    let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
    let element2 : Int := (w__3 : Int)
    let diff : Int := Int.shiftr (element1 -i element2) 1
    let w__4 ← ((do (Elem_set result e esize
      (Sail.BitVec.castWidth (integer_subrange diff (esize -i 1) 0)))) :
        SailM (BitVec datasize))
    let result := (w__4 : BitVec datasize)
    pure (diff, element1, element2, result)
  pure (.yield next)

private def halvingSubStep {w : Nat} (l : Shape w) (isUnsigned : Bool) (a b : BitVec w) (i : Nat)
    (st : SubAcc w) : SubAcc w :=
  let x := extendedLane isUnsigned (VectorLanes.element a i l.bits)
  let y := extendedLane isUnsigned (VectorLanes.element b i l.bits)
  (Int.shiftr (x - y) 1, x, y,
    VectorLanes.insert st.2.2.2 i l.bits (halvingSubLane l isUnsigned a b i))

private theorem halvingSubBody_run {w : Nat} (l : Shape w) (isUnsigned : Bool) (a b : BitVec w)
    (i : Nat) (hi : i < l.lanes) (st : SubAcc w) (s : State) :
    halvingSubBody (esize := l.bits) isUnsigned a b i st s =
      .ok (.yield (halvingSubStep l isUnsigned a b i st)) s := by
  have inside := l.inBounds i hi
  simp only [halvingSubBody, halvingSubStep, halvingSubLane, lowBits,
    bind, EStateM.bind, Functor.map, EStateM.map, element_run a i l.bits inside,
    element_run b i l.bits inside, extendedLane_run l.width_pos,
    insert_run st.2.2.2 i l.bits _ inside, Sail.BitVec.castWidth_eq, pure, EStateM.pure]

private noncomputable def halvingSubLoop {esize datasize : Nat} (elements : Int) (isUnsigned : Bool)
    (a b : BitVec datasize) (initial : SubAcc datasize) : SailM (SubAcc datasize) :=
  let (diff, element1, element2, result) := initial
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (diff, element1, element2, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (diff, element1, element2, result) := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) :
            SailM (BitVec esize))
          let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
          let element1 : Int := (w__1 : Int)
          let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) :
            SailM (BitVec esize))
          let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
          let element2 : Int := (w__3 : Int)
          let diff : Int := Int.shiftr (element1 -i element2) 1
          let w__4 ← ((do (Elem_set result e esize
            (Sail.BitVec.castWidth (integer_subrange diff (esize -i 1) 0)))) :
              SailM (BitVec datasize))
          let result := (w__4 : BitVec datasize)
          pure (diff, element1, element2, result)
      pure loop_vars)) : SailM (Int × Int × Int × BitVec datasize))

private noncomputable def halvingSubWrite {w : Nat} (l : Shape w) (isUnsigned : Bool) (d : Fin 32)
    (a b : BitVec w) (initial : SubAcc w) : SailM Unit := do
  let final ← halvingSubLoop (esize := l.bits) l.lanes isUnsigned a b initial
  V_set d.val w (Sail.BitVec.castWidth final.2.2.2)

private theorem halvingSubWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (isUnsigned : Bool) (d : Fin 32) (a b : BitVec w)
    (df e1 e2 : Int) (seed : BitVec w) (s : State) :
    halvingSubWrite l isUnsigned d a b (df, e1, e2, seed) s =
      V_set d.val w (l.packed (halvingSubLane l isUnsigned a b)) s := by
  have loop : halvingSubLoop (esize := l.bits) l.lanes isUnsigned a b (df, e1, e2, seed) =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) (df, e1, e2, seed)
        (halvingSubBody (esize := l.bits) isUnsigned a b)) (fun v => pure v) := rfl
  have run := rangeFold_run l.lanes (halvingSubBody (esize := l.bits) isUnsigned a b)
    (halvingSubStep l isUnsigned a b) (df, e1, e2, seed) s
    (fun i hi st => halvingSubBody_run l isUnsigned a b i hi st s)
  unfold halvingSubWrite
  simp only [loop, bind, EStateM.bind, run, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  have proj := fold_project (List.range' 0 l.lanes) (fun (a : SubAcc w) => a.2.2.2)
    (fun st i => halvingSubStep l isUnsigned a b i st)
    (fun r i => VectorLanes.insert r i l.bits (halvingSubLane l isUnsigned a b i))
    (by intros; rfl) (df, e1, e2, seed)
  rw [proj, shape_fold_packed]

private noncomputable def halvingSubPhases {w : Nat} (l : Shape w) (isUnsigned : Bool)
    (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← ((do ((Sail.BitVec.castWidth) <$> (V_read n.val w))) : SailM (BitVec w))
  let b ← ((do ((Sail.BitVec.castWidth) <$> (V_read m.val w))) : SailM (BitVec w))
  let result ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4802)
    (Sail.Int.toNatChecked (w : Int))))) : SailM (BitVec w))
  let e1 ← ((do (undefined_int_at (← PreSail.occLabel 4803) ())) : SailM Int)
  let e2 ← ((do (undefined_int_at (← PreSail.occLabel 4804) ())) : SailM Int)
  let df ← ((do (undefined_int_at (← PreSail.occLabel 4805) ())) : SailM Int)
  halvingSubWrite l isUnsigned d a b (df, e1, e2, result)

theorem halvingSubModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (isUnsigned : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (halvingSubModel l isUnsigned d n m)
      [4802, 4803, 4804, 4805] d (halvingSubValue l isUnsigned n m) := by
  change VectorResult.ResultEquation (halvingSubPhases l isUnsigned d n m)
    [4802, 4803, 4804, 4805] d (halvingSubValue l isUnsigned n m)
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp only [halvingSubPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [halvingSubPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, readV_run n w l.legal, readV_run m w l.legal, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      halvingSubWrite_run, halvingSubValue, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

/-! ## 3. Rounding halving add (`Srhadd`, `Urhadd`; 2 forms) -/

def roundHalvingAddLane {w : Nat} (l : Shape w) (isUnsigned : Bool) (a b : BitVec w) (i : Nat) :
    BitVec l.bits :=
  lowBits l.bits (Int.shiftr
    ((extendedLane isUnsigned (VectorLanes.element a i l.bits) +
      extendedLane isUnsigned (VectorLanes.element b i l.bits)) + 1) 1)

def roundHalvingAddValue {w : Nat} (l : Shape w) (isUnsigned : Bool) (n m : Fin 32) (r : Regs) :
    BitVec w :=
  l.packed (roundHalvingAddLane l isUnsigned (SimdReg.readV n w r) (SimdReg.readV m w r))

def roundHalvingAddModel {w : Nat} (l : Shape w) (isUnsigned : Bool) (d n m : Fin 32) :
    SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding
    d.val w l.lanes l.bits m.val n.val isUnsigned

private noncomputable def roundHalvingAddBody {esize datasize : Nat} (isUnsigned : Bool)
    (a b : BitVec datasize) (e : Int) (acc : AddAcc datasize) :
    SailM (ForInStep (AddAcc datasize)) := do
  let (element1, element2, result, sum) := acc
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) : SailM (BitVec esize))
    let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
    let element1 : Int := (w__1 : Int)
    let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) : SailM (BitVec esize))
    let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
    let element2 : Int := (w__3 : Int)
    let sum : Int := Int.shiftr ((element1 +i element2) +i 1) 1
    let w__4 ← ((do (Elem_set result e esize
      (Sail.BitVec.castWidth (integer_subrange sum (esize -i 1) 0)))) :
        SailM (BitVec datasize))
    let result := (w__4 : BitVec datasize)
    pure (element1, element2, result, sum)
  pure (.yield next)

private def roundHalvingAddStep {w : Nat} (l : Shape w) (isUnsigned : Bool) (a b : BitVec w)
    (i : Nat) (st : AddAcc w) : AddAcc w :=
  let x := extendedLane isUnsigned (VectorLanes.element a i l.bits)
  let y := extendedLane isUnsigned (VectorLanes.element b i l.bits)
  (x, y, VectorLanes.insert st.2.2.1 i l.bits (roundHalvingAddLane l isUnsigned a b i),
    Int.shiftr ((x + y) + 1) 1)

private theorem roundHalvingAddBody_run {w : Nat} (l : Shape w) (isUnsigned : Bool)
    (a b : BitVec w) (i : Nat) (hi : i < l.lanes) (st : AddAcc w) (s : State) :
    roundHalvingAddBody (esize := l.bits) isUnsigned a b i st s =
      .ok (.yield (roundHalvingAddStep l isUnsigned a b i st)) s := by
  have inside := l.inBounds i hi
  simp only [roundHalvingAddBody, roundHalvingAddStep, roundHalvingAddLane, lowBits,
    bind, EStateM.bind, Functor.map, EStateM.map, element_run a i l.bits inside,
    element_run b i l.bits inside, extendedLane_run l.width_pos,
    insert_run st.2.2.1 i l.bits _ inside, Sail.BitVec.castWidth_eq, pure, EStateM.pure]

private noncomputable def roundHalvingAddLoop {esize datasize : Nat} (elements : Int)
    (isUnsigned : Bool) (a b : BitVec datasize) (initial : AddAcc datasize) :
    SailM (AddAcc datasize) :=
  let (element1, element2, result, sum) := initial
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, result, sum)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, result, sum) := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) :
            SailM (BitVec esize))
          let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
          let element1 : Int := (w__1 : Int)
          let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) :
            SailM (BitVec esize))
          let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
          let element2 : Int := (w__3 : Int)
          let sum : Int := Int.shiftr ((element1 +i element2) +i 1) 1
          let w__4 ← ((do (Elem_set result e esize
            (Sail.BitVec.castWidth (integer_subrange sum (esize -i 1) 0)))) :
              SailM (BitVec datasize))
          let result := (w__4 : BitVec datasize)
          pure (element1, element2, result, sum)
      pure loop_vars)) : SailM (Int × Int × BitVec datasize × Int))

private noncomputable def roundHalvingAddWrite {w : Nat} (l : Shape w) (isUnsigned : Bool)
    (d : Fin 32) (a b : BitVec w) (initial : AddAcc w) : SailM Unit := do
  let final ← roundHalvingAddLoop (esize := l.bits) l.lanes isUnsigned a b initial
  V_set d.val w (Sail.BitVec.castWidth final.2.2.1)

private theorem roundHalvingAddWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (isUnsigned : Bool) (d : Fin 32) (a b : BitVec w)
    (e1 e2 : Int) (seed : BitVec w) (sm : Int) (s : State) :
    roundHalvingAddWrite l isUnsigned d a b (e1, e2, seed, sm) s =
      V_set d.val w (l.packed (roundHalvingAddLane l isUnsigned a b)) s := by
  have loop : roundHalvingAddLoop (esize := l.bits) l.lanes isUnsigned a b (e1, e2, seed, sm) =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) (e1, e2, seed, sm)
        (roundHalvingAddBody (esize := l.bits) isUnsigned a b)) (fun v => pure v) := rfl
  have run := rangeFold_run l.lanes (roundHalvingAddBody (esize := l.bits) isUnsigned a b)
    (roundHalvingAddStep l isUnsigned a b) (e1, e2, seed, sm) s
    (fun i hi st => roundHalvingAddBody_run l isUnsigned a b i hi st s)
  unfold roundHalvingAddWrite
  simp only [loop, bind, EStateM.bind, run, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  have proj := fold_project (List.range' 0 l.lanes) (fun (a : AddAcc w) => a.2.2.1)
    (fun st i => roundHalvingAddStep l isUnsigned a b i st)
    (fun r i => VectorLanes.insert r i l.bits (roundHalvingAddLane l isUnsigned a b i))
    (by intros; rfl) (e1, e2, seed, sm)
  rw [proj, shape_fold_packed]

private noncomputable def roundHalvingAddPhases {w : Nat} (l : Shape w) (isUnsigned : Bool)
    (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← ((do ((Sail.BitVec.castWidth) <$> (V_read n.val w))) : SailM (BitVec w))
  let b ← ((do ((Sail.BitVec.castWidth) <$> (V_read m.val w))) : SailM (BitVec w))
  let result ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4974)
    (Sail.Int.toNatChecked (w : Int))))) : SailM (BitVec w))
  let e1 ← ((do (undefined_int_at (← PreSail.occLabel 4975) ())) : SailM Int)
  let e2 ← ((do (undefined_int_at (← PreSail.occLabel 4976) ())) : SailM Int)
  let sm ← ((do (undefined_int_at (← PreSail.occLabel 4977) ())) : SailM Int)
  roundHalvingAddWrite l isUnsigned d a b (e1, e2, result, sm)

theorem roundHalvingAddModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (isUnsigned : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (roundHalvingAddModel l isUnsigned d n m)
      [4974, 4975, 4976, 4977] d (roundHalvingAddValue l isUnsigned n m) := by
  change VectorResult.ResultEquation (roundHalvingAddPhases l isUnsigned d n m)
    [4974, 4975, 4976, 4977] d (roundHalvingAddValue l isUnsigned n m)
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp only [roundHalvingAddPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [roundHalvingAddPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, readV_run n w l.legal, readV_run m w l.legal, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      roundHalvingAddWrite_run, roundHalvingAddValue, BtiStep.bumpsState, List.foldl_cons,
      List.foldl_nil]

/-! ## 4. Pairwise wrapping add (`AddpVector`; 1 form) -/

def addPairLane {wide : Bool} (l : Layout wide) (input : BitVec (2 * dataSize wide)) (i : Nat) :
    BitVec l.bits :=
  VectorLanes.element input (2 * i) l.bits + VectorLanes.element input (2 * i + 1) l.bits

def addPairValue {wide : Bool} (l : Layout wide) (n m : Fin 32) (r : Regs) :
    BitVec (dataSize wide) :=
  packed l (addPairLane l
    (pairConcat (SimdReg.readV n (dataSize wide) r) (SimdReg.readV m (dataSize wide) r)))

def addPairModel {wide : Bool} (l : Layout wide) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair
    d.val (dataSize wide) l.lanes l.bits m.val n.val

private abbrev PairAddAcc (esize datasize : Nat) := BitVec esize × BitVec esize × BitVec datasize

private theorem addPairInBoundsEven {wide : Bool} (l : Layout wide) (i : Nat) (hi : i < l.lanes) :
    (2 * i + 1) * l.bits ≤ 2 * dataSize wide := by
  have h := l.srcBound i hi
  have h1 : (2 * i + 1) * l.bits ≤ 2 * ((i + 1) * l.bits) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
  omega

private theorem addPairInBoundsOdd {wide : Bool} (l : Layout wide) (i : Nat) (hi : i < l.lanes) :
    (2 * i + 1 + 1) * l.bits ≤ 2 * dataSize wide := by
  have h := l.srcBound i hi
  have h1 : (2 * i + 1 + 1) * l.bits = 2 * ((i + 1) * l.bits) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
  omega

private noncomputable def addPairBody {esize datasize : Nat} (concat : BitVec (2 * datasize))
    (e : Int) (acc : PairAddAcc esize datasize) :
    SailM (ForInStep (PairAddAcc esize datasize)) := do
  let (element1, element2, result) := acc
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read concat (2 *i e) esize))) :
      SailM (BitVec esize))
    let element1 := (w__0 : BitVec esize)
    let w__1 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read concat ((2 *i e) +i 1) esize))) :
      SailM (BitVec esize))
    let element2 := (w__1 : BitVec esize)
    let w__2 ← ((do (Elem_set result e esize (Sail.BitVec.castWidth (element1 + element2)))) :
      SailM (BitVec datasize))
    let result := (w__2 : BitVec datasize)
    pure (element1, element2, result)
  pure (.yield next)

private def addPairStep {wide : Bool} (l : Layout wide) (concat : BitVec (2 * dataSize wide))
    (i : Nat) (st : PairAddAcc l.bits (dataSize wide)) : PairAddAcc l.bits (dataSize wide) :=
  (VectorLanes.element concat (2 * i) l.bits, VectorLanes.element concat (2 * i + 1) l.bits,
    VectorLanes.insert st.2.2 i l.bits (addPairLane l concat i))

private theorem addPairBody_run {wide : Bool} (l : Layout wide)
    (concat : BitVec (2 * dataSize wide)) (i : Nat) (hi : i < l.lanes)
    (st : PairAddAcc l.bits (dataSize wide)) (s : State) :
    addPairBody (esize := l.bits) concat i st s =
      .ok (.yield (addPairStep l concat i st)) s := by
  have inside := (Shape.vector l).inBounds i hi
  have evenB := addPairInBoundsEven l i hi
  have oddB := addPairInBoundsOdd l i hi
  have h2 : (2 : Int) *i (i : Int) = ((2 * i : Nat) : Int) := by
    change (2 : Int) * (i : Int) = _; omega
  have h2p1 : ((2 * i : Nat) : Int) +i (1 : Int) = ((2 * i + 1 : Nat) : Int) := by
    change ((2 * i : Nat) : Int) + 1 = _; omega
  simp only [addPairBody, addPairStep, addPairLane, h2, h2p1,
    bind, EStateM.bind, Functor.map, EStateM.map, element_run concat (2 * i) l.bits evenB,
    element_run concat (2 * i + 1) l.bits oddB,
    insert_run st.2.2 i l.bits _ inside, Sail.BitVec.castWidth_eq, pure, EStateM.pure]

private noncomputable def addPairLoop {esize datasize : Nat} (elements : Int)
    (concat : BitVec (2 * datasize)) (initial : PairAddAcc esize datasize) :
    SailM (PairAddAcc esize datasize) :=
  let (element1, element2, result) := initial
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, result) := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read concat (2 *i e) esize))) :
            SailM (BitVec esize))
          let element1 := (w__0 : BitVec esize)
          let w__1 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read concat ((2 *i e) +i 1) esize))) :
            SailM (BitVec esize))
          let element2 := (w__1 : BitVec esize)
          let w__2 ← ((do (Elem_set result e esize (Sail.BitVec.castWidth (element1 + element2)))) :
            SailM (BitVec datasize))
          let result := (w__2 : BitVec datasize)
          pure (element1, element2, result)
      pure loop_vars)) : SailM (BitVec esize × BitVec esize × BitVec datasize))

private noncomputable def addPairWrite {wide : Bool} (l : Layout wide) (d : Fin 32)
    (concat : BitVec (2 * dataSize wide)) (initial : PairAddAcc l.bits (dataSize wide)) :
    SailM Unit := do
  let final ← addPairLoop (esize := l.bits) l.lanes concat initial
  V_set d.val (dataSize wide) (Sail.BitVec.castWidth final.2.2)

private theorem addPairWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {wide : Bool} (l : Layout wide) (d : Fin 32) (concat : BitVec (2 * dataSize wide))
    (e1 e2 : BitVec l.bits) (seed : BitVec (dataSize wide)) (s : State) :
    addPairWrite l d concat (e1, e2, seed) s =
      V_set d.val (dataSize wide) (packed l (addPairLane l concat)) s := by
  have loop : addPairLoop (esize := l.bits) l.lanes concat (e1, e2, seed) =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) (e1, e2, seed)
        (addPairBody (esize := l.bits) concat)) (fun v => pure v) := rfl
  have run := rangeFold_run l.lanes (addPairBody (esize := l.bits) concat)
    (addPairStep l concat) (e1, e2, seed) s
    (fun i hi st => addPairBody_run l concat i hi st s)
  unfold addPairWrite
  simp only [loop, bind, EStateM.bind, run, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  have proj := fold_project (List.range' 0 l.lanes)
    (fun (a : PairAddAcc l.bits (dataSize wide)) => a.2.2)
    (fun st i => addPairStep l concat i st)
    (fun r i => VectorLanes.insert r i l.bits (addPairLane l concat i))
    (by intros; rfl) (e1, e2, seed)
  rw [proj]
  exact congrArg (fun v => V_set d.val (dataSize wide) v s)
    (shape_fold_packed (Shape.vector l) (addPairLane l concat) seed)

private noncomputable def addPairPhases {wide : Bool} (l : Layout wide) (d n m : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← ((do ((Sail.BitVec.castWidth) <$> (V_read n.val (dataSize wide)))) :
    SailM (BitVec (dataSize wide)))
  let b ← ((do ((Sail.BitVec.castWidth) <$> (V_read m.val (dataSize wide)))) :
    SailM (BitVec (dataSize wide)))
  let result ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 3937)
    (Sail.Int.toNatChecked ((dataSize wide) : Int))))) : SailM (BitVec (dataSize wide)))
  let concat : BitVec (2 * dataSize wide) := Sail.BitVec.castWidth (b +++ a)
  let e1 ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 3938)
    (Sail.Int.toNatChecked (l.bits : Int))))) : SailM (BitVec l.bits))
  let e2 ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 3939)
    (Sail.Int.toNatChecked (l.bits : Int))))) : SailM (BitVec l.bits))
  addPairWrite l d concat (e1, e2, result)

theorem addPairModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {wide : Bool} (l : Layout wide) (d n m : Fin 32) :
    VectorResult.ResultEquation (addPairModel l d n m)
      [3937, 3938, 3939] d (addPairValue l n m) := by
  change VectorResult.ResultEquation (addPairPhases l d n m)
    [3937, 3938, 3939] d (addPairValue l n m)
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp only [addPairPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [addPairPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, readV_run n (dataSize wide) (Shape.vector l).legal,
      readV_run m (dataSize wide) (Shape.vector l).legal, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq, addPairWrite_run,
      addPairValue, pairConcat, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithHalvingKernel
