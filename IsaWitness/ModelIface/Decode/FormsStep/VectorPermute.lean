/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermuteExt
public import IsaWitness.ModelIface.Decode.FixedBits
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# `FormsStep` for `VectorPermute` (`Trn1/2`, `Uzp1/2`, `Zip1/2`) (D934 / D937)

Proves the `__DecodeA64 = Prog.run` step equations for all 6 lane-permutation forms (`Trn1`,
`Trn2`, `Uzp1`, `Uzp2`, `Zip1`, `Zip2`) using `SimdSegments.decodeCertified` + `SimdKit.eodStep` +
`RangeFold.Facts` + `VectorHalves.Facts` + `VectorResult.Facts`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermuteExt
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorPermute

/-! ## Layout, mode, and pure lane-permutation math (matching `Forms.VectorPermute`) -/

inductive Layout : Bool → Type where
  | byte (wide : Bool) : Layout wide
  | half (wide : Bool) : Layout wide
  | word (wide : Bool) : Layout wide
  | doubleword : Layout true

namespace Layout
def bits {wide : Bool} : Layout wide → Nat
  | .byte _ => 8
  | .half _ => 16
  | .word _ => 32
  | .doubleword => 64

def pairs {wide : Bool} (l : Layout wide) : Nat := dataSize wide / l.bits / 2
def lanes {wide : Bool} (l : Layout wide) : Nat := 2 * l.pairs

def fromEncoding (size : BitVec 2) (wide : Bool) : Option (Layout wide) :=
  match size.toNat with
  | 0 => some (.byte wide)
  | 1 => some (.half wide)
  | 2 => some (.word wide)
  | _ => match wide with
         | false => none
         | true => some .doubleword

theorem width_pos {wide : Bool} (l : Layout wide) : 0 < l.bits := by cases l <;> simp [bits]

theorem covers {wide : Bool} (l : Layout wide) : l.lanes * l.bits = dataSize wide := by
  cases l
  case doubleword => decide
  all_goals cases wide <;> decide

theorem srcBound {wide : Bool} (l : Layout wide) (i : Nat) (hi : i < l.lanes) :
    (i + 1) * l.bits ≤ dataSize wide := by
  rw [← l.covers]
  exact Nat.mul_le_mul_right _ hi

theorem pairBound {wide : Bool} (l : Layout wide) (p : Nat) (hp : p < l.pairs) (high : Bool) :
    2 * p + high.toNat < l.lanes := by
  cases high <;> simp [lanes, Bool.toNat] <;> omega

theorem zipBound {wide : Bool} (l : Layout wide) (p : Nat) (hp : p < l.pairs) (high : Bool) :
    high.toNat * l.pairs + p < l.lanes := by
  cases high <;> simp [lanes, Bool.toNat] <;> omega

theorem unzipBound {wide : Bool} (l : Layout wide) (i : Nat) (hi : i < l.lanes) (high : Bool) :
    (2 * i + high.toNat + 1) * l.bits ≤ dataSize wide * 2 := by
  rw [← l.covers, Nat.mul_right_comm]
  apply Nat.mul_le_mul_right
  cases high <;> simp [Bool.toNat] <;> omega

end Layout

inductive Mode where
  | transpose
  | unzip
  | zip

def sites (mode : Mode) : List Nat :=
  match mode with
  | .transpose => [5020]
  | .unzip => [5029]
  | .zip => [5032]

def site (mode : Mode) : Nat :=
  match mode with
  | .transpose => 5020
  | .unzip => 5029
  | .zip => 5032

def packed {wide : Bool} (l : Layout wide) (fill : Nat → BitVec l.bits) :
    BitVec (dataSize wide) :=
  (List.range' 0 l.lanes).foldl (fun r j => VectorLanes.insert r j l.bits (fill j)) 0

def sourceLane {wide : Bool} (isZip : Bool) (l : Layout wide) (high : Bool) (p : Nat) : Nat :=
  if isZip then high.toNat * l.pairs + p else 2 * p + high.toNat

def pairLane {wide : Bool} (isZip : Bool) (l : Layout wide) (high : Bool)
    (a b : BitVec (dataSize wide)) (out : Nat) : BitVec l.bits :=
  let input := sourceLane isZip l high (out / 2)
  VectorLanes.element (if out % 2 = 0 then a else b) input l.bits

def unzipLane {wide : Bool} (l : Layout wide) (high : Bool)
    (a b : BitVec (dataSize wide)) (out : Nat) : BitVec l.bits :=
  VectorLanes.element (joined a b) (2 * out + high.toNat) l.bits

def math {wide : Bool} (mode : Mode) (l : Layout wide) (high : Bool)
    (a b : BitVec (dataSize wide)) : BitVec (dataSize wide) :=
  match mode with
  | .transpose => packed l (pairLane false l high a b)
  | .zip => packed l (pairLane true l high a b)
  | .unzip => packed l (unzipLane l high a b)

def permValue {wide : Bool} (mode : Mode) (l : Layout wide) (high : Bool) (n m : Fin 32)
    (r : Regs) : BitVec (dataSize wide) :=
  math mode l high (SimdReg.readV n _ r) (SimdReg.readV m _ r)

def permResult (mode : Mode) (high : Bool) (size : BitVec 2) (q : BitVec 1)
    (n m : Fin 32) (r : Regs) : BitVec (dataSize (q == 1#1)) :=
  match Layout.fromEncoding size (q == 1#1) with
  | none => 0
  | some l => permValue mode l high n m r

def permProg (mode : Mode) (high : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    Prog :=
  if (Layout.fromEncoding size (q == 1#1)).isSome then
    VectorResult.prog (sites mode) d (permResult mode high size q n m)
  else .raise (fun _ => .Error_Undefined ())

/-! ## Loop equivalence kernel (proved ONCE for all 6 forms) -/

private theorem laneLo (lane size : Nat) :
    Sail.Int.toNatChecked ((lane : Int) * (size : Int)) = lane * size := by
  have h : (0 : Int) ≤ (lane : Int) * (size : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  simp only [Sail.Int.toNatChecked, Int.toNatChecked, h, ↓reduceIte]
  exact_mod_cast Int.toNat_natCast (lane * size)

private theorem laneHi (lane size : Nat) (pos : 0 < size) :
    Sail.Int.toNatChecked ((lane : Int) * (size : Int) + (size : Int) - 1) =
      lane * size + size - 1 := by
  have hmul : (0 : Int) ≤ (lane : Int) * (size : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have h : (0 : Int) ≤ (lane : Int) * (size : Int) + (size : Int) - 1 := by omega
  simp only [Sail.Int.toNatChecked, Int.toNatChecked, h, ↓reduceIte]
  have heq : (lane : Int) * (size : Int) + (size : Int) - 1 =
      ((lane * size + size - 1 : Nat) : Int) := by
    have : lane * size + size ≥ 1 := by omega
    omega
  rw [heq]; exact Int.toNat_natCast _

private theorem insert_aligned {width : Nat} (v : BitVec width) (lane size : Nat) (pos : 0 < size)
    (word : BitVec size) :
    VectorLanes.insert v lane size word =
      Sail.BitVec.updateSubrange' v (lane * size) size word := by
  have hlo : Sail.Int.toNatChecked ((lane : Int) * (size : Nat)) = lane * size := laneLo lane size
  have hhi : Sail.Int.toNatChecked (((lane : Int) + 1) * (size : Nat) - 1) =
      lane * size + size - 1 := by
    rw [Int.add_mul, Int.one_mul]; exact laneHi lane size pos
  unfold VectorLanes.insert Sail.BitVec.updateSubrange
  rw [hlo, hhi]
  have len : lane * size + size - 1 - lane * size + 1 = size := by omega
  exact (congrArg (fun k => Sail.BitVec.updateSubrange' v (lane * size) k
    (Sail.BitVec.castWidth word)) len).trans
    (congrArg (Sail.BitVec.updateSubrange' v (lane * size) size) (Sail.BitVec.castWidth_eq word))

private theorem fold_seed [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {size count width : Nat} (fill : Nat → BitVec size)
    (sizePos : 0 < size) (covers : count * size = width) (seed1 seed2 : BitVec width) :
    (List.range' 0 count).foldl
      (fun r j => Sail.BitVec.updateSubrange' r (j * size) size (fill j)) seed1 =
    (List.range' 0 count).foldl
      (fun r j => Sail.BitVec.updateSubrange' r (j * size) size (fill j)) seed2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  let lane := i / size
  have split : lane * size + i % size = i := by
    simpa [lane, Nat.mul_comm] using Nat.div_add_mod i size
  have offset : i % size < size := Nat.mod_lt _ sizePos
  have laneBound : lane < count := by
    by_cases lt : lane < count
    · exact lt
    have h : count * size ≤ lane * size := Nat.mul_le_mul_right size (by omega)
    omega
  have loop (lanes : List Nat) (a b : BitVec width)
      (ok : a.getLsbD i = b.getLsbD i ∨ ∃ j ∈ lanes, j * size ≤ i ∧ i < j * size + size) :
      (lanes.foldl (fun r j => Sail.BitVec.updateSubrange' r (j * size) size (fill j))
        a).getLsbD i =
      (lanes.foldl (fun r j => Sail.BitVec.updateSubrange' r (j * size) size (fill j))
        b).getLsbD i := by
    induction lanes generalizing a b with
    | nil =>
      rcases ok with h | ⟨_, hj, _⟩
      · exact h
      · cases hj
    | cons j rest ih =>
      simp only [List.foldl_cons]
      apply ih
      rw [hVH.getWrite _ _ _ _ hi, hVH.getWrite _ _ _ _ hi]
      split
      · exact Or.inl rfl
      · rename_i miss
        rcases ok with h | ⟨k, hk, hlo, hhi⟩
        · exact Or.inl h
        · rcases List.mem_cons.1 hk with rfl | hk
          · exact absurd ⟨hlo, hhi⟩ miss
          · exact Or.inr ⟨k, hk, hlo, hhi⟩
  exact loop (List.range' 0 count) seed1 seed2
    (Or.inr ⟨lane, List.mem_range'.mpr ⟨lane, laneBound, by simp⟩, by omega, by omega⟩)

private theorem fold_pairs {α : Type} (step : α → Nat → α) (count start : Nat) (init : α) :
    (List.range' start count).foldl (fun acc j => step (step acc (2 * j)) (2 * j + 1)) init =
      (List.range' (2 * start) (2 * count)).foldl step init := by
  induction count generalizing start init with
  | zero => rfl
  | succ count ih =>
    rw [List.range'_succ, List.foldl_cons, ih]
    have two : 2 * (start + 1) = 2 * start + 1 + 1 := by omega
    have countTwo : 2 * (count + 1) = (2 * count + 1) + 1 := by omega
    rw [two, countTwo, List.range'_succ, List.foldl_cons, List.range'_succ, List.foldl_cons]

private theorem fold_packed [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {wide : Bool} (l : Layout wide) (fill : Nat → BitVec l.bits)
    (seed : BitVec (dataSize wide)) :
    (List.range' 0 l.lanes).foldl (fun r j => VectorLanes.insert r j l.bits (fill j)) seed =
      packed l fill := by
  have update : (fun r j => VectorLanes.insert (w := dataSize wide) r j l.bits (fill j)) =
      fun r j => Sail.BitVec.updateSubrange' r (j * l.bits) l.bits (fill j) :=
    funext fun r => funext fun j => insert_aligned r j l.bits l.width_pos (fill j)
  rw [packed, update]
  exact fold_seed fill l.width_pos l.covers seed 0

private noncomputable def modelPair {datasize : Nat} (esize : Nat)
    (operand1 operand2 : BitVec datasize) (input : Int → Int) (p : Int)
    (result : BitVec datasize) : SailM (ForInStep (BitVec datasize)) := do
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand1 (input p) esize))) :
      SailM (BitVec esize))
    let w__1 ← ((do (Elem_set result ((2 *i p) +i 0) esize (Sail.BitVec.castWidth w__0))) :
      SailM (BitVec datasize))
    let result := (w__1 : BitVec datasize)
    let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand2 (input p) esize))) :
      SailM (BitVec esize))
    (Elem_set result ((2 *i p) +i 1) esize (Sail.BitVec.castWidth w__2))
  pure (.yield next)

private noncomputable def modelSingle {datasize : Nat} (esize part : Nat)
    (zipped : BitVec (datasize * 2)) (e : Int) (result : BitVec datasize) :
    SailM (ForInStep (BitVec datasize)) := do
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read zipped ((2 *i e) +i part) esize))) :
      SailM (BitVec esize))
    (Elem_set result e esize (Sail.BitVec.castWidth w__0))
  pure (.yield next)

private theorem modelPair_run (isZip : Bool) {wide : Bool} (l : Layout wide) (high : Bool)
    (a b : BitVec (dataSize wide)) (input : Int → Int)
    (bridge : ∀ p : Nat, input p = (sourceLane isZip l high p : Int))
    (p : Nat) (hp : p < l.pairs) (r : BitVec (dataSize wide)) (s : State) :
    modelPair l.bits a b input p r s = .ok (.yield
      (VectorLanes.insert (VectorLanes.insert r (2 * p) l.bits (pairLane isZip l high a b (2 * p)))
        (2 * p + 1) l.bits (pairLane isZip l high a b (2 * p + 1)))) s := by
  have ep0 : ((2 * p : Nat) : Int) = 2 * (p : Int) + 0 := by omega
  have ep1 : ((2 * p + 1 : Nat) : Int) = 2 * (p : Int) + 1 := by omega
  have hIn : sourceLane isZip l high p < l.lanes := by
    cases isZip
    · exact l.pairBound p hp high
    · exact l.zipBound p hp high
  have hInput := l.srcBound _ hIn
  have hOut0 := l.srcBound (2 * p) (by simp [Layout.lanes]; omega)
  have hOut1 := l.srcBound (2 * p + 1) (by simp [Layout.lanes]; omega)
  have first : pairLane isZip l high a b (2 * p) =
      VectorLanes.element a (sourceLane isZip l high p) l.bits := by simp [pairLane]
  have second : pairLane isZip l high a b (2 * p + 1) =
      VectorLanes.element b (sourceLane isZip l high p) l.bits := by
    have div : (2 * p + 1) / 2 = p := by omega
    have mod : (2 * p + 1) % 2 = 1 := by omega
    simp [pairLane, div, mod]
  rw [first, second]
  simp only [modelPair, bind, EStateM.bind, pure, EStateM.pure, Functor.map, EStateM.map,
    Sail.BitVec.castWidth_eq, bridge, ← ep0, ← ep1, element_run a _ _ hInput,
    element_run b _ _ hInput, insert_run r _ _ _ hOut0, insert_run _ _ _ _ hOut1]

private theorem modelSingle_run {wide : Bool} (l : Layout wide) (high : Bool)
    (a b : BitVec (dataSize wide)) (i : Nat) (hi : i < l.lanes)
    (r : BitVec (dataSize wide)) (s : State) :
    modelSingle l.bits high.toNat (joined a b) i r s = .ok (.yield
      (VectorLanes.insert r i l.bits (unzipLane l high a b i))) s := by
  have es : ((2 * i + high.toNat : Nat) : Int) = 2 * (i : Int) + high.toNat := by omega
  have hs := l.unzipBound i hi high
  have ho := l.srcBound i hi
  simp only [modelSingle, bind, EStateM.bind, pure, EStateM.pure, Functor.map, EStateM.map,
    Sail.BitVec.castWidth_eq, unzipLane, ← es, element_run _ _ _ hs, insert_run r i _ _ ho]

private noncomputable def permModel {wide : Bool} (mode : Mode) (l : Layout wide) (high : Bool)
    (d n m : Fin 32) : SailM Unit :=
  match mode with
  | .transpose => execute_aarch64_instrs_vector_transfer_vector_permute_transpose d.val
      (dataSize wide) l.bits m.val n.val l.pairs high.toNat
  | .unzip => execute_aarch64_instrs_vector_transfer_vector_permute_unzip d.val
      (dataSize wide) l.lanes l.bits m.val n.val high.toNat
  | .zip => execute_aarch64_instrs_vector_transfer_vector_permute_zip d.val
      (dataSize wide) l.bits m.val n.val l.pairs high.toNat

private noncomputable def permModelFor (mode : Mode) (high : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match Layout.fromEncoding size (q == 1#1) with
  | none => sailThrow (.Error_Undefined ())
  | some l => permModel mode l high d n m

private noncomputable def transposeLoop {datasize : Nat} (esize part : Nat) (pairs : Int)
    (operand1 operand2 result : BitVec datasize) : SailM (BitVec datasize) :=
  ((do
    let loop_p_lower : Nat := 0
    let loop_p_upper : Int := (pairs -i 1)
    (do
      let mut loop_vars := result
      for p in [loop_p_lower:loop_p_upper:1]i do
        let result := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$>
            (Elem_read operand1 ((2 *i p) +i part) esize))) : SailM (BitVec esize))
          let w__1 ← ((do (Elem_set result ((2 *i p) +i 0) esize (Sail.BitVec.castWidth w__0))) :
            SailM (BitVec datasize))
          let result := (w__1 : BitVec datasize)
          let w__2 ← ((do ((Sail.BitVec.castWidth) <$>
            (Elem_read operand2 ((2 *i p) +i part) esize))) : SailM (BitVec esize))
          (Elem_set result ((2 *i p) +i 1) esize (Sail.BitVec.castWidth w__2))
      pure loop_vars)) : SailM (BitVec datasize))

private noncomputable def unzipLoop {datasize : Nat} (esize part : Nat) (elements : Int)
    (zipped result : BitVec datasize) (z : BitVec (datasize * 2)) : SailM (BitVec datasize) :=
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := result
      for e in [loop_e_lower:loop_e_upper:1]i do
        let result := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read z ((2 *i e) +i part) esize))) :
            SailM (BitVec esize))
          (Elem_set result e esize (Sail.BitVec.castWidth w__0))
      pure loop_vars)) : SailM (BitVec datasize))

private noncomputable def zipLoop {datasize : Nat} (esize : Nat) (pairs base : Int)
    (operand1 operand2 result : BitVec datasize) : SailM (BitVec datasize) :=
  ((do
    let loop_p_lower : Nat := 0
    let loop_p_upper : Int := (pairs -i 1)
    (do
      let mut loop_vars := result
      for p in [loop_p_lower:loop_p_upper:1]i do
        let result := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand1 (base +i p) esize))) :
            SailM (BitVec esize))
          let w__1 ← ((do (Elem_set result ((2 *i p) +i 0) esize (Sail.BitVec.castWidth w__0))) :
            SailM (BitVec datasize))
          let result := (w__1 : BitVec datasize)
          let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand2 (base +i p) esize))) :
            SailM (BitVec esize))
          (Elem_set result ((2 *i p) +i 1) esize (Sail.BitVec.castWidth w__2))
      pure loop_vars)) : SailM (BitVec datasize))

private theorem transposeLoop_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {wide : Bool} (l : Layout wide) (high : Bool) (a b seed : BitVec (dataSize wide)) (s : State) :
    transposeLoop l.bits high.toNat l.pairs a b seed s = .ok (math .transpose l high a b) s := by
  let input := fun p : Int => 2 * p + (high.toNat : Int)
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds l.pairs) seed (modelPair l.bits a b input))
    (fun v => pure v) s = _
  have bridge (p : Nat) : input p = (sourceLane false l high p : Int) := by
    simp [input, sourceLane]
  have hloop := rangeFold_run l.pairs (modelPair l.bits a b input)
    (fun p r => VectorLanes.insert
      (VectorLanes.insert r (2 * p) l.bits (pairLane false l high a b (2 * p)))
      (2 * p + 1) l.bits (pairLane false l high a b (2 * p + 1)))
    seed s (fun p hp r => modelPair_run false l high a b input bridge p hp r s)
  simp only [EStateM.bind, hloop, pure, EStateM.pure]
  let put := fun (r : BitVec (dataSize wide)) j =>
    VectorLanes.insert r j l.bits (pairLane false l high a b j)
  change EStateM.Result.ok (ε := Error exception)
    ((List.range' 0 l.pairs).foldl (fun r j => put (put r (2 * j)) (2 * j + 1)) seed) s =
    EStateM.Result.ok (packed l (pairLane false l high a b)) s
  rw [fold_pairs put l.pairs 0]
  exact congrArg (fun v => EStateM.Result.ok v s) (fold_packed l (pairLane false l high a b) seed)

private theorem unzipLoop_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {wide : Bool} (l : Layout wide) (high : Bool) (a b seed : BitVec (dataSize wide)) (s : State) :
    unzipLoop l.bits high.toNat l.lanes seed seed (joined a b) s =
      .ok (math .unzip l high a b) s := by
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds l.lanes) seed
      (modelSingle l.bits high.toNat (joined a b)))
    (fun v => pure v) s = _
  have hloop := rangeFold_run l.lanes (modelSingle l.bits high.toNat (joined a b))
    (fun i r => VectorLanes.insert r i l.bits (unzipLane l high a b i))
    seed s (fun i hi r => modelSingle_run l high a b i hi r s)
  simp only [EStateM.bind, hloop, pure, EStateM.pure, math, fold_packed]

private theorem zipLoop_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {wide : Bool} (l : Layout wide) (high : Bool) (a b seed : BitVec (dataSize wide)) (s : State) :
    zipLoop l.bits l.pairs ((high.toNat : Int) * l.pairs) a b seed s =
      .ok (math .zip l high a b) s := by
  let input := fun p : Int => (high.toNat : Int) * l.pairs + p
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds l.pairs) seed (modelPair l.bits a b input))
    (fun v => pure v) s = _
  have bridge (p : Nat) : input p = (sourceLane true l high p : Int) := by
    simp [input, sourceLane]
  have hloop := rangeFold_run l.pairs (modelPair l.bits a b input)
    (fun p r => VectorLanes.insert
      (VectorLanes.insert r (2 * p) l.bits (pairLane true l high a b (2 * p)))
      (2 * p + 1) l.bits (pairLane true l high a b (2 * p + 1)))
    seed s (fun p hp r => modelPair_run true l high a b input bridge p hp r s)
  simp only [EStateM.bind, hloop, pure, EStateM.pure]
  let put := fun (r : BitVec (dataSize wide)) j =>
    VectorLanes.insert r j l.bits (pairLane true l high a b j)
  change EStateM.Result.ok (ε := Error exception)
    ((List.range' 0 l.pairs).foldl (fun r j => put (put r (2 * j)) (2 * j + 1)) seed) s =
    EStateM.Result.ok (packed l (pairLane true l high a b)) s
  rw [fold_pairs put l.pairs 0]
  exact congrArg (fun v => EStateM.Result.ok v s) (fold_packed l (pairLane true l high a b) seed)

private noncomputable def permPhases {wide : Bool} (mode : Mode) (l : Layout wide) (high : Bool)
    (d n m : Fin 32) : SailM Unit := do
  let width := dataSize wide
  CheckFPAdvSIMDEnabled64 ()
  let a ← ((do ((Sail.BitVec.castWidth) <$> (V_read n.val width))) : SailM (BitVec width))
  let b ← ((do ((Sail.BitVec.castWidth) <$> (V_read m.val width))) : SailM (BitVec width))
  let seed ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at
    (← PreSail.occLabel (site mode)) (Sail.Int.toNatChecked (width : Int))))) :
    SailM (BitVec width))
  let out ← match mode with
    | .transpose => transposeLoop l.bits high.toNat l.pairs a b seed
    | .unzip => unzipLoop l.bits high.toNat l.lanes seed seed (joined a b)
    | .zip => zipLoop l.bits l.pairs ((high.toNat : Int) * l.pairs) a b seed
  V_set d.val width (Sail.BitVec.castWidth out)

private theorem permModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {wide : Bool} (mode : Mode) (l : Layout wide) (high : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (permModel mode l high d n m) (sites mode) d
      (permValue mode l high n m) := by
  have heq : permModel mode l high d n m = permPhases mode l high d n m := by cases mode <;> rfl
  rw [heq]
  intro s
  have read (i : Fin 32) (u : State) := readV_run i (dataSize wide) (dataSize_legal wide) u
  have draw s' : BtiStep.bumpsState (sites mode) s' = bumpState (site mode) s' := by
    cases mode <;> rfl
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [permPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok unused u =>
    cases mode <;>
      simp only [permPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, read,
        occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
        MonadStateOf.get, EStateM.get, pure, EStateM.pure, Functor.map, EStateM.map,
        Sail.BitVec.castWidth_eq, transposeLoop_run, unzipLoop_run, zipLoop_run, draw,
        permValue] <;> rfl

private theorem permModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (mode : Mode) (high : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    permModelFor mode high size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (permProg mode high size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hlay : Layout.fromEncoding size (q == 1#1) with
  | none =>
    simp only [permModelFor, permProg, hlay, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  | some l =>
    simp only [permModelFor, permProg, hlay, Option.isSome_some, ↓reduceIte]
    have hval : permResult mode high size q n m = permValue mode l high n m := by
      funext r; simp only [permResult, hlay]
    rw [hval]
    exact hVR.result_run (dataSize_legal (q == 1#1)) (permModel_run mode l high d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem bit1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have h : x.toNat < 2 := x.isLt
  have : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases this with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

private theorem bit2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have h : x.toNat < 4 := x.isLt
  have xs : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases xs with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

/-! ## Step theorems for all 6 permutation forms (`Trn1/2`, `Uzp1/2`, `Zip1/2`) -/

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

theorem step_trn1 {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose.mask =
      Form.trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (permProg .transpose false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
            ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (permModelFor_run ready .transpose false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨27, by change 27 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E002800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 1013 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hpart : fld word 14 1 = 0#1 := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  change decode_trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose
    (fld word 0 5) (fld word 5 5) (fld word 14 1) (fld word 16 5) (fld word 22 2)
    (fld word 30 1) _ = _
  rw [hrd, hrn, hpart, hrm, hsz, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose,
      permModelFor, Layout.fromEncoding, permModel, Layout.bits, Layout.pairs, Layout.lanes,
      dataSize, Bool.toNat, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_trn2 {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose.mask =
      Form.trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (permProg .transpose true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
            ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (permModelFor_run ready .transpose true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨28, by change 28 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E006800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 1014 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hpart : fld word 14 1 = 1#1 := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  change decode_trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose
    (fld word 0 5) (fld word 5 5) (fld word 14 1) (fld word 16 5) (fld word 22 2)
    (fld word 30 1) _ = _
  rw [hrd, hrn, hpart, hrm, hsz, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose,
      permModelFor, Layout.fromEncoding, permModel, Layout.bits, Layout.pairs, Layout.lanes,
      dataSize, Bool.toNat, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_uzp1 {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip.mask =
      Form.uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (permProg .unzip false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
            ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (permModelFor_run ready .unzip false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨33, by change 33 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E001800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 1026 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hpart : fld word 14 1 = 0#1 := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  change decode_uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip
    (fld word 0 5) (fld word 5 5) (fld word 14 1) (fld word 16 5) (fld word 22 2)
    (fld word 30 1) _ = _
  rw [hrd, hrn, hpart, hrm, hsz, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip,
      permModelFor, Layout.fromEncoding, permModel, Layout.bits, Layout.pairs, Layout.lanes,
      dataSize, Bool.toNat, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_uzp2 {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip.mask =
      Form.uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (permProg .unzip true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
            ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (permModelFor_run ready .unzip true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨34, by change 34 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E005800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 1027 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hpart : fld word 14 1 = 1#1 := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  change decode_uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip
    (fld word 0 5) (fld word 5 5) (fld word 14 1) (fld word 16 5) (fld word 22 2)
    (fld word 30 1) _ = _
  rw [hrd, hrn, hpart, hrm, hsz, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip,
      permModelFor, Layout.fromEncoding, permModel, Layout.bits, Layout.pairs, Layout.lanes,
      dataSize, Bool.toNat, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_zip1 {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip.mask =
      Form.zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (permProg .zip false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
            ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (permModelFor_run ready .zip false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 15 < segs.length := by change 15 < 16; decide
  let arm := segs[15].get ⟨1, by change 1 < 3; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E003800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 15 hseg none 1035 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hpart : fld word 14 1 = 0#1 := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  change decode_zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip
    (fld word 0 5) (fld word 5 5) (fld word 14 1) (fld word 16 5) (fld word 22 2)
    (fld word 30 1) _ = _
  rw [hrd, hrn, hpart, hrm, hsz, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip,
      permModelFor, Layout.fromEncoding, permModel, Layout.bits, Layout.pairs, Layout.lanes,
      dataSize, Bool.toNat, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_zip2 {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip.mask =
      Form.zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (permProg .zip true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
            ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (permModelFor_run ready .zip true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 15 < segs.length := by change 15 < 16; decide
  let arm := segs[15].get ⟨2, by change 2 < 3; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E007800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 15 hseg none 1036 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hpart : fld word 14 1 = 1#1 := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  change decode_zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip
    (fld word 0 5) (fld word 5 5) (fld word 14 1) (fld word 16 5) (fld word 22 2)
    (fld word 30 1) _ = _
  rw [hrd, hrn, hpart, hrm, hsz, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip,
      permModelFor, Layout.fromEncoding, permModel, Layout.bits, Layout.pairs, Layout.lanes,
      dataSize, Bool.toNat, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
