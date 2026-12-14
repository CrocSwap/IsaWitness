/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# `FormsStep` for `VectorLogical.Not` (D934 / D937)

Proves the `__DecodeA64 = Prog.run` step equation for `NOT` (SIMD) using `SimdSegments` certified
routing + `SimdKit.vectorResultStep` + `RangeFold.Facts` + `VectorHalves.Facts`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalNot

def notCount (b : Bool) : Nat := if b then 16 else 8
def notSites : List Nat := [4673, 4674]
def notValue (wide : Bool) (n : Fin 32) (r : Regs) : BitVec (dataSize wide) :=
  ~~~SimdReg.readV n (dataSize wide) r

def notModel (wide : Bool) (d n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_not d.val (dataSize wide) (notCount wide) 8 n.val

private def byte {n : Nat} (v : BitVec n) (i : Nat) : BitVec 8 :=
  ~~~VectorLanes.element v i 8

private def stepByte {n : Nat} (v : BitVec n) (r : BitVec n) (i : Nat) : BitVec n :=
  VectorLanes.insert r i 8 (byte v i)

private theorem fold_exact [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {size count width : Nat} (fill : Nat → BitVec size)
    (sizePos : 0 < size) (covers : count * size = width) (source target : BitVec width)
    (bit_eq : ∀ j < count, ∀ i < size, (fill j).getLsbD i = target.getLsbD (j * size + i)) :
    (List.range' 0 count).foldl
      (fun r j => Sail.BitVec.updateSubrange' r (j * size) size (fill j)) source = target := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let lane := i / size
  have split : lane * size + i % size = i := by
    simpa [lane, Nat.mul_comm] using Nat.div_add_mod i size
  have offset : i % size < size := Nat.mod_lt _ sizePos
  have laneBound : lane < count := by
    by_cases lt : lane < count
    · exact lt
    have h : count * size ≤ lane * size := Nat.mul_le_mul_right size (by omega)
    omega
  have laneCover : ∃ j ∈ List.range' 0 count, j * size ≤ i ∧ i < j * size + size := by
    refine ⟨lane, ?_, by omega, by omega⟩
    exact List.mem_range'.mpr ⟨lane, laneBound, by simp⟩
  have loop (lanes : List Nat) (old : BitVec width)
      (valid : ∀ j ∈ lanes, j < count)
      (ok : old.getLsbD i = target.getLsbD i ∨
        ∃ j ∈ lanes, j * size ≤ i ∧ i < j * size + size) :
      (lanes.foldl (fun r j => Sail.BitVec.updateSubrange' r (j * size) size (fill j))
        old).getLsbD i = target.getLsbD i := by
    induction lanes generalizing old with
    | nil =>
      rcases ok with h | ⟨_, hj, _⟩
      · exact h
      · cases hj
    | cons j rest ih =>
      simp only [List.foldl_cons]
      apply ih
      · intro k hmem
        exact valid k (List.mem_cons_of_mem j hmem)
      · rw [hVH.getWrite _ _ _ _ hi]
        split
        · rename_i hit
          left
          rw [bit_eq j (valid _ List.mem_cons_self) _ (by omega)]
          congr 1
          omega
        · rename_i miss
          rcases ok with h | ⟨k, hk, hlo, hhi⟩
          · exact Or.inl h
          · rcases List.mem_cons.1 hk with rfl | hk
            · exact absurd ⟨hlo, hhi⟩ miss
            · exact Or.inr ⟨k, hk, hlo, hhi⟩
  exact loop (List.range' 0 count) source
    (fun j hj => by obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hj; omega) (Or.inr laneCover)

private theorem laneLo8 (lane : Nat) :
    Sail.Int.toNatChecked ((lane : Int) * (8 : Nat)) = lane * 8 := by
  have h : (0 : Int) ≤ (lane : Int) * (8 : Nat) := by omega
  simp only [Sail.Int.toNatChecked, Int.toNatChecked, h, ↓reduceIte]
  omega

private theorem laneHi8 (lane : Nat) :
    Sail.Int.toNatChecked ((lane : Int) * (8 : Nat) + (8 : Nat) - 1) = lane * 8 + 7 := by
  have h : (0 : Int) ≤ (lane : Int) * (8 : Nat) + (8 : Nat) - 1 := by omega
  simp only [Sail.Int.toNatChecked, Int.toNatChecked, h, ↓reduceIte]
  omega

private theorem byteInsert {n : Nat} (r : BitVec n) (i : Nat) (v : BitVec 8) :
    VectorLanes.insert r i 8 v = Sail.BitVec.updateSubrange' r (i * 8) 8 v := by
  have hlo : Sail.Int.toNatChecked ((i : Int) * (8 : Nat)) = i * 8 := laneLo8 i
  have hhi : Sail.Int.toNatChecked (((i : Int) + 1) * (8 : Nat) - 1) = i * 8 + 7 := by
    rw [Int.add_mul, Int.one_mul]; exact laneHi8 i
  unfold VectorLanes.insert Sail.BitVec.updateSubrange
  rw [hlo, hhi]
  have len : i * 8 + 7 - i * 8 + 1 = 8 := by omega
  exact (congrArg (fun k => Sail.BitVec.updateSubrange' r (i * 8) k
    (Sail.BitVec.castWidth v)) len).trans
    (congrArg (Sail.BitVec.updateSubrange' r (i * 8) 8) (Sail.BitVec.castWidth_eq v))

private theorem byteElement {n : Nat} (v : BitVec n) (i : Nat) :
    VectorLanes.element v i 8 = v.extractLsb' (i * 8) 8 := by
  have hlo : Sail.Int.toNatChecked ((i : Int) * (8 : Nat)) = i * 8 := laneLo8 i
  have hhi : Sail.Int.toNatChecked ((i : Int) * (8 : Nat) + (8 : Nat) - 1) = i * 8 + 7 :=
    laneHi8 i
  unfold VectorLanes.element Sail.BitVec.extractLsb BitVec.extractLsb
  rw [hlo, hhi]
  have len : i * 8 + 7 - i * 8 + 1 = 8 := by omega
  exact (congrArg (fun k => Sail.BitVec.castWidth (m := 8) (v.extractLsb' (i * 8) k)) len).trans
    (Sail.BitVec.castWidth_eq _)

private noncomputable def modelByte {n : Nat} (operand : BitVec n) (e : Int)
    (acc : BitVec 8 × BitVec n) : SailM (ForInStep (BitVec 8 × BitVec n)) := do
  let (_, result) := acc
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand e 8))) : SailM (BitVec 8))
    let element := (w__0 : BitVec 8)
    let w__1 ← ((do
      (Elem_set result e 8 (Sail.BitVec.castWidth (Complement.complement element)))) :
      SailM (BitVec n))
    let result := (w__1 : BitVec n)
    pure (element, result)
  pure (.yield next)

private theorem modelByte_run {n : Nat} (v : BitVec n) (c : Nat) (hc : c * 8 = n)
    (i : Nat) (hi : i < c) (acc : BitVec 8 × BitVec n) (s : State) :
    modelByte v i acc s = .ok (.yield (VectorLanes.element v i 8, stepByte v acc.2 i)) s := by
  have hb : (i + 1) * 8 ≤ n := by omega
  simp only [modelByte, stepByte, byte, bind, EStateM.bind, Functor.map, EStateM.map,
    pure, EStateM.pure, Sail.BitVec.castWidth_eq, element_run v i 8 hb, insert_run _ i 8 _ hb]

private noncomputable def modelLoop {datasize : Nat} (elements : Nat)
    (operand result : BitVec datasize) (element : BitVec 8) :
    SailM (BitVec 8 × BitVec datasize) :=
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Nat := Sail.Int.toNatChecked (elements -i 1)
    (do
      let mut loop_vars := (element, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element, result) := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand e 8))) :
            SailM (BitVec 8))
          let element := (w__0 : BitVec 8)
          let w__1 ← ((do
            (Elem_set result e 8 (Sail.BitVec.castWidth (Complement.complement element)))) :
            SailM (BitVec datasize))
          let result := (w__1 : BitVec datasize)
          pure (element, result)
      pure loop_vars)) : SailM (BitVec 8 × BitVec datasize))

private theorem modelLoop_run [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (wide : Bool) (v seed : BitVec (dataSize wide)) (seedByte : BitVec 8) (s : State) :
    modelLoop (notCount wide) v seed seedByte s = .ok
      ((List.range' 0 (notCount wide)).foldl (fun (a : BitVec 8 × BitVec (dataSize wide)) i =>
        (VectorLanes.element v i 8, stepByte v a.2 i)) (seedByte, seed)) s := by
  have hc : notCount wide * 8 = dataSize wide := by cases wide <;> rfl
  have run := rangeFold_run (notCount wide) (modelByte v)
      (fun i (a : BitVec 8 × BitVec (dataSize wide)) =>
        (VectorLanes.element v i 8, stepByte v a.2 i))
      (seedByte, seed) s
      (fun i hi a => modelByte_run v (notCount wide) hc i hi a s)
  cases wide with
  | false =>
    simp only [notCount, Bool.false_eq_true, ↓reduceIte] at run
    change EStateM.bind (forIn (m := SailM) (RangeFold.bounds 8) (seedByte, seed) (modelByte v))
      (fun a => pure a) s = _
    simp only [EStateM.bind, run, pure, EStateM.pure, notCount, Bool.false_eq_true, ↓reduceIte]
  | true =>
    simp only [notCount, ↓reduceIte] at run
    change EStateM.bind (forIn (m := SailM) (RangeFold.bounds 16) (seedByte, seed) (modelByte v))
      (fun a => pure a) s = _
    simp only [EStateM.bind, run, pure, EStateM.pure, notCount, Bool.false_eq_true, ↓reduceIte]

private theorem forgetByte {n : Nat} (v seed : BitVec n) (a : BitVec 8) (lanes : List Nat) :
    (lanes.foldl (fun (p : BitVec 8 × BitVec n) i =>
      (VectorLanes.element v i 8, stepByte v p.2 i)) (a, seed)).2 =
      lanes.foldl (stepByte v) seed := by
  induction lanes generalizing a seed with
  | nil => rfl
  | cons lane rest ih =>
    simp only [List.foldl_cons]
    exact ih (stepByte v seed lane) (VectorLanes.element v lane 8)

private theorem complement_fold [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    (wide : Bool) (v seed : BitVec (dataSize wide)) :
    (List.range' 0 (notCount wide)).foldl (stepByte v) seed = ~~~v := by
  have hc : notCount wide * 8 = dataSize wide := by cases wide <;> rfl
  have h : stepByte v = fun r i => Sail.BitVec.updateSubrange' r (i * 8) 8 (byte v i) :=
    funext fun r => funext fun i => byteInsert r i _
  rw [h]
  apply fold_exact (byte v) (by decide) hc
  intro lane hl i hi
  simp only [byte, byteElement, BitVec.getLsbD_not, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and, show lane * 8 + i < dataSize wide by omega]

private noncomputable def phases (wide : Bool) (d n : Fin 32) : SailM Unit := do
  let w := dataSize wide
  CheckFPAdvSIMDEnabled64 ()
  let operand ← ((do ((Sail.BitVec.castWidth) <$> (V_read n.val w))) : SailM (BitVec w))
  let seed ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4673)
    (Sail.Int.toNatChecked (w : Int))))) : SailM (BitVec w))
  let elt ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4674)
    (Sail.Int.toNatChecked ((8 : Nat) : Int))))) : SailM (BitVec 8))
  let out ← modelLoop (notCount wide) operand seed elt
  V_set d.val w (Sail.BitVec.castWidth out.2)

theorem notModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    (wide : Bool) (d n : Fin 32) :
    VectorResult.ResultEquation (notModel wide d n) notSites d (notValue wide n) := by
  change VectorResult.ResultEquation (phases wide d n) notSites d (notValue wide n)
  intro s
  have read (u : State) := readV_run n (dataSize wide) (dataSize_legal wide) u
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok unused u =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, read, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, modelLoop_run,
      forgetByte, complement_fold, notSites, notValue, BtiStep.bumpsState, List.foldl_cons,
      List.foldl_nil]

theorem step_not
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.not_advsimd_aarch64_instrs_vector_arithmetic_unary_not s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.not_advsimd_aarch64_instrs_vector_arithmetic_unary_not.mask =
      Form.not_advsimd_aarch64_instrs_vector_arithmetic_unary_not.value)
    (hq : fld word 30 1 = q) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.not_advsimd_aarch64_instrs_vector_arithmetic_unary_not.seeIndex r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (VectorResult.prog notSites ⟨rd.toNat, rd.isLt⟩
            (notValue (q == 1#1) ⟨rn.toNat, rn.isLt⟩))))).run s := by
  refine vectorResultStep ready hbti (dataSize_legal (q == 1#1)) ?_
    (notModel_run (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨34, by change 34 < 42; decide⟩
  have hp : word &&& 0xBFFFFC00#32 = 0x2E205800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none 707 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_not_advsimd_aarch64_instrs_vector_arithmetic_unary_not
    (fld word 0 5) (fld word 5 5) (fld word 30 1) _ = _
  rw [hrd, hrn, hq]
  by_cases hq1 : (q == 1#1) = true <;>
    simp (config := { decide := true }) only [
      decode_not_advsimd_aarch64_instrs_vector_arithmetic_unary_not,
      notModel, hq1, dataSize, notCount, ↓reduceIte, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind, Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg,
      Int.toNat_natCast] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalNot
