/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` SMAXV/SMINV/UMAXV/UMINV (4 forms, ported; D937 / D969)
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

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduceMax

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact (Shape.vector (.byte false)).legal
  · exact (Shape.vector .doubleword).legal


def extremumLane {wide : Bool} (l : Layout wide) (min unsigned : Bool)
    (operand : BitVec (dataSize wide)) (best : Int) (i : Nat) : Int :=
  let value := extendedLane unsigned (element operand i l.bits)
  if min then Min.min best value else Max.max best value

def foldExtremum {wide : Bool} (l : Layout wide) (min unsigned : Bool) (operand : BitVec (dataSize
    wide))
    (initial : Int) : Int :=
  (List.range' 1 (l.lanes - 1)).foldl (extremumLane l min unsigned operand) initial

def extremumValue {wide : Bool} (l : Layout wide) (min unsigned : Bool) (n : Fin 32) (r : Regs) :
    BitVec l.bits :=
  let operand := readV n (dataSize wide) r
  lowBits l.bits (foldExtremum l min unsigned operand (extendedLane unsigned (element operand 0
      l.bits)))

noncomputable def extremumModel {wide : Bool} (l : Layout wide) (min unsigned : Bool) (d n : Fin
    32) : SailM Unit :=
  execute_aarch64_instrs_vector_reduce_int_max d.val (dataSize wide) l.lanes l.bits min n.val
      unsigned

abbrev maximumValue {wide : Bool} (l : Layout wide) :=
  extremumValue l false true

noncomputable abbrev maximumModel {wide : Bool} (l : Layout wide) :=
  extremumModel l false true



private noncomputable def extremumBody {w : Nat} (min is_unsigned : Bool) (esize : Nat) (operand :
    BitVec w)
    (i : Int) (previous : Int × Int) : SailM (ForInStep (Int × Int)) := do
  let (_, maxmin) := previous
  let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand i esize)) ) : SailM
    (BitVec esize) )
  let w__2 ← (( do (asl_Int w__1 is_unsigned) ) : SailM Int )
  let element : Int := (w__2 : Int)
  let maxmin : Int :=
    if (min : Bool)
    then (Min.min maxmin element)
    else (Max.max maxmin element)
  pure (.yield (element, maxmin))

private def extremumStep {wide : Bool} (l : Layout wide) (min unsigned : Bool) (operand : BitVec
    (dataSize wide))
    (i : Nat) (prior : Int × Int) : Int × Int :=
  let value := extendedLane unsigned (element operand i l.bits)
  (value, extremumLane l min unsigned operand prior.2 i)

private theorem extremumBody_run {wide : Bool} (l : Layout wide) (min unsigned : Bool)
    (operand : BitVec (dataSize wide)) (i : Nat) (hi : i < l.lanes) (b : Int × Int) (s : State) :
    extremumBody min unsigned l.bits operand i b s = .ok (.yield (extremumStep l min unsigned
        operand i b)) s := by
  obtain ⟨_, _⟩ := b
  simp only [extremumBody, extremumStep, extremumLane, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand i l.bits (l.srcBound i hi), Sail.BitVec.castWidth_eq,
    extendedLane_run l.width_pos, pure, EStateM.pure] <;> rfl

private noncomputable def extremumLoop {w : Nat} (min is_unsigned : Bool) (elements : Int) (esize
    : Nat)
    (operand : BitVec w) (initial : Int × Int) : SailM (Int × Int) :=
  let (element, maxmin) := initial
  (( do
      let loop_e_lower : Nat := 1
      let loop_e_upper : Int := (elements -i 1)
      (do
        let mut loop_vars := (element, maxmin)
        for e in [loop_e_lower:loop_e_upper:1]i do
          let (element, maxmin) := loop_vars
          loop_vars ← do
            let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) : SailM
              (BitVec esize) )
            let w__2 ← (( do (asl_Int w__1 is_unsigned) ) : SailM Int )
            let element : Int := (w__2 : Int)
            let maxmin : Int :=
              if (min : Bool)
              then (Min.min maxmin element)
              else (Max.max maxmin element)
            (pure ((element, maxmin)))
        (pure loop_vars)) ) : SailM (Int × Int) )

private theorem extremumLoop_run {wide : Bool} (l : Layout wide) (min unsigned : Bool)
    (operand : BitVec (dataSize wide)) (prior initial : Int) (s : State) :
    extremumLoop min unsigned l.lanes l.bits operand (prior, initial) s =
      .ok ((List.range' 1 (l.lanes - 1)).foldl (fun b i => extremumStep l min unsigned operand i
          b) (prior, initial)) s := by
  have count := pairLaneCount_pos l
  have same : RangeFold.boundsFrom 1 (l.lanes - 1) =
      ({ start := 1, stop := (l.lanes : Int) - 1, step := 1 } : IntRange) := by
    unfold RangeFold.boundsFrom
    congr 1
    omega
  change EStateM.bind (forIn (m := SailM)
    ({ start := 1, stop := (l.lanes : Int) - 1, step := 1 } : IntRange)
    (prior, initial) (extremumBody min unsigned l.bits operand)) (fun v => pure v) s = _
  rw [← same]
  have h := v10RangeFoldFrom 1 (l.lanes - 1) (extremumBody min unsigned l.bits operand)
      (extremumStep l min unsigned operand)
    (fun i _ hi b t => extremumBody_run l min unsigned operand i (by omega) b t) (prior, initial) s
  simp only [EStateM.bind, h, pure, EStateM.pure]

private theorem projection {wide : Bool} (l : Layout wide) (min unsigned : Bool) (operand : BitVec
    (dataSize wide))
    (prior initial : Int) :
    ((List.range' 1 (l.lanes - 1)).foldl (fun b i => extremumStep l min unsigned operand i b)
        (prior, initial)).2 =
      foldExtremum l min unsigned operand initial :=
  fold_project (List.range' 1 (l.lanes - 1)) Prod.snd
    (fun b i => extremumStep l min unsigned operand i b) (extremumLane l min unsigned operand)
        (fun _ _ => rfl) (prior, initial)


private noncomputable def phases {wide : Bool} (l : Layout wide) (min unsigned : Bool) (d nReg :
    Fin 32) : SailM Unit := do
  let datasize := dataSize wide
  let esize := l.bits
  let n := nReg.val
  let is_unsigned := unsigned
  (CheckFPAdvSIMDEnabled64 ())
  let operand ← (( do ((Sail.BitVec.castWidth ) <$> (V_read n datasize)) ) : SailM
    (BitVec datasize) )
  let element ← (( do (undefined_int_at (← PreSail.occLabel 4829) ()) ) : SailM Int )
  let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand 0 esize)) ) : SailM
    (BitVec esize) )
  let maxmin ← (( do (asl_Int w__0 is_unsigned) ) : SailM Int )
  let (_, best) ← extremumLoop min unsigned l.lanes esize operand (element, maxmin)
  V_set d.val esize (Sail.BitVec.castWidth (integer_subrange best (esize -i 1) 0))

theorem extremumModel_run {wide : Bool} (l : Layout wide) (min unsigned : Bool) (d n : Fin 32) :
    VectorResult.ResultEquation (extremumModel l min unsigned d n) [4829] d (extremumValue l min
        unsigned n) := by
  intro s
  have phases_eq : extremumModel l min unsigned d n = phases l min unsigned d n := rfl
  rw [phases_eq]
  have read (t : State) := readV_run n (dataSize wide) (dataSize_legal wide) t
  have first (v : BitVec (dataSize wide)) (t : State) :
      Elem_read v 0 l.bits t = .ok (element v 0 l.bits) t :=
    element_run v 0 l.bits (l.srcBound 0 (pairLaneCount_pos l)) t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
      EStateM.map, read, first, Sail.BitVec.castWidth_eq, extendedLane_run l.width_pos,
      occLabel_run, PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, extremumLoop_run, projection, extremumValue, lowBits,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl


theorem maximumModel_run {wide : Bool} (l : Layout wide) (d n : Fin 32) :
    VectorResult.ResultEquation (maximumModel l d n) [4829] d (maximumValue l n) :=
  extremumModel_run l false true d n



def reduceMaxProg (min uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match reduceLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [4829] d (extremumValue l min uns n)

private noncomputable def reduceMaxModelFor (min uns : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n : Fin 32) : SailM Unit :=
  match reduceLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => extremumModel l min uns d n

private theorem reduceWidth {wide : Bool} (l : Layout wide) : SimdReg.Width l.bits := by
  cases l with
  | byte _ => exact .inl rfl
  | half _ => exact .inr (.inl rfl)
  | word _ => exact .inr (.inr (.inl rfl))
  | doubleword => exact .inr (.inr (.inr (.inl rfl)))

private theorem reduceMaxModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (min uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    reduceMaxModelFor min uns size q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (reduceMaxProg min uns size q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : reduceLayout (q == 1#1) size with
  | none => simp only [reduceMaxModelFor, reduceMaxProg, h]; rfl
  | some l =>
    simp only [reduceMaxModelFor, reduceMaxProg, h]
    exact hVR.result_run (reduceWidth l) (extremumModel_run l min uns d n) _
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
theorem step_smaxv {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.smaxv_advsimd_aarch64_instrs_vector_reduce_int_max s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.smaxv_advsimd_aarch64_instrs_vector_reduce_int_max
      = Form.value
      Form.smaxv_advsimd_aarch64_instrs_vector_reduce_int_max)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.smaxv_advsimd_aarch64_instrs_vector_reduce_int_max)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (reduceMaxProg false false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (reduceMaxModelFor_run ready false false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨0, by change 0 < 34; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x0E30A800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 842 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 16 1 = 0#1 := sliceOfMask (lo := 16) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_smaxv_advsimd_aarch64_instrs_vector_reduce_int_max
    (fld word 0 5) (fld word 5 5) (fld word 16 1) (fld word 22 2) (fld word 29 1) (fld word 30 1)
        _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_smaxv_advsimd_aarch64_instrs_vector_reduce_int_max,
      reduceMaxModelFor, reduceLayout, extremumModel, Layout.bits, Layout.lanes, Layout.pairs,
      dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_sminv {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sminv_advsimd_aarch64_instrs_vector_reduce_int_max s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sminv_advsimd_aarch64_instrs_vector_reduce_int_max
      = Form.value
      Form.sminv_advsimd_aarch64_instrs_vector_reduce_int_max)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sminv_advsimd_aarch64_instrs_vector_reduce_int_max)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (reduceMaxProg true false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (reduceMaxModelFor_run ready true false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨1, by change 1 < 34; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x0E31A800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 843 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 16 1 = 1#1 := sliceOfMask (lo := 16) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_sminv_advsimd_aarch64_instrs_vector_reduce_int_max
    (fld word 0 5) (fld word 5 5) (fld word 16 1) (fld word 22 2) (fld word 29 1) (fld word 30 1)
        _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_sminv_advsimd_aarch64_instrs_vector_reduce_int_max,
      reduceMaxModelFor, reduceLayout, extremumModel, Layout.bits, Layout.lanes, Layout.pairs,
      dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_umaxv {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.umaxv_advsimd_aarch64_instrs_vector_reduce_int_max s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.umaxv_advsimd_aarch64_instrs_vector_reduce_int_max
      = Form.value
      Form.umaxv_advsimd_aarch64_instrs_vector_reduce_int_max)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.umaxv_advsimd_aarch64_instrs_vector_reduce_int_max)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (reduceMaxProg false true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (reduceMaxModelFor_run ready false true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨2, by change 2 < 34; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x2E30A800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 844 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 16 1 = 0#1 := sliceOfMask (lo := 16) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_umaxv_advsimd_aarch64_instrs_vector_reduce_int_max
    (fld word 0 5) (fld word 5 5) (fld word 16 1) (fld word 22 2) (fld word 29 1) (fld word 30 1)
        _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_umaxv_advsimd_aarch64_instrs_vector_reduce_int_max,
      reduceMaxModelFor, reduceLayout, extremumModel, Layout.bits, Layout.lanes, Layout.pairs,
      dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_uminv {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.uminv_advsimd_aarch64_instrs_vector_reduce_int_max s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.uminv_advsimd_aarch64_instrs_vector_reduce_int_max
      = Form.value
      Form.uminv_advsimd_aarch64_instrs_vector_reduce_int_max)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.uminv_advsimd_aarch64_instrs_vector_reduce_int_max)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (reduceMaxProg true true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (reduceMaxModelFor_run ready true true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨3, by change 3 < 34; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x2E31A800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 845 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 16 1 = 1#1 := sliceOfMask (lo := 16) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_uminv_advsimd_aarch64_instrs_vector_reduce_int_max
    (fld word 0 5) (fld word 5 5) (fld word 16 1) (fld word 22 2) (fld word 29 1) (fld word 30 1)
        _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uminv_advsimd_aarch64_instrs_vector_reduce_int_max,
      reduceMaxModelFor, reduceLayout, extremumModel, Layout.bits, Layout.lanes, Layout.pairs,
      dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl


end IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduceMax
