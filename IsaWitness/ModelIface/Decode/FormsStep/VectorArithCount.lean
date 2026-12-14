/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` CLS/CLZ/CNT (3 forms, mechanically ported; D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.CountOp
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithCount

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]


inductive CountMode where
  | sign
  | zero
  | set

def CountMode.compute (mode : CountMode) {esize : Nat} (value : BitVec esize) : Int :=
  match mode with
  | .sign => CountLeadingSignBits value
  | .zero => CountLeadingZeroBits value
  | .set => BitCount value

def CountMode.seedSite : CountMode → Nat
  | .sign | .zero => 4029
  | .set => 4054

def CountMode.counterSite : CountMode → Nat
  | .sign | .zero => 4030
  | .set => 4055

def countLane {w : Nat} (g : Shape w) (mode : CountMode) (operand : BitVec w) (i : Nat) : BitVec
    g.bits :=
  lowBits g.bits (mode.compute (element operand i g.bits))

def countValue {w : Nat} (g : Shape w) (mode : CountMode) (n : Fin 32) (r : Regs) : BitVec w :=
  g.packed (countLane g mode (readV n w r))

noncomputable def countModel {w : Nat} (g : Shape w) (mode : CountMode) (d n : Fin 32) : SailM
    Unit :=
  match mode with
  | .sign => execute_aarch64_instrs_vector_arithmetic_unary_clsz CountOp_CLS d.val w g.lanes
      g.bits n.val
  | .zero => execute_aarch64_instrs_vector_arithmetic_unary_clsz CountOp_CLZ d.val w g.lanes
      g.bits n.val
  | .set => execute_aarch64_instrs_vector_arithmetic_unary_cnt d.val w g.lanes g.bits n.val



private def countStep {w : Nat} (g : Shape w) (mode : CountMode) (operand : BitVec w)
    (acc : Int × BitVec w) (i : Nat) : Int × BitVec w :=
  (mode.compute (element operand i g.bits), insert acc.2 i g.bits (countLane g mode operand i))

private noncomputable def leadingBody {w size : Nat} (countop : CountOp) (operand : BitVec w)
    (i : Int) (acc : Int × BitVec w) : SailM (ForInStep (Int × BitVec w)) := do
  let (_, result) := acc
  let count ← (( do
    if ((BEq.beq countop CountOp_CLS) : Bool)
    then
      (do
        let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand i size)) ) : SailM
            (BitVec size) )
        let count : Int := ((CountLeadingSignBits w__0) : Int)
        (pure (count)))
    else
      (do
        let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand i size)) ) : SailM
            (BitVec size) )
        let count : Int := ((CountLeadingZeroBits w__1) : Int)
        (pure (count))) ) : SailM Int )
  let w__2 ← (( do
    (Elem_set result i size (Sail.BitVec.castWidth (integer_subrange count (size -i 1) 0)))
    ) : SailM (BitVec w) )
  let result := (w__2 : BitVec w)
  let next ← pure (count, result)
  pure (.yield next)

private noncomputable def popBody {w size : Nat} (operand : BitVec w)
    (i : Int) (acc : Int × BitVec w) : SailM (ForInStep (Int × BitVec w)) := do
  let (_, result) := acc
  let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand i size)) ) : SailM (BitVec
      size) )
  let count : Int := ((BitCount w__0) : Int)
  let w__1 ← (( do
    (Elem_set result i size (Sail.BitVec.castWidth (integer_subrange count (size -i 1) 0)))
    ) : SailM (BitVec w) )
  let result := (w__1 : BitVec w)
  let next ← pure (count, result)
  pure (.yield next)

private noncomputable def countBody {w size : Nat} (mode : CountMode) (operand : BitVec w)
    (i : Int) (acc : Int × BitVec w) : SailM (ForInStep (Int × BitVec w)) :=
  match mode with
  | .sign => leadingBody (size := size) CountOp_CLS operand i acc
  | .zero => leadingBody (size := size) CountOp_CLZ operand i acc
  | .set => popBody (size := size) operand i acc

private theorem countBody_run {w : Nat} (g : Shape w) (mode : CountMode) (operand : BitVec w)
    (i : Nat) (hi : i < g.lanes) (acc : Int × BitVec w) (s : State) :
    countBody (size := g.bits) mode operand i acc s = .ok (.yield (countStep g mode operand acc
        i)) s := by
  have inside := g.inBounds i hi
  have hcls : (CountOp_CLS == CountOp_CLS) = true := rfl
  have hclz : (CountOp_CLZ == CountOp_CLS) = false := rfl
  cases mode <;>
    simp only [countBody, leadingBody, popBody, countStep, countLane, CountMode.compute,
      lowBits, hcls, hclz, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, Functor.map,
          EStateM.map,
      element_run operand i g.bits inside, Sail.BitVec.castWidth_eq, insert_run acc.2 i g.bits _
          inside,
      pure, EStateM.pure] <;> rfl

private noncomputable def leadingLoop {datasize esize : Nat} (elements : Int) (countop : CountOp)
    (operand : BitVec datasize) (count : Int) (result : BitVec datasize) :
    SailM (Int × BitVec datasize) :=
  (( do
      let loop_e_lower : Nat := 0
      let loop_e_upper : Int := (elements -i 1)
      (do
        let mut loop_vars := (count, result)
        for e in [loop_e_lower:loop_e_upper:1]i do
          let (count, result) := loop_vars
          loop_vars ← do
            let count ← (( do
              if ((BEq.beq countop CountOp_CLS) : Bool)
              then
                (do
                  let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) :
                    SailM (BitVec esize) )
                  let count : Int := ((CountLeadingSignBits w__0) : Int)
                  (pure (count)))
              else
                (do
                  let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) :
                    SailM (BitVec esize) )
                  let count : Int := ((CountLeadingZeroBits w__1) : Int)
                  (pure (count))) ) : SailM Int )
            let w__2 ← (( do
              (Elem_set result e esize (Sail.BitVec.castWidth (integer_subrange count (esize -i 1)
                  0)))
              ) : SailM (BitVec datasize) )
            let result := (w__2 : (BitVec datasize))
            (pure ((count, result)))
        (pure loop_vars)) ) : SailM (Int × (BitVec datasize)) )

private noncomputable def popLoop {datasize esize : Nat} (elements : Nat)
    (operand : BitVec datasize) (count : Int) (result : BitVec datasize) :
    SailM (Int × BitVec datasize) :=
  (( do
      let loop_e_lower : Nat := 0
      let loop_e_upper : Nat := (Sail.Int.toNatChecked ((elements -i 1)))
      (do
        let mut loop_vars := (count, result)
        for e in [loop_e_lower:loop_e_upper:1]i do
          let (count, result) := loop_vars
          loop_vars ← do
            let w__0 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) : SailM
              (BitVec esize) )
            let count : Int := ((BitCount w__0) : Int)
            let w__1 ← (( do
              (Elem_set result e esize (Sail.BitVec.castWidth (integer_subrange count (esize -i 1)
                  0)))
              ) : SailM (BitVec datasize) )
            let result := (w__1 : (BitVec datasize))
            (pure ((count, result)))
        (pure loop_vars)) ) : SailM (Int × (BitVec datasize)) )

private noncomputable def countLoop {w : Nat} (g : Shape w) (mode : CountMode) (operand : BitVec w)
    (initial : Int) (seed : BitVec w) : SailM (Int × BitVec w) :=
  match mode with
  | .sign => leadingLoop (esize := g.bits) g.lanes CountOp_CLS operand initial seed
  | .zero => leadingLoop (esize := g.bits) g.lanes CountOp_CLZ operand initial seed
  | .set => popLoop (esize := g.bits) g.lanes operand initial seed

private theorem positiveLanes {w : Nat} (g : Shape w) : 0 < g.lanes := by
  by_cases zero : g.lanes = 0
  · have hw := g.covers
    simp only [zero, Nat.zero_mul] at hw
    have legal := g.legal
    simp [← hw, Width] at legal
  · omega

private theorem countLoop_as_fold {w : Nat} (g : Shape w) (mode : CountMode) (operand seed :
    BitVec w)
    (initial : Int) :
    countLoop g mode operand initial seed =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds g.lanes) (initial, seed)
        (countBody (size := g.bits) mode operand)) (fun v => pure v) := by
  have stop : ((Sail.Int.toNatChecked ((g.lanes : Int) - 1) : Nat) : Int) = (g.lanes : Int) - 1 :=
      by
    have hp := positiveLanes g
    rw [Sail.Int.toNatChecked_of_nonneg _ (by omega)]
    omega
  cases mode
  · rfl
  · rfl
  · unfold countLoop popLoop
    simp only [stop]
    rfl

private theorem countLoop_run {w : Nat} (g : Shape w) (mode : CountMode) (operand seed : BitVec w)
    (initial : Int) (s : State) :
    (do
      let out ← countLoop g mode operand initial seed
      pure out.2 : SailM (BitVec w)) s = .ok (g.packed (countLane g mode operand)) s := by
  simp only [countLoop_as_fold, bind, EStateM.bind,
    v10RangeFoldRun _ _ _ (countBody_run g mode operand), pure, EStateM.pure]
  have h := fold_project (List.range' 0 g.lanes) Prod.snd (countStep g mode operand)
    (fun acc i => insert acc i g.bits (countLane g mode operand i)) (fun _ _ => rfl) (initial, seed)
  exact congrArg (fun v => EStateM.Result.ok v s) (h.trans (shape_fold_packed g _ seed))


private noncomputable def countWrite {w : Nat} (g : Shape w) (mode : CountMode) (d : Fin 32)
    (operand seed : BitVec w) (initial : Int) : SailM Unit := do
  let out ← countLoop g mode operand initial seed
  V_set d.val w (Sail.BitVec.castWidth out.2)

private theorem countWrite_run {w : Nat} (g : Shape w) (mode : CountMode) (d : Fin 32)
    (operand seed : BitVec w) (initial : Int) (s : State) :
    countWrite g mode d operand seed initial s = V_set d.val w (g.packed (countLane g mode
        operand)) s := by
  have h := countLoop_run g mode operand seed initial s
  cases ran : countLoop g mode operand initial seed s with
  | error e t =>
    simp only [bind, EStateM.bind, ran] at h
    cases h
  | ok result t =>
    simp only [bind, EStateM.bind, ran, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    obtain ⟨value, same⟩ := h
    subst t
    simp only [countWrite, bind, EStateM.bind, ran, Sail.BitVec.castWidth_eq, value]

private noncomputable def countPhases {w : Nat} (g : Shape w) (mode : CountMode) (d n : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let operand ← Sail.BitVec.castWidth (m := w) <$> V_read n.val w
  let seed ← (( do
    (Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← PreSail.occLabel mode.seedSite)
      (Sail.Int.toNatChecked (w : Int))) ) : SailM (BitVec w) )
  let initial ← (( do (undefined_int_at (← PreSail.occLabel mode.counterSite) ()) ) : SailM Int )
  countWrite g mode d operand seed initial

private theorem countPhases_eq {w : Nat} (g : Shape w) (mode : CountMode) (d n : Fin 32) :
    countModel g mode d n = countPhases g mode d n := by
  cases mode <;> rfl

theorem countModel_run {w : Nat} (g : Shape w) (mode : CountMode) (d n : Fin 32) :
    VectorResult.ResultEquation (countModel g mode d n) [mode.seedSite, mode.counterSite]
      d (countValue g mode n) := by
  intro s
  rw [countPhases_eq]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [countPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [countPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, read, occLabel_run, PreSail.undefined_bitvector_at,
          PreSail.undefined_int_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      Sail.BitVec.castWidth_eq, countWrite_run, countValue, BtiStep.bumpsState,
      List.foldl_cons, List.foldl_nil] <;> rfl



def countShape (mode : CountMode) (wide : Bool) (size : BitVec 2) : Option (Shape (dataSize wide))
    :=
  match mode with
  | .set => if size == 0#2 then some (.vector (.byte wide)) else none
  | .sign | .zero =>
    if size == 3#2 then none else Option.map Shape.vector (Layout.fromEncoding size wide)

def countResult (mode : CountMode) (size : BitVec 2) (q : BitVec 1) (n : Fin 32) (r : Regs) :
    BitVec (dataSize (q == 1#1)) :=
  match countShape mode (q == 1#1) size with
  | none => 0
  | some g => countValue g mode n r

def countProg (mode : CountMode) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  if (countShape mode (q == 1#1) size).isSome then
    VectorResult.prog [mode.seedSite, mode.counterSite] d (countResult mode size q n)
  else .raise (fun _ => .Error_Undefined ())

private noncomputable def countModelFor (mode : CountMode) (size : BitVec 2) (q : BitVec 1)
    (d n : Fin 32) : SailM Unit :=
  match countShape mode (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some g => countModel g mode d n

private theorem countModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (mode : CountMode) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    countModelFor mode size q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (countProg mode size q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : countShape mode (q == 1#1) size with
  | none => simp only [countModelFor, countProg, h, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]; rfl
  | some g =>
    simp only [countModelFor, countProg, h, Option.isSome_some, ↓reduceIte]
    have hval : countResult mode size q n = countValue g mode n := by funext r; simp only
        [countResult, h]
    rw [hval]
    exact hVR.result_run g.legal (countModel_run g mode d n) _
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
theorem step_cls {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz
      = Form.value
      Form.cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (countProg .sign size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (countModelFor_run ready .sign size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨0, by change 0 < 41; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x0E204800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 125 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz,
      countModelFor, countShape, countModel, Layout.fromEncoding, Layout.bits, Layout.lanes,
      Layout.pairs, Shape.bits, Shape.lanes, dataSize, Option.map, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_clz {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz
      = Form.value
      Form.clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (countProg .zero size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (countModelFor_run ready .zero size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨1, by change 1 < 41; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x2E204800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 126 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz,
      countModelFor, countShape, countModel, Layout.fromEncoding, Layout.bits, Layout.lanes,
      Layout.pairs, Shape.bits, Shape.lanes, dataSize, Option.map, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_cnt {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt
      = Form.value
      Form.cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (countProg .set size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (countModelFor_run ready .set size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨24, by change 24 < 41; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x0E205800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 152 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt,
      countModelFor, countShape, countModel, Layout.fromEncoding, Layout.bits, Layout.lanes,
      Layout.pairs, Shape.bits, Shape.lanes, dataSize, Option.map, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl


end IsaWitness.ModelIface.Decode.FormsStep.VectorArithCount
