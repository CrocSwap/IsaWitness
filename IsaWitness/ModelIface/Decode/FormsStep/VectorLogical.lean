/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorLogical` register forms (D934 / D937)

Proves the `__DecodeA64 = Prog.run` step equations for the 8 two-source register vector logical
forms (`And`, `BicReg`, `Orn`, `OrrReg`, `Bif`, `Bit`, `Bsl`, `Eor`) using `SimdSegments` certified
routing + `SimdKit.vectorResultStep` (no per-form binding files).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorLogical

/-! ## Family-level definitions (matching `Forms.VectorLogical` definitionally) -/

inductive MaskOp where
  | and
  | or
  deriving DecidableEq

def MaskOp.model : MaskOp → LogicalOp
  | .and => .LogicalOp_AND
  | .or => .LogicalOp_ORR

def dataSize (wide : Bool) : Nat := if wide then 128 else 64

theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide <;> simp [SimdReg.Width, dataSize]

def maskSites : List Nat := [3956]

def maskValue (op : MaskOp) (invert wide : Bool) (n m : Fin 32) (r : Regs) :
    BitVec (dataSize wide) :=
  let o1 := SimdReg.readV n (dataSize wide) r
  let o2 := SimdReg.readV m (dataSize wide) r
  let o2' := if invert then ~~~o2 else o2
  match op with
  | .and => o1 &&& o2'
  | .or => o1 ||| o2'

def maskModel (op : MaskOp) (invert wide : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr
    d.val (dataSize wide) invert m.val n.val op.model

def bitSites : List Nat := [3997, 3998, 3999]

def bitValue (op : VBitOp) (wide : Bool) (d n m : Fin 32) (r : Regs) :
    BitVec (dataSize wide) :=
  let o1 := SimdReg.readV n (dataSize wide) r
  let o2 := SimdReg.readV m (dataSize wide) r
  let o3 := SimdReg.readV d (dataSize wide) r
  match op with
  | .VBitOp_VEOR => o2 ^^^ o1
  | .VBitOp_VBSL => o2 ^^^ ((o2 ^^^ o1) &&& o3)
  | .VBitOp_VBIT => o3 ^^^ ((o3 ^^^ o1) &&& o2)
  | .VBitOp_VBIF => o3 ^^^ ((o3 ^^^ o1) &&& ~~~o2)

def bitModel (op : VBitOp) (wide : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor
    d.val (dataSize wide) m.val n.val op

/-! ## Family-level `ResultEquation` kernels (proved ONCE for all 8 forms) -/

theorem maskModel_run (op : MaskOp) (invert wide : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (maskModel op invert wide d n m) maskSites d
      (maskValue op invert wide n m) := by
  intro s
  have read (i : Fin 32) (u : State) := readV_run i (dataSize wide) (dataSize_legal wide) u
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp [maskModel, CheckFPAdvSIMDEnabled64,
      execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr,
      bind, EStateM.bind, checked]
  | ok unused u =>
    cases op <;>
      simp only [maskModel, CheckFPAdvSIMDEnabled64,
        execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, bind, EStateM.bind,
        checked, Functor.map, EStateM.map, read, occLabel_run,
        PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
        EStateM.get, pure, EStateM.pure,
        Sail.BitVec.castWidth_eq, MaskOp.model, maskValue, maskSites, BtiStep.bumpsState,
        List.foldl_cons, List.foldl_nil] <;> rfl

private theorem sail_mask_identity {n : Nat} (x : BitVec n) :
    (BitVec.zero n ^^^ x) &&& sail_ones n = x := by
  simp only [sail_ones, Sail.BitVec.castWidth_eq, BitVec.zero_eq, BitVec.zero_xor]
  change x &&& ~~~(0#n) = x
  simp only [BitVec.not_zero, BitVec.and_allOnes]

theorem bitModel_run (op : VBitOp) (wide : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (bitModel op wide d n m) bitSites d
      (bitValue op wide d n m) := by
  intro s
  have read (i : Fin 32) (u : State) := readV_run i (dataSize wide) (dataSize_legal wide) u
  have regs (site : Nat) (u : State) : (bumpState site u).regs = u.regs := rfl
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp [bitModel, CheckFPAdvSIMDEnabled64,
      execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor,
      bind, EStateM.bind, checked]
  | ok unused u =>
    cases op <;>
      simp only [bitModel, CheckFPAdvSIMDEnabled64,
        execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, bind, EStateM.bind,
        checked, Functor.map, EStateM.map, read, occLabel_run,
        PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
        EStateM.get, pure, EStateM.pure,
        Sail.BitVec.castWidth_eq, bitValue, bitSites, BtiStep.bumpsState,
        List.foldl_cons, List.foldl_nil, regs, Ones, Zeros, sail_mask_identity]

/-! ## Step theorems for the 4 mask-op forms (`And`, `BicReg`, `Orn`, `OrrReg`) -/

private theorem hwidth_eq (b : Bool) :
    Sail.Int.toNatChecked (if b then 128 else 64) = dataSize b := by
  cases b <;> decide

private theorem castReg_eq (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by
  simp

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]

theorem step_and {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr.mask =
      Form.and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr.value)
    (hq : fld word 30 1 = q) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (VectorResult.prog maskSites ⟨rd.toNat, rd.isLt⟩
            (maskValue .and false (q == 1#1) ⟨rn.toNat, rn.isLt⟩
              ⟨rm.toNat, rm.isLt⟩))))).run s := by
  refine vectorResultStep ready hbti (dataSize_legal (q == 1#1)) ?_
    (maskModel_run .and false (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨19, by change 19 < 39; decide⟩
  have hp : word &&& 0xBFE0FC00#32 = 0x0E201C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 44 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hopc : fld word 22 2 = 0#2 := sliceOfMask (lo := 22) (len := 2) hp (by decide)
  change decode_and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hopc, hq]
  have hinvert : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#2) 0]) == 1#1) = false := by
    decide
  have hop : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#2) 1]) == 1#1) = false := by
    decide
  simp (config := { decide := true }) only [
    decode_and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr,
    hinvert, hop, maskModel, hwidth_eq, castReg_eq, MaskOp.model, BtiStep.bumpsState,
    List.foldl_nil, bind, EStateM.bind, pure, EStateM.pure, BitVec.reduceBEq, ↓reduceIte,
    Bool.false_eq_true] <;> rfl

theorem step_bicReg {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr.mask =
      Form.bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr.value)
    (hq : fld word 30 1 = q) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
      Form.bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr.seeIndex
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (VectorResult.prog maskSites ⟨rd.toNat, rd.isLt⟩
            (maskValue .and true (q == 1#1) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))))).run s := by
  refine vectorResultStep ready hbti (dataSize_legal (q == 1#1)) ?_
    (maskModel_run .and true (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨20, by change 20 < 39; decide⟩
  have hp : word &&& 0xBFE0FC00#32 = 0x0E601C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 45 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hopc : fld word 22 2 = 1#2 := sliceOfMask (lo := 22) (len := 2) hp (by decide)
  change decode_bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hopc, hq]
  have hinvert : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#2) 0]) == 1#1) = true := by
    decide
  have hop : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (1#2) 1]) == 1#1) = false := by
    decide
  simp (config := { decide := true }) only [
    decode_bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr,
    hinvert, hop, maskModel, hwidth_eq, castReg_eq, MaskOp.model, BtiStep.bumpsState,
    List.foldl_nil, bind, EStateM.bind, pure, EStateM.pure, BitVec.reduceBEq, ↓reduceIte,
    Bool.false_eq_true] <;> rfl

theorem step_orn {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr.mask =
      Form.orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr.value)
    (hq : fld word 30 1 = q) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (VectorResult.prog maskSites ⟨rd.toNat, rd.isLt⟩
            (maskValue .or true (q == 1#1) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))))).run s := by
  refine vectorResultStep ready hbti (dataSize_legal (q == 1#1)) ?_
    (maskModel_run .or true (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨21, by change 21 < 39; decide⟩
  have hp : word &&& 0xBFE0FC00#32 = 0x0EE01C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 46 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hopc : fld word 22 2 = 3#2 := sliceOfMask (lo := 22) (len := 2) hp (by decide)
  change decode_orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hopc, hq]
  have hinvert : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2) 0]) == 1#1) = true := by
    decide
  have hop : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (3#2) 1]) == 1#1) = true := by
    decide
  simp (config := { decide := true }) only [
    decode_orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr,
    hinvert, hop, maskModel, hwidth_eq, castReg_eq, MaskOp.model, BtiStep.bumpsState,
    List.foldl_nil, bind, EStateM.bind, pure, EStateM.pure, BitVec.reduceBEq, ↓reduceIte,
    Bool.false_eq_true] <;> rfl

theorem step_orrReg {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr.mask =
      Form.orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr.value)
    (hq : fld word 30 1 = q) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
      Form.orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr.seeIndex
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (VectorResult.prog maskSites ⟨rd.toNat, rd.isLt⟩
            (maskValue .or false (q == 1#1) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))))).run s := by
  refine vectorResultStep ready hbti (dataSize_legal (q == 1#1)) ?_
    (maskModel_run .or false (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨22, by change 22 < 39; decide⟩
  have hp : word &&& 0xBFE0FC00#32 = 0x0EA01C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 47 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hopc : fld word 22 2 = 2#2 := sliceOfMask (lo := 22) (len := 2) hp (by decide)
  change decode_orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hopc, hq]
  have hinvert : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (2#2) 0]) == 1#1) = false := by
    decide
  have hop : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (2#2) 1]) == 1#1) = true := by
    decide
  simp (config := { decide := true }) only [
    decode_orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr,
    hinvert, hop, maskModel, hwidth_eq, castReg_eq, MaskOp.model, BtiStep.bumpsState,
    List.foldl_nil, bind, EStateM.bind, pure, EStateM.pure, BitVec.reduceBEq, ↓reduceIte,
    Bool.false_eq_true] <;> rfl

/-! ## Step theorems for the 4 bit-op forms (`Bif`, `Bit`, `Bsl`, `Eor`) -/

private theorem drawVBitOp (site : Nat) (s : State) :
    ∃ a, (match PreSail.occLabel site s with
      | .ok x u => undefined_VBitOp x () u
      | .error e u => .error e u) =
      .ok a (bumpState site s) := ⟨_, rfl⟩

theorem step_bif {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor.mask =
      Form.bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor.value)
    (hq : fld word 30 1 = q) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [4000] (EodCases.eodW bti
          (VectorResult.prog bitSites ⟨rd.toNat, rd.isLt⟩
            (bitValue .VBitOp_VBIF (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
              ⟨rm.toNat, rm.isLt⟩))))).run s := by
  refine vectorResultStep ready hbti (dataSize_legal (q == 1#1)) ?_
    (bitModel_run .VBitOp_VBIF (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨35, by change 35 < 39; decide⟩
  have hp : word &&& 0xBFE0FC00#32 = 0x2EE01C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 86 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hopc : fld word 22 2 = 3#2 := sliceOfMask (lo := 22) (len := 2) hp (by decide)
  change decode_bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hopc, hq]
  obtain ⟨_, hchoice⟩ := drawVBitOp 4000 { s with regs := Register.SEE.set 86 s.regs }
  simp (config := { decide := true }) only [
    decode_bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor,
    hchoice, bitModel, hwidth_eq, castReg_eq, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
    bind, EStateM.bind, pure, EStateM.pure, BitVec.reduceBEq, ↓reduceIte,
    Bool.false_eq_true] <;> rfl

theorem step_bit {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor.mask =
      Form.bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor.value)
    (hq : fld word 30 1 = q) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [4001] (EodCases.eodW bti
          (VectorResult.prog bitSites ⟨rd.toNat, rd.isLt⟩
            (bitValue .VBitOp_VBIT (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
              ⟨rm.toNat, rm.isLt⟩))))).run s := by
  refine vectorResultStep ready hbti (dataSize_legal (q == 1#1)) ?_
    (bitModel_run .VBitOp_VBIT (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨36, by change 36 < 39; decide⟩
  have hp : word &&& 0xBFE0FC00#32 = 0x2EA01C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 87 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hopc : fld word 22 2 = 2#2 := sliceOfMask (lo := 22) (len := 2) hp (by decide)
  change decode_bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hopc, hq]
  obtain ⟨_, hchoice⟩ := drawVBitOp 4001 { s with regs := Register.SEE.set 87 s.regs }
  simp (config := { decide := true }) only [
    decode_bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor,
    hchoice, bitModel, hwidth_eq, castReg_eq, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
    bind, EStateM.bind, pure, EStateM.pure, BitVec.reduceBEq, ↓reduceIte,
    Bool.false_eq_true] <;> rfl

theorem step_bsl {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor.mask =
      Form.bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor.value)
    (hq : fld word 30 1 = q) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [4002] (EodCases.eodW bti
          (VectorResult.prog bitSites ⟨rd.toNat, rd.isLt⟩
            (bitValue .VBitOp_VBSL (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
              ⟨rm.toNat, rm.isLt⟩))))).run s := by
  refine vectorResultStep ready hbti (dataSize_legal (q == 1#1)) ?_
    (bitModel_run .VBitOp_VBSL (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨37, by change 37 < 39; decide⟩
  have hp : word &&& 0xBFE0FC00#32 = 0x2E601C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 88 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hopc : fld word 22 2 = 1#2 := sliceOfMask (lo := 22) (len := 2) hp (by decide)
  change decode_bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hopc, hq]
  obtain ⟨_, hchoice⟩ := drawVBitOp 4002 { s with regs := Register.SEE.set 88 s.regs }
  simp (config := { decide := true }) only [
    decode_bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor,
    hchoice, bitModel, hwidth_eq, castReg_eq, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
    bind, EStateM.bind, pure, EStateM.pure, BitVec.reduceBEq, ↓reduceIte,
    Bool.false_eq_true] <;> rfl

theorem step_eor {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor.mask =
      Form.eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor.value)
    (hq : fld word 30 1 = q) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [4003] (EodCases.eodW bti
          (VectorResult.prog bitSites ⟨rd.toNat, rd.isLt⟩
            (bitValue .VBitOp_VEOR (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
              ⟨rm.toNat, rm.isLt⟩))))).run s := by
  refine vectorResultStep ready hbti (dataSize_legal (q == 1#1)) ?_
    (bitModel_run .VBitOp_VEOR (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨38, by change 38 < 39; decide⟩
  have hp : word &&& 0xBFE0FC00#32 = 0x2E201C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 89 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hopc : fld word 22 2 = 0#2 := sliceOfMask (lo := 22) (len := 2) hp (by decide)
  change decode_eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hopc, hq]
  obtain ⟨_, hchoice⟩ := drawVBitOp 4003 { s with regs := Register.SEE.set 89 s.regs }
  simp (config := { decide := true }) only [
    decode_eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor,
    hchoice, bitModel, hwidth_eq, castReg_eq, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
    bind, EStateM.bind, pure, EStateM.pure, BitVec.reduceBEq, ↓reduceIte,
    Bool.false_eq_true] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
