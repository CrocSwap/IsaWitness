#!/usr/bin/env python3
"""D937 generator for FormsStep.VectorArithCompareReg (12 reg-compare forms: S01 arms 10..21)."""
import re

form_txt = open("IsaWitness/Base/Interface/Form.lean").read()
s01_txt = open("IsaWitness/ModelIface/Decode/Interface/SimdSegments/S01.lean").read()

# Parse Form.lean rows
form_rows = {}
for m in re.finditer(
    r'\|\s*\.«([^»]+)»\s*=>\s*⟨"[^"]+",\s*(0x[0-9A-Fa-f]+#32),\s*(0x[0-9A-Fa-f]+#32),\s*(-?\d+),',
    form_txt.replace("\\\n      ", ""),
):
    form_rows[m.group(1)] = (m.group(2), m.group(3), int(m.group(4)))

# The 12 reg-compare forms (S01 arms 10..21)
SPECS = [
    # (thm_name, form_ctor, arm_idx, scalar, kind, b1, b2, u_val, op_bit)
    # kind = "bitwise": (andTest = b1), kind = "ordered": (cmpEq = b1, isUnsigned = b2)
    ("step_cmeqRegScalar", "cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd", 10, True, "bitwise", "false", None, "1#1", None),
    ("step_cmeqRegVector", "cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd", 11, False, "bitwise", "false", None, "1#1", None),
    ("step_cmtstScalar", "cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd", 12, True, "bitwise", "true", None, "0#1", None),
    ("step_cmtstVector", "cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd", 13, False, "bitwise", "true", None, "0#1", None),
    ("step_cmgeRegScalar", "cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd", 14, True, "ordered", "true", "false", "0#1", "1#1"),
    ("step_cmgeRegVector", "cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd", 15, False, "ordered", "true", "false", "0#1", "1#1"),
    ("step_cmgtRegScalar", "cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd", 16, True, "ordered", "false", "false", "0#1", "0#1"),
    ("step_cmgtRegVector", "cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd", 17, False, "ordered", "false", "false", "0#1", "0#1"),
    ("step_cmhiScalar", "cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd", 18, True, "ordered", "false", "true", "1#1", "0#1"),
    ("step_cmhiVector", "cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd", 19, False, "ordered", "false", "true", "1#1", "0#1"),
    ("step_cmhsScalar", "cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd", 20, True, "ordered", "true", "true", "1#1", "1#1"),
    ("step_cmhsVector", "cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd", 21, False, "ordered", "true", "true", "1#1", "1#1"),
]

out = ["""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` register comparisons (12 forms, generated; D934 / D937)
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

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareReg

def bitwiseResult (scalar andTest : Bool) (size : BitVec 2) (q : BitVec 1) (n m : Fin 32)
    (r : Regs) : BitVec (shapeWidth scalar (q == 1#1)) :=
  match shapeOf scalar (q == 1#1) size with
  | none => 0
  | some g => bitwiseShapeValue g andTest n m r

def bitwiseProg (scalar andTest : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  if (shapeOf scalar (q == 1#1) size).isSome then
    VectorResult.prog [4043, 4044, 4045, 4046] d (bitwiseResult scalar andTest size q n m)
  else .raise (fun _ => .Error_Undefined ())

def orderedResult (scalar cmpEq isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (n m : Fin 32) (r : Regs) : BitVec (shapeWidth scalar (q == 1#1)) :=
  match shapeOf scalar (q == 1#1) size with
  | none => 0
  | some g => orderedShapeValue g cmpEq isUnsigned n m r

def orderedProg (scalar cmpEq isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : Prog :=
  if (shapeOf scalar (q == 1#1) size).isSome then
    VectorResult.prog [4047, 4048, 4049, 4050] d
      (orderedResult scalar cmpEq isUnsigned size q n m)
  else .raise (fun _ => .Error_Undefined ())

private noncomputable def bitwiseModelFor (scalar andTest : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : SailM Unit :=
  match shapeOf scalar (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some g => bitwiseShapeModel g andTest d n m

private noncomputable def orderedModelFor (scalar cmpEq isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match shapeOf scalar (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some g => orderedShapeModel g cmpEq isUnsigned d n m

private theorem bitwiseModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (scalar andTest : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    bitwiseModelFor scalar andTest size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (bitwiseProg scalar andTest size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : shapeOf scalar (q == 1#1) size with
  | none =>
    simp only [bitwiseModelFor, bitwiseProg, hsh, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]; rfl
  | some g =>
    simp only [bitwiseModelFor, bitwiseProg, hsh, Option.isSome_some, ↓reduceIte]
    have hval : bitwiseResult scalar andTest size q n m = bitwiseShapeValue g andTest n m := by
      funext r; simp only [bitwiseResult, hsh]
    rw [hval]
    exact hVR.result_run g.legal (bitwiseShapeModel_run g andTest d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem orderedModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (scalar cmpEq isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    orderedModelFor scalar cmpEq isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (orderedProg scalar cmpEq isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : shapeOf scalar (q == 1#1) size with
  | none =>
    simp only [orderedModelFor, orderedProg, hsh, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]; rfl
  | some g =>
    simp only [orderedModelFor, orderedProg, hsh, Option.isSome_some, ↓reduceIte]
    have hval : orderedResult scalar cmpEq isUnsigned size q n m =
        orderedShapeValue g cmpEq isUnsigned n m := by
      funext r; simp only [orderedResult, hsh]
    rw [hval]
    exact hVR.result_run g.legal (orderedShapeModel_run g cmpEq isUnsigned d n m) _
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

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
"""]

for thm, ctor, arm, scalar, kind, b1, b2, u_val, op_bit in SPECS:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    sc = "true" if scalar else "false"
    q_param = "" if scalar else "(q : BitVec 1) "
    q_val = "0#1" if scalar else "q"
    hq_param = "" if scalar else "(hq : fld word 30 1 = q) "
    if kind == "bitwise":
        prog_expr = (
            f"bitwiseProg {sc} {b1} size {q_val}\n"
            f"            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩"
        )
        run_expr = (
            f"bitwiseModelFor_run ready {sc} {b1} size {q_val}\n"
            f"      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩"
        )
        model_for = "bitwiseModelFor, bitwiseShapeModel"
        change_args = (
            "(fld word 0 5) (fld word 5 5) (fld word 16 5)\n"
            "    (fld word 22 2) (fld word 29 1)" + ("" if scalar else " (fld word 30 1)")
        )
        rw_args = "hrd, hrn, hrm, hsz, hu" + ("" if scalar else ", hq")
        extra_fixed = (
            f"  have hu : fld word 29 1 = {u_val} :=\n"
            f"    sliceOfMask (lo := 29) (len := 1) hp (by decide)"
        )
    else:
        prog_expr = (
            f"orderedProg {sc} {b1} {b2} size {q_val}\n"
            f"            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩"
        )
        run_expr = (
            f"orderedModelFor_run ready {sc} {b1} {b2} size {q_val}\n"
            f"      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩"
        )
        model_for = "orderedModelFor, orderedShapeModel"
        change_args = (
            "(fld word 0 5) (fld word 5 5) (fld word 11 1)\n"
            "    (fld word 16 5) (fld word 22 2) (fld word 29 1)"
            + ("" if scalar else " (fld word 30 1)")
        )
        rw_args = "hrd, hrn, hop, hrm, hsz, hu" + ("" if scalar else ", hq")
        extra_fixed = (
            f"  have hu : fld word 29 1 = {u_val} :=\n"
            f"    sliceOfMask (lo := 29) (len := 1) hp (by decide)\n"
            f"  have hop : fld word 11 1 = {op_bit} :=\n"
            f"    sliceOfMask (lo := 11) (len := 1) hp (by decide)"
        )
    rcases_q = "" if scalar else " <;> rcases bit1_cases q with rfl | rfl"
    extra_simp = (
        ""
        if scalar
        else "Layout.fromEncoding, Layout.bits,\n      Layout.lanes, Layout.pairs, dataSize, Option.map, "
    )
    out.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    {q_param}(size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    {hq_param}(hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          ({prog_expr})))).run s := by
  refine eodStep ready hbti ?_
    ({run_expr})
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨{arm}, by change {arm} < 41; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
{extra_fixed}
  change {dec_fn}
    {change_args} _ = _
  rw [{rw_args}]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl{rcases_q} <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      {model_for}, shapeOf, {extra_simp}Shape.bits,
      Shape.lanes, shapeWidth, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
""")

out.append("end IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareReg\n")
p = "IsaWitness/ModelIface/Decode/FormsStep/VectorArithCompareReg.lean"
open(p, "w").write("\n".join(out))
print(f"Wrote {p} ({len(SPECS)} forms)")
