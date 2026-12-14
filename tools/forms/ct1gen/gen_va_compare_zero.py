#!/usr/bin/env python3
"""D937 generator for FormsStep.VectorArithCompareZero (10 zero-compare forms: S01 arms 2..9, 22..23)."""
import re

form_txt = open("IsaWitness/Base/Interface/Form.lean").read()
form_rows = {}
for m in re.finditer(
    r'\|\s*\.«([^»]+)»\s*=>\s*⟨"[^"]+",\s*(0x[0-9A-Fa-f]+#32),\s*(0x[0-9A-Fa-f]+#32),\s*(-?\d+),',
    form_txt.replace("\\\n      ", ""),
):
    form_rows[m.group(1)] = (m.group(2), m.group(3), int(m.group(4)))

# (thm, ctor, arm, scalar, negFam, cmpOp, drawSite, bit12, bit29)
SPECS = [
    ("step_cmeqZeroScalar", "cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd", 2, True, False, ".CompareOp_EQ", 4035, "1#1", "0#1"),
    ("step_cmeqZeroVector", "cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd", 3, False, False, ".CompareOp_EQ", 4036, "1#1", "0#1"),
    ("step_cmgeZeroScalar", "cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd", 4, True, False, ".CompareOp_GE", 4037, "0#1", "1#1"),
    ("step_cmgeZeroVector", "cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd", 5, False, False, ".CompareOp_GE", 4038, "0#1", "1#1"),
    ("step_cmgtZeroScalar", "cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd", 6, True, False, ".CompareOp_GT", 4039, "0#1", "0#1"),
    ("step_cmgtZeroVector", "cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd", 7, False, False, ".CompareOp_GT", 4040, "0#1", "0#1"),
    ("step_cmleZeroScalar", "cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd", 8, True, False, ".CompareOp_LE", 4041, "1#1", "1#1"),
    ("step_cmleZeroVector", "cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd", 9, False, False, ".CompareOp_LE", 4042, "1#1", "1#1"),
    ("step_cmltZeroScalar", "cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd", 22, True, True, ".CompareOp_LT", None, None, None),
    ("step_cmltZeroVector", "cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd", 23, False, True, ".CompareOp_LT", None, None, None),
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
# `FormsStep` for `VectorArithmetic` zero comparisons (10 forms, generated; D934 / D937)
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

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareZero

def zeroResult (scalar : Bool) (cmp : CompareOp) (size : BitVec 2) (q : BitVec 1) (n : Fin 32)
    (r : Regs) : BitVec (shapeWidth scalar (q == 1#1)) :=
  match shapeOf scalar (q == 1#1) size with
  | none => 0
  | some g => zeroShapeValue g cmp n r

def zeroProg (scalar negFam : Bool) (cmp : CompareOp) (size : BitVec 2) (q : BitVec 1)
    (d n : Fin 32) : Prog :=
  if (shapeOf scalar (q == 1#1) size).isSome then
    VectorResult.prog (zeroSites negFam) d (zeroResult scalar cmp size q n)
  else .raise (fun _ => .Error_Undefined ())

def zeroPreSites (scalar : Bool) (site : Option Nat) (size : BitVec 2) (q : BitVec 1) : List Nat :=
  match site with
  | none => []
  | some k => if (shapeOf scalar (q == 1#1) size).isSome then [k] else []

private noncomputable def zeroModelFor (scalar negFam : Bool) (cmp : CompareOp) (size : BitVec 2)
    (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match shapeOf scalar (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some g => zeroShapeModel g negFam cmp d n

private theorem zeroModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (scalar negFam : Bool) (site : Option Nat) (cmp : CompareOp) (size : BitVec 2) (q : BitVec 1)
    (d n : Fin 32) :
    zeroModelFor scalar negFam cmp size q d n
      (BtiStep.bumpsState (zeroPreSites scalar site size q)
        { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (zeroProg scalar negFam cmp size q d n).run
      (BtiStep.bumpsState (zeroPreSites scalar site size q)
        { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : shapeOf scalar (q == 1#1) size with
  | none =>
    simp only [zeroModelFor, zeroProg, hsh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; rfl
  | some g =>
    simp only [zeroModelFor, zeroProg, hsh, Option.isSome_some, ↓reduceIte]
    have hval : zeroResult scalar cmp size q n = zeroShapeValue g cmp n := by
      funext r; simp only [zeroResult, hsh]
    rw [hval]
    exact hVR.result_run g.legal (zeroShapeModel_run g negFam cmp d n) _
      (hRdy.preparedConfig ready form.seeIndex (zeroPreSites scalar site size q))

private theorem drawCmpOp (site : Nat) (s : State) :
    ∃ a, ((do (undefined_CompareOp (← PreSail.occLabel site) ())) : SailM CompareOp) s =
      .ok a (bumpState site s) := ⟨_, rfl⟩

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

for thm, ctor, arm, scalar, negFam, cmpOp, drawSite, bit12, bit29 in SPECS:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    sc = "true" if scalar else "false"
    nf = "true" if negFam else "false"
    site_opt = f"(some {drawSite})" if drawSite is not None else "none"
    q_param = "" if scalar else "(q : BitVec 1) "
    q_val = "0#1" if scalar else "q"
    hq_param = "" if scalar else "(hq : fld word 30 1 = q) "
    rcases_q = "" if scalar else " <;> rcases bit1_cases q with rfl | rfl"
    extra_simp = (
        ""
        if scalar
        else "Layout.fromEncoding, Layout.bits,\n      Layout.lanes, Layout.pairs, dataSize, Option.map, "
    )
    if drawSite is not None:
        change_args = (
            "(fld word 0 5) (fld word 5 5) (fld word 12 1)\n"
            "    (fld word 22 2) (fld word 29 1)" + ("" if scalar else " (fld word 30 1)")
        )
        rw_args = "hrd, hrn, hop, hsz, hu" + ("" if scalar else ", hq")
        extra_fixed = (
            f"  have hop : fld word 12 1 = {bit12} :=\n"
            f"    sliceOfMask (lo := 12) (len := 1) hp (by decide)\n"
            f"  have hu : fld word 29 1 = {bit29} :=\n"
            f"    sliceOfMask (lo := 29) (len := 1) hp (by decide)"
        )
        draw_setup = (
            f"  let st := {{ s with regs := Register.SEE.set {see} s.regs }}\n"
            f"  obtain ⟨_, hdraw⟩ := drawCmpOp {drawSite} st\n"
            f"  have hchoice : (match PreSail.occLabel {drawSite} st with\n"
            f"      | .ok a u => undefined_CompareOp a () u | .error e u => .error e u) =\n"
            f"      .ok _ (bumpState {drawSite} st) := hdraw"
        )
        hchoice_simp = "hchoice, "
    else:
        change_args = "(fld word 0 5) (fld word 5 5) (fld word 22 2)" + (
            "" if scalar else " (fld word 30 1)"
        )
        rw_args = "hrd, hrn, hsz" + ("" if scalar else ", hq")
        extra_fixed = ""
        draw_setup = ""
        hchoice_simp = ""
    out.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    {q_param}(size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    {hq_param}(hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps (zeroPreSites {sc} {site_opt} size {q_val}) (EodCases.eodW bti
          (zeroProg {sc} {nf} {cmpOp} size {q_val} ⟨rd.toNat, rd.isLt⟩
            ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (zeroModelFor_run ready {sc} {nf} {site_opt} {cmpOp} size {q_val}
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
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
{draw_setup}
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl{rcases_q} <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      {hchoice_simp}zeroModelFor, zeroShapeModel, zeroPreSites,
      shapeOf, {extra_simp}Shape.bits, Shape.lanes, shapeWidth,
      Option.isSome_some, Option.isSome_none, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      bind, EStateM.bind, pure, EStateM.pure] <;> rfl
""")

out.append("end IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareZero\n")
p = "IsaWitness/ModelIface/Decode/FormsStep/VectorArithCompareZero.lean"
open(p, "w").write("\n".join(out))
print(f"Wrote {p} ({len(SPECS)} forms)")
