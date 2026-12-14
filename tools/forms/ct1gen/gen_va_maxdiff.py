#!/usr/bin/env python3
"""D937 generator for FormsStep.VectorArithMaxDiff (12 forms: Smax/Smin/Umax/Umin, Smaxp..Uminp, Saba..Uabd)."""
import re

form_txt = open("IsaWitness/Base/Interface/Form.lean").read()
form_rows = {}
for m in re.finditer(
    r'\|\s*\.«([^»]+)»\s*=>\s*⟨"[^"]+",\s*(0x[0-9A-Fa-f]+#32),\s*(0x[0-9A-Fa-f]+#32),\s*(-?\d+),',
    form_txt.replace("\\\n      ", ""),
):
    form_rows[m.group(1)] = (m.group(2), m.group(3), int(m.group(4)))

# (thm, ctor, seg, seg_len, arm, kind, b1, b2, bit11, bit29)
SPECS = [
    ("step_smaxVector", "smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single", 10, 43, 35, "single", "false", "false", "0#1", "0#1"),
    ("step_sminVector", "smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single", 10, 43, 36, "single", "true", "false", "1#1", "0#1"),
    ("step_umaxVector", "umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single", 10, 43, 37, "single", "false", "true", "0#1", "1#1"),
    ("step_uminVector", "umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single", 10, 43, 38, "single", "true", "true", "1#1", "1#1"),
    ("step_smaxp", "smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair", 10, 43, 39, "pair", "false", "false", "0#1", "0#1"),
    ("step_sminp", "sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair", 10, 43, 40, "pair", "true", "false", "1#1", "0#1"),
    ("step_umaxp", "umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair", 10, 43, 41, "pair", "false", "true", "0#1", "1#1"),
    ("step_uminp", "uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair", 10, 43, 42, "pair", "true", "true", "1#1", "1#1"),
    ("step_sabaVector", "saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff", 9, 36, 1, "diff", "true", "false", "1#1", "0#1"),
    ("step_sabdVector", "sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff", 9, 36, 2, "diff", "false", "false", "0#1", "0#1"),
    ("step_uabaVector", "uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff", 9, 36, 3, "diff", "true", "true", "1#1", "1#1"),
    ("step_uabdVector", "uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff", 9, 36, 4, "diff", "false", "true", "0#1", "1#1"),
]

out = ["""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` extrema & abs-diff (12 forms, generated; D934 / D937)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiff

def maxMinSingleProg (minimum isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : Prog :=
  match wideningLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4821, 4822, 4823, 4824] d
      (extremaValue (.vector l) minimum isUnsigned n m)

def maxMinPairProg (minimum isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : Prog :=
  match wideningLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4825, 4826, 4827, 4828] d (pairValue l minimum isUnsigned n m)

def absDiffProg (accumulate isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : Prog :=
  match wideningLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4742, 4743, 4744] d
      (absDiffValue (.vector l) accumulate isUnsigned d n m)

private noncomputable def maxMinSingleModelFor (minimum isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match wideningLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => maxMinSingleModel (.vector l) minimum isUnsigned d n m

private noncomputable def maxMinPairModelFor (minimum isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match wideningLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => maxMinPairModel l minimum isUnsigned d n m

private noncomputable def absDiffModelFor (accumulate isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match wideningLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => absDiffModel (.vector l) accumulate isUnsigned d n m

private theorem maxMinSingleModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (minimum isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    maxMinSingleModelFor minimum isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (maxMinSingleProg minimum isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout (q == 1#1) size with
  | none => simp only [maxMinSingleModelFor, maxMinSingleProg, hsh]; rfl
  | some l =>
    simp only [maxMinSingleModelFor, maxMinSingleProg, hsh]
    exact hVR.result_run (Shape.vector l).legal
      (maxMinSingleModel_run (.vector l) minimum isUnsigned d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem maxMinPairModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (minimum isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    maxMinPairModelFor minimum isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (maxMinPairProg minimum isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout (q == 1#1) size with
  | none => simp only [maxMinPairModelFor, maxMinPairProg, hsh]; rfl
  | some l =>
    simp only [maxMinPairModelFor, maxMinPairProg, hsh]
    exact hVR.result_run (Shape.vector l).legal
      (maxMinPairModel_run l minimum isUnsigned d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem absDiffModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (accumulate isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    absDiffModelFor accumulate isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (absDiffProg accumulate isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout (q == 1#1) size with
  | none => simp only [absDiffModelFor, absDiffProg, hsh]; rfl
  | some l =>
    simp only [absDiffModelFor, absDiffProg, hsh]
    exact hVR.result_run (Shape.vector l).legal
      (absDiffModel_run (.vector l) accumulate isUnsigned d n m) _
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

for thm, ctor, seg, seg_len, arm, kind, b1, b2, bit11, bit29 in SPECS:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    if kind == "single":
        prog_fn = "maxMinSingleProg"
        run_fn = "maxMinSingleModelFor_run"
        model_for = "maxMinSingleModelFor, maxMinSingleModel"
    elif kind == "pair":
        prog_fn = "maxMinPairProg"
        run_fn = "maxMinPairModelFor_run"
        model_for = "maxMinPairModelFor, maxMinPairModel"
    else:
        prog_fn = "absDiffProg"
        run_fn = "absDiffModelFor_run"
        model_for = "absDiffModelFor, absDiffModel"
    out.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          ({prog_fn} {b1} {b2} size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    ({run_fn} ready {b1} {b2} size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : {seg} < segs.length := by change {seg} < 16; decide
  let arm := segs[{seg}].get ⟨{arm}, by change {arm} < {seg_len}; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s {seg} hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = {bit11} :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = {bit29} :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      {model_for}, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState,
      List.foldl_nil, bind, EStateM.bind] <;> rfl
""")

out.append("end IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiff\n")
p = "IsaWitness/ModelIface/Decode/FormsStep/VectorArithMaxDiff.lean"
open(p, "w").write("\n".join(out))
print(f"Wrote {p} ({len(SPECS)} forms)")
