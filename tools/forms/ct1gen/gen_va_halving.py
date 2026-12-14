#!/usr/bin/env python3
"""D937 generator for FormsStep.VectorArithHalving (7 forms: Shadd/Uhadd/Shsub/Uhsub/Srhadd/Urhadd/AddpVector)."""
import re

form_txt = open("IsaWitness/Base/Interface/Form.lean").read()
form_rows = {}
for m in re.finditer(
    r'\|\s*\.«([^»]+)»\s*=>\s*⟨"[^"]+",\s*(0x[0-9A-Fa-f]+#32),\s*(0x[0-9A-Fa-f]+#32),\s*(-?\d+),',
    form_txt.replace("\\\n      ", ""),
):
    form_rows[m.group(1)] = (m.group(2), m.group(3), int(m.group(4)))

# (thm, ctor, seg, seg_len, arm, kind, isUnsigned, u_bit)
SPECS = [
    ("step_shaddVector", "shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating", 10, 43, 17, "hadd", "false", "0#1"),
    ("step_uhaddVector", "uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating", 10, 43, 18, "hadd", "true", "1#1"),
    ("step_shsubVector", "shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int", 10, 43, 22, "hsub", "false", "0#1"),
    ("step_uhsubVector", "uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int", 10, 43, 23, "hsub", "true", "1#1"),
    ("step_srhaddVector", "srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding", 13, 37, 34, "rhadd", "false", "0#1"),
    ("step_urhaddVector", "urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding", 13, 37, 35, "rhadd", "true", "1#1"),
    ("step_addpVector", "addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair", 0, 39, 12, "addp", None, None),
]

out = ["""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithHalvingKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` halving & `AddpVector` (7 forms, generated; D934 / D937)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithHalvingKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithHalving

def halvingAddProg (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match wideningLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4795, 4796, 4797, 4798] d (halvingAddValue (.vector l) isUnsigned n m)

def halvingSubProg (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match wideningLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4802, 4803, 4804, 4805] d (halvingSubValue (.vector l) isUnsigned n m)

def roundHalvingAddProg (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    Prog :=
  match wideningLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4974, 4975, 4976, 4977] d (roundHalvingAddValue (.vector l) isUnsigned n m)

def addPairProg (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match Layout.fromEncoding size (q == 1#1) with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [3937, 3938, 3939] d (addPairValue l n m)

private noncomputable def halvingAddModelFor (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : SailM Unit :=
  match wideningLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => halvingAddModel (.vector l) isUnsigned d n m

private noncomputable def halvingSubModelFor (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : SailM Unit :=
  match wideningLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => halvingSubModel (.vector l) isUnsigned d n m

private noncomputable def roundHalvingAddModelFor (isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match wideningLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => roundHalvingAddModel (.vector l) isUnsigned d n m

private noncomputable def addPairModelFor (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    SailM Unit :=
  match Layout.fromEncoding size (q == 1#1) with
  | none => sailThrow (.Error_Undefined ())
  | some l => addPairModel l d n m

private theorem halvingAddModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    halvingAddModelFor isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (halvingAddProg isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout (q == 1#1) size with
  | none => simp only [halvingAddModelFor, halvingAddProg, hsh]; rfl
  | some l =>
    simp only [halvingAddModelFor, halvingAddProg, hsh]
    exact hVR.result_run (Shape.vector l).legal
      (halvingAddModel_run (.vector l) isUnsigned d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem halvingSubModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    halvingSubModelFor isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (halvingSubProg isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout (q == 1#1) size with
  | none => simp only [halvingSubModelFor, halvingSubProg, hsh]; rfl
  | some l =>
    simp only [halvingSubModelFor, halvingSubProg, hsh]
    exact hVR.result_run (Shape.vector l).legal
      (halvingSubModel_run (.vector l) isUnsigned d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem roundHalvingAddModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    roundHalvingAddModelFor isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (roundHalvingAddProg isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout (q == 1#1) size with
  | none => simp only [roundHalvingAddModelFor, roundHalvingAddProg, hsh]; rfl
  | some l =>
    simp only [roundHalvingAddModelFor, roundHalvingAddProg, hsh]
    exact hVR.result_run (Shape.vector l).legal
      (roundHalvingAddModel_run (.vector l) isUnsigned d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem addPairModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    addPairModelFor size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (addPairProg size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : Layout.fromEncoding size (q == 1#1) with
  | none => simp only [addPairModelFor, addPairProg, hsh]; rfl
  | some l =>
    simp only [addPairModelFor, addPairProg, hsh]
    exact hVR.result_run (Shape.vector l).legal (addPairModel_run l d n m) _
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

for thm, ctor, seg, seg_len, arm, kind, isU, u_bit in SPECS:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    if kind == "hadd":
        prog_expr = f"halvingAddProg {isU} size q"
        run_expr = f"halvingAddModelFor_run ready {isU} size q"
        model_for = "halvingAddModelFor, halvingAddModel, wideningLayout"
    elif kind == "hsub":
        prog_expr = f"halvingSubProg {isU} size q"
        run_expr = f"halvingSubModelFor_run ready {isU} size q"
        model_for = "halvingSubModelFor, halvingSubModel, wideningLayout"
    elif kind == "rhadd":
        prog_expr = f"roundHalvingAddProg {isU} size q"
        run_expr = f"roundHalvingAddModelFor_run ready {isU} size q"
        model_for = "roundHalvingAddModelFor, roundHalvingAddModel, wideningLayout"
    else:
        prog_expr = "addPairProg size q"
        run_expr = "addPairModelFor_run ready size q"
        model_for = "addPairModelFor, addPairModel"
    if u_bit is not None:
        extra_fixed = (
            f"  have hu : fld word 29 1 = {u_bit} :=\n"
            f"    sliceOfMask (lo := 29) (len := 1) hp (by decide)\n"
        )
        change_args = "(fld word 0 5) (fld word 5 5) (fld word 16 5)\n    (fld word 22 2) (fld word 29 1) (fld word 30 1)"
        rw_args = "hrd, hrn, hrm, hsz, hu, hq"
    else:
        extra_fixed = ""
        change_args = "(fld word 0 5) (fld word 5 5) (fld word 16 5)\n    (fld word 22 2) (fld word 30 1)"
        rw_args = "hrd, hrn, hrm, hsz, hq"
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
          ({prog_expr}
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    ({run_expr}
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : {seg} < segs.length := by change {seg} < 16; decide
  let arm := segs[{seg}].get ⟨{arm}, by change {arm} < {seg_len}; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s {seg} hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
{extra_fixed}  change {dec_fn}
    {change_args} _ = _
  rw [{rw_args}]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      {model_for}, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq,
      ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl
""")

out.append("end IsaWitness.ModelIface.Decode.FormsStep.VectorArithHalving\n")
p = "IsaWitness/ModelIface/Decode/FormsStep/VectorArithHalving.lean"
open(p, "w").write("\n".join(out))
print(f"Wrote {p} ({len(SPECS)} forms)")
