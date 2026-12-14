#!/usr/bin/env python3
"""D937 generator for FormsStep.VectorArithDisparate (12 forms: Saddl..Usubl, Saddw..Usubw, Sabal..Uabdl)."""
import re

form_txt = open("IsaWitness/Base/Interface/Form.lean").read()
form_rows = {}
for m in re.finditer(
    r'\|\s*\.«([^»]+)»\s*=>\s*⟨"[^"]+",\s*(0x[0-9A-Fa-f]+#32),\s*(0x[0-9A-Fa-f]+#32),\s*(-?\d+),',
    form_txt.replace("\\\n      ", ""),
):
    form_rows[m.group(1)] = (m.group(2), m.group(3), int(m.group(4)))

# (thm, ctor, arm, kind, b1, b2, bit13, bit29) — all in S09 (36 arms)
SPECS = [
    ("step_sabalVector", "sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff", 5, "diff", "true", "false", "0#1", "0#1"),
    ("step_sabdlVector", "sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff", 6, "diff", "false", "false", "1#1", "0#1"),
    ("step_uabalVector", "uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff", 7, "diff", "true", "true", "0#1", "1#1"),
    ("step_uabdlVector", "uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff", 8, "diff", "false", "true", "1#1", "1#1"),
    ("step_saddl", "saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long", 13, "long", "false", "false", "0#1", "0#1"),
    ("step_ssubl", "ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long", 14, "long", "true", "false", "1#1", "0#1"),
    ("step_uaddl", "uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long", 15, "long", "false", "true", "0#1", "1#1"),
    ("step_usubl", "usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long", 16, "long", "true", "true", "1#1", "1#1"),
    ("step_saddw", "saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide", 19, "wide", "false", "false", "0#1", "0#1"),
    ("step_ssubw", "ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide", 20, "wide", "true", "false", "1#1", "0#1"),
    ("step_uaddw", "uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide", 21, "wide", "false", "true", "0#1", "1#1"),
    ("step_usubw", "usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide", 22, "wide", "true", "true", "1#1", "1#1"),
]

out = ["""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithDisparateKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` disparate widening (12 forms, generated; D934 / D937)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithDisparateKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithDisparate

def addLongProg (subOp isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4752, 4753, 4754, 4755] d
      (addLongValue l subOp isUnsigned (q == 1#1) n m)

def addWideProg (subOp isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4756, 4757, 4758, 4759] d
      (addWideValue l subOp isUnsigned (q == 1#1) n m)

def absDiffLongProg (accumulate isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4745, 4746, 4747] d
      (absDiffLongValue l accumulate isUnsigned (q == 1#1) d n m)

private noncomputable def addLongModelFor (subOp isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => addLongModel l subOp isUnsigned (q == 1#1) d n m

private noncomputable def addWideModelFor (subOp isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => addWideModel l subOp isUnsigned (q == 1#1) d n m

private noncomputable def absDiffLongModelFor (accumulate isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => absDiffLongModel l accumulate isUnsigned (q == 1#1) d n m

private theorem addLongModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (subOp isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    addLongModelFor subOp isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (addLongProg subOp isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout false size with
  | none => simp only [addLongModelFor, addLongProg, hsh]; rfl
  | some l =>
    simp only [addLongModelFor, addLongProg, hsh]
    exact hVR.result_run (Shape.vector .doubleword).legal
      (addLongModel_run l subOp isUnsigned (q == 1#1) d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem addWideModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (subOp isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    addWideModelFor subOp isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (addWideProg subOp isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout false size with
  | none => simp only [addWideModelFor, addWideProg, hsh]; rfl
  | some l =>
    simp only [addWideModelFor, addWideProg, hsh]
    exact hVR.result_run (Shape.vector .doubleword).legal
      (addWideModel_run l subOp isUnsigned (q == 1#1) d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem absDiffLongModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (accumulate isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    absDiffLongModelFor accumulate isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (absDiffLongProg accumulate isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout false size with
  | none => simp only [absDiffLongModelFor, absDiffLongProg, hsh]; rfl
  | some l =>
    simp only [absDiffLongModelFor, absDiffLongProg, hsh]
    exact hVR.result_run (Shape.vector .doubleword).legal
      (absDiffLongModel_run l accumulate isUnsigned (q == 1#1) d n m) _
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

for thm, ctor, arm, kind, b1, b2, bit13, bit29 in SPECS:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    if kind == "long":
        prog_fn = "addLongProg"
        run_fn = "addLongModelFor_run"
        model_for = "addLongModelFor, addLongModel"
    elif kind == "wide":
        prog_fn = "addWideProg"
        run_fn = "addWideModelFor_run"
        model_for = "addWideModelFor, addWideModel"
    else:
        prog_fn = "absDiffLongProg"
        run_fn = "absDiffLongModelFor_run"
        model_for = "absDiffLongModelFor, absDiffLongModel"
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
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨{arm}, by change {arm} < 36; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = {bit13} :=
    sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = {bit29} :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      {model_for}, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl
""")

out.append("end IsaWitness.ModelIface.Decode.FormsStep.VectorArithDisparate\n")
p = "IsaWitness/ModelIface/Decode/FormsStep/VectorArithDisparate.lean"
open(p, "w").write("\n".join(out))
print(f"Wrote {p} ({len(SPECS)} forms)")
