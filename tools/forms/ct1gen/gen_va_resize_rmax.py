#!/usr/bin/env python3
"""D937/D969 mechanical porter for VectorArithResize (6 forms) + VectorArithReduce2 (4 forms)."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from v10port import git_show, load_form_rows, strip_ns, mech_port_body, wrap_c6

form_rows = load_form_rows()

# 1. VectorArithResize.lean: Parts + Resize + HighNarrow (6 forms: Shll, Xtn, Addhn, Raddhn, Subhn, Rsubhn)
parts_defs = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/Parts/Defs.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic.Parts"))
parts_prog = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/Parts.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic.Parts"))
resize_defs = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/Resize/Defs.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))
resize_prog = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/Resize.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic")).replace("v10RangeFoldRun ", "v10RangeFoldRunN ")
ws_defs = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/WidenShiftBySize/Defs.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))
ws_prog_raw = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/WidenShiftBySize.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic")).replace("v10RangeFoldRun ", "v10RangeFoldRunN ")
ws_prog = ws_prog_raw[ws_prog_raw.index("namespace WidenShiftBySize"):]
hn_defs = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/HighNarrow/Defs.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic.HighNarrow"))
hn_prog = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/HighNarrow.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic.HighNarrow")).replace("v10RangeFoldRun ", "v10RangeFoldRunN ").replace("(fold_packed l ", "(shape_fold_packed (.vector l) ")

RESIZE_FORMS = ["""
def shllProg (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4800, 4801] d (WidenShiftBySize.value l l.bits false (q == 1#1) d n)

def xtnProg (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [5030, 5031] d (Narrow.value l (q == 1#1) d n)

def highNarrowProg (rnd sub : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [3933, 3934, 3935, 3936] d (HighNarrow.value l rnd sub (q == 1#1) d n m)

private noncomputable def shllModelFor (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => WidenShiftBySize.model l l.bits false (q == 1#1) d n

private noncomputable def xtnModelFor (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => Narrow.model l (q == 1#1) d n

private noncomputable def highNarrowModelFor (rnd sub : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => HighNarrow.model l rnd sub (q == 1#1) d n m

private theorem shllModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    shllModelFor size q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (shllProg size q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : wideningLayout false size with
  | none => simp only [shllModelFor, shllProg, h]; rfl
  | some l =>
    simp only [shllModelFor, shllProg, h]
    exact hVR.result_run (dataSize_legal true) (WidenShiftBySize.model_run l l.bits false (q == 1#1) d n)
      _ (hRdy.preparedConfig ready form.seeIndex [])

private theorem xtnModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    xtnModelFor size q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (xtnProg size q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : wideningLayout false size with
  | none => simp only [xtnModelFor, xtnProg, h]; rfl
  | some l =>
    simp only [xtnModelFor, xtnProg, h]
    exact hVR.result_run (dataSize_legal (q == 1#1)) (Narrow.model_run l (q == 1#1) d n)
      _ (hRdy.preparedConfig ready form.seeIndex [])

private theorem highNarrowModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (rnd sub : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    highNarrowModelFor rnd sub size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (highNarrowProg rnd sub size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : wideningLayout false size with
  | none => simp only [highNarrowModelFor, highNarrowProg, h]; rfl
  | some l =>
    simp only [highNarrowModelFor, highNarrowProg, h]
    exact hVR.result_run (dataSize_legal (q == 1#1))
      (HighNarrow.model_run l rnd sub (q == 1#1) d n m) _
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
"""]

for thm, ctor, seg, seg_len, arm, prog_fn, run_fn, model_for in [
    ("step_shll", "shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift", 10, 43, 21, "shllProg", "shllModelFor_run", "shllModelFor, WidenShiftBySize.model"),
    ("step_xtn", "xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat", 15, 3, 0, "xtnProg", "xtnModelFor_run", "xtnModelFor, Narrow.model"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    RESIZE_FORMS.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          ({prog_fn} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    ({run_fn} ready size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : {seg} < segs.length := by change {seg} < 16; decide
  let arm := segs[{seg}].get ⟨{arm}, by change {arm} < {seg_len}; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s {seg} hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      {model_for}, wideningLayout, Layout.fromEncoding, Layout.bits, Layout.lanes,
      Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
""")

for thm, ctor, arm, rnd, sub, b13, b29 in [
    ("step_addhn", "addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow", 8, "false", "false", "0#1", "0#1"),
    ("step_raddhn", "raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow", 9, "true", "false", "0#1", "1#1"),
    ("step_rsubhn", "rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow", 10, "true", "true", "1#1", "1#1"),
    ("step_subhn", "subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow", 11, "false", "true", "1#1", "0#1"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    RESIZE_FORMS.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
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
          (highNarrowProg {rnd} {sub} size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (highNarrowModelFor_run ready {rnd} {sub} size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨{arm}, by change {arm} < 39; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = {b13} := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = {b29} := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      highNarrowModelFor, HighNarrow.model, wideningLayout, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
""")

resize_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` resize & high-narrow (6 forms, ported; D937 / D969)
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
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact (Shape.vector (.byte false)).legal
  · exact (Shape.vector .doubleword).legal

namespace Parts
{parts_defs}
{parts_prog}
end Parts

{resize_defs}

{resize_prog}

{ws_defs}

{ws_prog}

namespace HighNarrow
{hn_defs}
{hn_prog}
end HighNarrow

{"".join(RESIZE_FORMS)}

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithResize.lean", "w").write(resize_mod)

# 2. VectorArithReduceMax.lean: ReduceMaximum (4 forms: Smaxv, Sminv, Umaxv, Uminv)
rm_defs = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/ReduceMaximum/Defs.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))
rm_prog = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/ReduceMaximum.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))

RMAX_FORMS = ["""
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
"""]

for thm, ctor, arm, mn, uns, b16, b29 in [
    ("step_smaxv", "smaxv_advsimd_aarch64_instrs_vector_reduce_int_max", 0, "false", "false", "0#1", "0#1"),
    ("step_sminv", "sminv_advsimd_aarch64_instrs_vector_reduce_int_max", 1, "true", "false", "1#1", "0#1"),
    ("step_umaxv", "umaxv_advsimd_aarch64_instrs_vector_reduce_int_max", 2, "false", "true", "0#1", "1#1"),
    ("step_uminv", "uminv_advsimd_aarch64_instrs_vector_reduce_int_max", 3, "true", "true", "1#1", "1#1"),
]:
    mask, val, see = form_rows[ctor]
    dec_fn = f"decode_{ctor}"
    RMAX_FORMS.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (reduceMaxProg {mn} {uns} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (reduceMaxModelFor_run ready {mn} {uns} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨{arm}, by change {arm} < 34; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 16 1 = {b16} := sliceOfMask (lo := 16) (len := 1) hp (by decide)
  have hu : fld word 29 1 = {b29} := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 16 1) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      reduceMaxModelFor, reduceLayout, extremumModel, Layout.bits, Layout.lanes, Layout.pairs,
      dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
""")

rmax_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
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

{rm_defs}

{rm_prog}

{"".join(RMAX_FORMS)}

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduceMax
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithReduceMax.lean", "w").write(rmax_mod)
print("Generated VectorArithResize (6 forms) and VectorArithReduceMax (4 forms)")
