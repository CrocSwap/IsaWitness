#!/usr/bin/env python3
"""D937/D969 mechanical porter for VectorArithReduce (6 forms) + VectorArithResize (6 forms)."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from v10port import git_show, load_form_rows, strip_ns, mech_port_body, wrap_c6

form_rows = load_form_rows()

# 1. VectorArithReduce.lean: LongReduce + WidenPair (6 forms: Saddlv, Uaddlv, Saddlp, Uaddlp, Sadalp, Uadalp)
lr_defs = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/LongReduce/Defs.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))
lr_prog = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/LongReduce.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))
wp_defs = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/WidenPair/Defs.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))
wp_prog = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/WidenPair.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic")).replace("v10RangeFoldRun ", "v10RangeFoldRunN ")

REDUCE_SPECS = [
    ("step_saddlv", "saddlv_advsimd_aarch64_instrs_vector_reduce_add_long", 9, 36, 17, "lr", "false", None, "0#1"),
    ("step_uaddlv", "uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long", 9, 36, 18, "lr", "true", None, "1#1"),
    ("step_sadalp", "sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise", 9, 36, 9, "wp", "true", "false", "1#1", "0#1"),
    ("step_saddlp", "saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise", 9, 36, 10, "wp", "false", "false", "0#1", "0#1"),
    ("step_uadalp", "uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise", 9, 36, 11, "wp", "true", "true", "1#1", "1#1"),
    ("step_uaddlp", "uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise", 9, 36, 12, "wp", "false", "true", "0#1", "1#1"),
]

red_forms = ["""
def reduceLayout (wide : Bool) (size : BitVec 2) : Option (Layout wide) :=
  match size.toNat with
  | 0 => some (.byte wide)
  | 1 => some (.half wide)
  | 2 => match wide with | true => some (.word true) | false => none
  | _ => none

def longReduceProg (uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match reduceLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [] d (longReduceValue l uns n)

def widenPairProg (acc uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match wideningLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [4748, 4749, 4750, 4751] d (widenPairValue l acc uns d n)

private noncomputable def longReduceModelFor (uns : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n : Fin 32) : SailM Unit :=
  match reduceLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => longReduceModel l uns d n

private noncomputable def widenPairModelFor (acc uns : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n : Fin 32) : SailM Unit :=
  match wideningLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => widenPairModel l acc uns d n

private theorem longReduceModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    longReduceModelFor uns size q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (longReduceProg uns size q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : reduceLayout (q == 1#1) size with
  | none => simp only [longReduceModelFor, longReduceProg, h]; rfl
  | some l =>
    simp only [longReduceModelFor, longReduceProg, h]
    exact hVR.result_run (widenedWidth l) (longReduceModel_run l uns d n) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem widenPairModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (acc uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    widenPairModelFor acc uns size q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (widenPairProg acc uns size q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : wideningLayout (q == 1#1) size with
  | none => simp only [widenPairModelFor, widenPairProg, h]; rfl
  | some l =>
    simp only [widenPairModelFor, widenPairProg, h]
    exact hVR.result_run (Shape.vector l).legal (widenPairModel_run l acc uns d n) _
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

for spec in REDUCE_SPECS:
    if spec[5] == "lr":
        thm, ctor, seg, seg_len, arm, _, uns, _, u_bit = spec
        mask, val, see = form_rows[ctor]
        dec_fn = f"decode_{ctor}"
        red_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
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
          (longReduceProg {uns} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (longReduceModelFor_run ready {uns} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : {seg} < segs.length := by change {seg} < 16; decide
  let arm := segs[{seg}].get ⟨{arm}, by change {arm} < {seg_len}; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s {seg} hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = {u_bit} := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      longReduceModelFor, reduceLayout, longReduceModel, Layout.bits, Layout.lanes, Layout.pairs,
      dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
""")
    else:
        thm, ctor, seg, seg_len, arm, _, acc, uns, op_bit, u_bit = spec
        mask, val, see = form_rows[ctor]
        dec_fn = f"decode_{ctor}"
        red_forms.append(f"""theorem {thm} {{real : Type}} [Sail.SailReal real]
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
          (widenPairProg {acc} {uns} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (widenPairModelFor_run ready {acc} {uns} size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : {seg} < segs.length := by change {seg} < 16; decide
  let arm := segs[{seg}].get ⟨{arm}, by change {arm} < {seg_len}; decide⟩
  have hp : word &&& {mask} = {val} := pinned
  have hroute := decodeCertified (real := real) pc s {seg} hseg none {see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 14 1 = {op_bit} := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  have hu : fld word 29 1 = {u_bit} := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change {dec_fn}
    (fld word 0 5) (fld word 5 5) (fld word 14 1) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := {{ decide := true }}) only [
      {dec_fn},
      widenPairModelFor, wideningLayout, widenPairModel, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
""")

red_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` long-reduce & widen-pair (6 forms, ported; D937 / D969)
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
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact (Shape.vector (.byte false)).legal
  · exact (Shape.vector .doubleword).legal

{lr_defs}

{lr_prog}

{wp_defs}

{wp_prog}

{"".join(red_forms)}

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithReduce.lean", "w").write(red_mod)
print("Generated VectorArithReduce (6 forms)")
