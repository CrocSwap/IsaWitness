#!/usr/bin/env python3
"""D937/D969 mechanical porter for ALL 9 VectorTransfer forms (2 fast parallel modules)."""
import sys, os, re
sys.path.insert(0, os.path.dirname(__file__))
from v10port import git_show, load_form_rows, strip_ns, mech_port_body, wrap_c6

form_rows = load_form_rows()

def extract_defs_and_decode(name):
    ns = f"namespace IsaWitness.Std.Forms.VectorTransfer.{name}"
    try:
        defs = strip_ns(git_show(f"IsaWitness/Std/Forms/VectorTransfer/{name}/Defs.lean"), ns)
    except Exception:
        defs = ""
    # Keep selectedSize, valid, modelFor (drop Fields, form, encode, dst, src, result, model)
    # Actually just keep from `def selectedSize` (or `def valid`) up to `def result`, plus `noncomputable def modelFor`
    prog = strip_ns(git_show(f"IsaWitness/Std/Forms/VectorTransfer/{name}.lean"), ns)
    # Extract everything from `private theorem sourceLaneOf` or `private theorem decode` up to `theorem decode_eq`
    for marker in ["private theorem sourceLaneOf", "private theorem decodeQ0", "private theorem decodeFields"]:
        if marker in prog:
            dec_part = prog[prog.index(marker):prog.index("theorem decode_eq")]
            break
    else:
        raise RuntimeError(f"No decode marker in {name}")
    # Extract modelFor + selectedSize + valid from defs or prog
    pieces = []
    for src in (defs, prog):
        for pat in [
            r"(def selectedSize\b.*?)(?=\n(?:def |noncomputable |private |theorem |$))",
            r"(def valid\b.*?)(?=\n(?:def |noncomputable |private |theorem |$))",
            r"(noncomputable def modelFor\b.*?)(?=\n(?:def |noncomputable |private |theorem |$))",
        ]:
            m = re.search(pat, src, flags=re.S)
            if m and m.group(1) not in pieces:
                pieces.append(m.group(1))
    return "\n\n".join(pieces) + "\n\n" + dec_part

# Build VectorTransferDupIns.lean (5 forms)
dup_ins_specs = [
    ("DupScalar", "step_dup_scalar", "dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd", 1, 41, 25,
     "(imm5 rn rd : BitVec 5)", "(himm5 : fld word 16 5 = imm5) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd)",
     "(fld word 0 5) (fld word 5 5) (fld word 16 5)", "rw [hrd, hrn, himm5]",
     "decodeFields imm5 rd rn _",
     """def prog (imm5 : BitVec 5) (d n : Fin 32) : Prog :=
  if valid imm5 then
    let selected := selectedSize imm5
    VectorResult.prog [4102] d (dupValue .vector selected true false (ElemSize.indexedWidth imm5) (selected.lane imm5) n)
  else .raise (fun _ => .Error_Undefined ())""",
     "prog imm5 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     """by_cases good : valid imm5 = true
    · simp only [modelFor, prog, good, ↓reduceIte]
      exact hVR.result_run ((selectedSize imm5).dupWidth_legal true false)
        (dupModel_run .vector (selectedSize imm5) true false (ElemSize.indexedWidth imm5)
          ((selectedSize imm5).lane imm5) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
          (dataSize_legal _) ((selectedSize imm5).lane_fits imm5)) _
        (hRdy.preparedConfig ready _ [])
    · simp only [modelFor, prog, good, ↓reduceIte]; rfl"""),
    ("DupVector", "step_dup_vector", "dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd", 1, 41, 26,
     "(q : BitVec 1) (imm5 rn rd : BitVec 5)", "(hq : fld word 30 1 = q) (himm5 : fld word 16 5 = imm5) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd)",
     "(fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 30 1)", "rw [hrd, hrn, himm5, hq]",
     "decodeFields imm5 q rd rn _",
     """def prog (imm5 : BitVec 5) (q : BitVec 1) (d n : Fin 32) : Prog :=
  if valid imm5 q then
    let selected := selectedSize imm5
    VectorResult.prog [4102] d (dupValue .vector selected false (q == 1#1) (ElemSize.indexedWidth imm5) (selected.lane imm5) n)
  else .raise (fun _ => .Error_Undefined ())""",
     "prog imm5 q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     """by_cases good : valid imm5 q = true
    · simp only [modelFor, prog, good, ↓reduceIte]
      exact hVR.result_run ((selectedSize imm5).dupWidth_legal false (q == 1#1))
        (dupModel_run .vector (selectedSize imm5) false (q == 1#1) (ElemSize.indexedWidth imm5)
          ((selectedSize imm5).lane imm5) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
          (dataSize_legal _) ((selectedSize imm5).lane_fits imm5)) _
        (hRdy.preparedConfig ready _ [])
    · simp only [modelFor, prog, good, ↓reduceIte]; rfl"""),
    ("DupGeneral", "step_dup_general", "dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup", 1, 41, 27,
     "(q : BitVec 1) (imm5 rn rd : BitVec 5)", "(hq : fld word 30 1 = q) (himm5 : fld word 16 5 = imm5) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd)",
     "(fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 30 1)", "rw [hrd, hrn, himm5, hq]",
     "decodeFields imm5 q rd rn _",
     """def prog (imm5 : BitVec 5) (q : BitVec 1) (d n : Fin 32) : Prog :=
  if valid imm5 q then
    let selected := selectedSize imm5
    VectorResult.prog [4103] d (dupValue .general selected false (q == 1#1) (ElemSize.indexedWidth imm5) (selected.lane imm5) n)
  else .raise (fun _ => .Error_Undefined ())""",
     "prog imm5 q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     """by_cases good : valid imm5 q = true
    · simp only [modelFor, prog, good, ↓reduceIte]
      exact hVR.result_run ((selectedSize imm5).dupWidth_legal false (q == 1#1))
        (dupModel_run .general (selectedSize imm5) false (q == 1#1) (ElemSize.indexedWidth imm5)
          ((selectedSize imm5).lane imm5) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
          (dataSize_legal _) ((selectedSize imm5).lane_fits imm5)) _
        (hRdy.preparedConfig ready _ [])
    · simp only [modelFor, prog, good, ↓reduceIte]; rfl"""),
    ("InsVector", "step_ins_vector", "ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert", 8, 42, 25,
     "(imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5)",
     "(himm5 : fld word 16 5 = imm5) (himm4 : fld word 11 4 = imm4) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd)",
     "(fld word 0 5) (fld word 5 5) (fld word 11 4) (fld word 16 5)", "rw [hrd, hrn, himm4, himm5]",
     "decodeFields imm5 imm4 rd rn _",
     """def prog (imm5 : BitVec 5) (imm4 : BitVec 4) (d n : Fin 32) : Prog :=
  if valid imm5 then
    let selected := selectedSize imm5
    VectorResult.prog [] d (insValue .vector selected (ElemSize.otherWidth imm4) (selected.otherLane imm4) (selected.lane imm5) d n)
  else .raise (fun _ => .Error_Undefined ())""",
     "prog imm5 imm4 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     """by_cases good : valid imm5 = true
    · simp only [modelFor, prog, good, ↓reduceIte]
      exact hVR.result_run (by exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        (insModel_run .vector (selectedSize imm5) (ElemSize.otherWidth imm4)
          ((selectedSize imm5).otherLane imm4) ((selectedSize imm5).lane imm5)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ (dataSize_legal _)
          ((selectedSize imm5).otherLane_fits imm4) ((selectedSize imm5).lane_fits128 imm5)) _
        (hRdy.preparedConfig ready _ [])
    · simp only [modelFor, prog, good, ↓reduceIte]; rfl"""),
    ("InsGeneral", "step_ins_general", "ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert", 8, 42, 26,
     "(imm5 rn rd : BitVec 5)", "(himm5 : fld word 16 5 = imm5) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd)",
     "(fld word 0 5) (fld word 5 5) (fld word 16 5)", "rw [hrd, hrn, himm5]",
     "decodeFields imm5 rd rn _",
     """def prog (imm5 : BitVec 5) (d n : Fin 32) : Prog :=
  if valid imm5 then
    let selected := selectedSize imm5
    VectorResult.prog [] d (insValue .general selected (ElemSize.indexedWidth imm5) (selected.lane imm5) (selected.lane imm5) d n)
  else .raise (fun _ => .Error_Undefined ())""",
     "prog imm5 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩",
     """by_cases good : valid imm5 = true
    · simp only [modelFor, prog, good, ↓reduceIte]
      exact hVR.result_run (by exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        (insModel_run .general (selectedSize imm5) (ElemSize.indexedWidth imm5)
          ((selectedSize imm5).lane imm5) ((selectedSize imm5).lane imm5)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ (dataSize_legal _)
          ((selectedSize imm5).lane_fits imm5) ((selectedSize imm5).lane_fits128 imm5)) _
        (hRdy.preparedConfig ready _ [])
    · simp only [modelFor, prog, good, ↓reduceIte]; rfl"""),
]

parts_di = []
for name, thm, ctor, seg, seg_len, arm, params, hyps, fld_args, rw_flds, dec_call, prog_def, prog_app, exec_proof in dup_ins_specs:
    mask, val, see = form_rows[ctor]
    body = extract_defs_and_decode(name)
    model_app = prog_app.replace("prog ", "modelFor ", 1)
    parts_di.append(f"""namespace {name}
{body}

{prog_def}

theorem {thm} {{real : Type}} [Sail.SailReal real]
    {params}
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    {hyps} :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          ({prog_app})))).run s := by
  refine eodStep (m := {model_app}) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : {seg} < segs.length := by change {seg} < 16; decide
    let arm := segs[{seg}].get ⟨{arm}, by change {arm} < {seg_len}; decide⟩
    have hp : word &&& {mask} = {val} := pinned
    have hroute := decodeCertified (real := real) pc s {seg} hseg none {see} arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_{ctor}
      {fld_args} _ = _
    {rw_flds}
    exact {dec_call}
  · {exec_proof}

end {name}
""")

di_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorTransfer` DUP/INS (5 forms; ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorTransferDupIns

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hGPR : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

{"".join(parts_di)}

end IsaWitness.ModelIface.Decode.FormsStep.VectorTransferDupIns
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorTransferDupIns.lean", "w").write(di_mod)

# Build Smov, Umov, Tbl, Tbx in fast <=25s modules (split Q0/Q1 for Smov & Umov)
smov_ctor = "smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed"
smov_mask, smov_val, smov_see = form_rows[smov_ctor]
smov_body = extract_defs_and_decode("Smov").replace("ElemSize.tag, ", "ElemSize.tag, lane5, lowest5, lowestTag, ")
smov_q0_part = smov_body[:smov_body.index("private theorem decodeQ1")]
smov_q1_part = smov_body[smov_body.index("private theorem decodeQ1"):]
smov_q0_part = smov_q0_part.replace("private theorem decodeQ0", "theorem decodeQ0")

umov_ctor = "umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned"
umov_mask, umov_val, umov_see = form_rows[umov_ctor]
umov_body = extract_defs_and_decode("Umov").replace("ElemSize.tag, ", "ElemSize.tag, lane5, lowest5, lowestTag, ")
umov_defs_part = umov_body[:umov_body.index("private theorem decodeFields")]
umov_dec_part = umov_body[umov_body.index("private theorem decodeFields"):]
# Split Umov decodeFields into decodeQ0 (q = 0#1) and decodeQ1 (q = 1#1)
umov_simp = umov_dec_part[umov_dec_part.index("simp (config"):]
umov_q0_thm = f"""theorem decodeQ0 (imm5 : BitVec 5) (d n : BitVec 5) (s : State) :
    decode_{umov_ctor} d n imm5 (0#1) s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor imm5 (0#1) d ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases cases5 imm5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    {umov_simp}"""
umov_q1_thm = f"""theorem decodeQ1 (imm5 : BitVec 5) (d n : BitVec 5) (s : State) :
    decode_{umov_ctor} d n imm5 (1#1) s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor imm5 (1#1) d ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases cases5 imm5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    {umov_simp}"""

mov_q0_body = f"""namespace Smov
{smov_q0_part}
end Smov

namespace Umov
{umov_defs_part}
{umov_q0_thm}
end Umov
"""

def mk_mov_step(name, thm, ctor, seg, seg_len, arm, signed, mask, val, see, q1_part):
    return f"""namespace {name}
{q1_part}

def prog (imm5 : BitVec 5) (q : BitVec 1) (d : BitVec 5) (n : Fin 32) : Prog :=
  if valid imm5 q then
    let selected := selectedSize imm5
    moveProg (selected.lane imm5) d
      (moveValue {signed} (q == 1#1) selected (ElemSize.indexedWidth imm5) (selected.lane imm5) n)
  else .raise (fun _ => .Error_Undefined ())

theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (imm5 rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (himm5 : fld word 16 5 = imm5)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (prog imm5 q rd ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := modelFor imm5 q rd ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : {seg} < segs.length := by change {seg} < 16; decide
    let arm := segs[{seg}].get ⟨{arm}, by change {arm} < {seg_len}; decide⟩
    have hp : word &&& {mask} = {val} := pinned
    have hroute := decodeCertified (real := real) pc s {seg} hseg none {see} arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_{ctor}
      (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 30 1) _ = _
    rw [hrd, hrn, himm5, hq]
    rcases cases1 q with rfl | rfl
    · exact VectorTransfer{name}Q0.{name}.decodeQ0 imm5 rd rn _
    · exact decodeQ1 imm5 rd rn _
  · by_cases good : valid imm5 q = true
    · have validSize : moveAllowed {signed} (q == 1#1) (selectedSize imm5) = true := by
        cases yes : moveAllowed {signed} (q == 1#1) (selectedSize imm5)
        · simp [valid, yes] at good
        · rfl
      simp only [modelFor, prog, good, ↓reduceIte]
      exact moveModel_run {signed} (q == 1#1) (selectedSize imm5) (ElemSize.indexedWidth imm5)
        ((selectedSize imm5).lane imm5) rd ⟨rn.toNat, rn.isLt⟩ (dataSize_legal _)
        ((selectedSize imm5).lane_fits imm5) (moveAllowed_fits _ _ _ validSize) _
        (hRdy.preparedConfig ready _ [])
    · simp only [modelFor, prog, good, ↓reduceIte]; rfl

end {name}
"""

smov_q1_body = mk_mov_step("Smov", "step_smov", smov_ctor, 11, 34, 15, "true", smov_mask, smov_val, smov_see, smov_q1_part)
umov_q1_body = mk_mov_step("Umov", "step_umov", umov_ctor, 14, 36, 29, "false", umov_mask, umov_val, umov_see, umov_q1_thm)

tbl_parts = []
for name, thm, ctor, arm, is_tbl, op_bit in [
    ("Tbl", "step_tbl", "tbl_advsimd_aarch64_instrs_vector_transfer_vector_table", 25, "true", "0#1"),
    ("Tbx", "step_tbx", "tbx_advsimd_aarch64_instrs_vector_transfer_vector_table", 26, "false", "1#1"),
]:
    mask, val, see = form_rows[ctor]
    body = extract_defs_and_decode(name)
    model_app = f"tableModel {is_tbl} (q == 1#1) (len.toNat + 1) ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩"
    tbl_parts.append(f"""namespace {name}
{body}

def prog (q : BitVec 1) (len : BitVec 2) (d m n : Fin 32) : Prog :=
  VectorResult.prog [5019] d (tableValue {is_tbl} (q == 1#1) (len.toNat + 1) d m n)

theorem {thm} {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (rm : BitVec 5) (len : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.{ctor} s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.{ctor}
      = Form.value
      Form.{ctor})
    (hq : fld word 30 1 = q) (hrm : fld word 16 5 = rm)
    (hlen : fld word 13 2 = len) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.{ctor})
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (prog q len ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := {model_app}) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 14 < segs.length := by change 14 < 16; decide
    let arm := segs[14].get ⟨{arm}, by change {arm} < 36; decide⟩
    have hp : word &&& {mask} = {val} := pinned
    have hroute := decodeCertified (real := real) pc s 14 hseg none {see} arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    have hop : fld word 12 1 = {op_bit} := sliceOfMask (lo := 12) (len := 1) hp (by decide)
    change decode_{ctor}
      (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 2) (fld word 16 5) (fld word 30 1) _ = _
    rw [hrd, hrn, hop, hlen, hrm, hq]
    exact decodeFields q len rd rn rm _
  · exact hVR.result_run (dataSize_legal (q == 1#1))
      (tableModel_run {is_tbl} (q == 1#1) (len.toNat + 1) (Nat.zero_lt_succ _)
        ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
      (hRdy.preparedConfig ready _ [])

end {name}
""")

def mk_vt_mod(mod_name, doc, body_txt, extra_imp="", extra_open=""):
    return wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel
{extra_imp}public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorTransfer` {doc} (ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel
{extra_open}set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.{mod_name}

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hGPR : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

{body_txt}

end IsaWitness.ModelIface.Decode.FormsStep.{mod_name}
""")

open("IsaWitness/ModelIface/Decode/FormsStep/VectorTransferSmovQ0.lean", "w").write(
    mk_vt_mod("VectorTransferSmovQ0", "SMOV Q=0 decode", f"namespace Smov\n{smov_q0_part}\nend Smov\n"))
open("IsaWitness/ModelIface/Decode/FormsStep/VectorTransferUmovQ0.lean", "w").write(
    mk_vt_mod("VectorTransferUmovQ0", "UMOV Q=0 decode", f"namespace Umov\n{umov_defs_part}\n{umov_q0_thm}\nend Umov\n"))
open("IsaWitness/ModelIface/Decode/FormsStep/VectorTransferSmov.lean", "w").write(
    mk_vt_mod("VectorTransferSmov", "SMOV (1 form)", smov_q1_body,
              "public import IsaWitness.ModelIface.Decode.FormsStep.VectorTransferSmovQ0\n",
              "open IsaWitness.ModelIface.Decode.FormsStep.VectorTransferSmovQ0.Smov\n"))
open("IsaWitness/ModelIface/Decode/FormsStep/VectorTransferUmovTbl.lean", "w").write(
    mk_vt_mod("VectorTransferUmovTbl", "UMOV/TBL/TBX (3 forms)", umov_q1_body + "".join(tbl_parts),
              "public import IsaWitness.ModelIface.Decode.FormsStep.VectorTransferUmovQ0\n",
              "open IsaWitness.ModelIface.Decode.FormsStep.VectorTransferUmovQ0.Umov\n"))
print("Generated VectorTransferDupIns (5), SmovQ0, UmovQ0, Smov (1), UmovTbl (3)")
