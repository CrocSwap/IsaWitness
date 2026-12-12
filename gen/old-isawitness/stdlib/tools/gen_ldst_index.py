#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate the general-register LDR*/STR* (immediate, pre-index and post-index), LDUR*/STUR* (unscaled) and
LDTR*/STTR* (unprivileged) forms on the LOAD/STORE kit.

Every form: `size 111 0 00 opc 0 imm9 xx Rn Rt`, decoded through `LdstSegments.decodeCertified`, three decode draws,
then the writeback-overlap choice when `n = t` and `n != 31` (`wbDecodeLD`/`wbDecodeST`, in `EodCases` form), then
the `signed_post_idx` execute with writeback (`loadW_run`/`storeW_run`). The unscaled forms (bits 11:10 = 00) have no
writeback, so no overlap choice, and the `signed_offset_normal` execute (`loadN_run`/`storeN_run`); the unprivileged
forms (bits 11:10 = 10) likewise, on the `signed_offset_unpriv` execute (`loadUP_run`/`storeUP_run`)."""
from argparse import ArgumentParser

from gen_reg_data import HEADER, STD

from module_header import module_source as lean_module_source

V = "(1#1 +++ x.v)"
# name, decoder stem, unsigned SEE, mask/value stem (unsigned value), size, opc, v position, load?, signed, dsz, regsize
FORMS = [
    ("Ldr", "ldr_imm_gen", 630, V, "0b01#2", 30, True, False,
     "if x.v = 1#1 then 64 else 32", "if x.v = 1#1 then 64 else 32"),
    ("Ldrb", "ldrb_imm", 633, "0b00#2", "0b01#2", None, True, False, "8", "32"),
    ("Ldrh", "ldrh_imm", 636, "0b01#2", "0b01#2", None, True, False, "16", "32"),
    ("Ldrsb", "ldrsb_imm", 639, "0b00#2", V, 22, True, True, "8", "if x.v = 1#1 then 32 else 64"),
    ("Ldrsh", "ldrsh_imm", 642, "0b01#2", V, 22, True, True, "16", "if x.v = 1#1 then 32 else 64"),
    ("Ldrsw", "ldrsw_imm", 645, "0b10#2", "0b10#2", None, True, True, "32", "64"),
    ("Str", "str_imm_gen", 648, V, "0b00#2", 30, False, False,
     "if x.v = 1#1 then 64 else 32", "if x.v = 1#1 then 64 else 32"),
    ("Strb", "strb_imm", 651, "0b00#2", "0b00#2", None, False, False, "8", "32"),
    ("Strh", "strh_imm", 654, "0b01#2", "0b00#2", None, False, False, "16", "32"),
]
# Unsigned-offset decode draw base; post-index draws base - 6, pre-index base - 3.
BASE = {"ldr_imm_gen": 4471, "ldrb_imm": 4480, "ldrh_imm": 4489, "ldrsb_imm": 4498, "ldrsh_imm": 4507,
        "ldrsw_imm": 4516, "str_imm_gen": 4525, "strb_imm": 4534, "strh_imm": 4543}
# The model's assertion text for the load (index 0) and store (index 1) overlap checks: (pre, post) line numbers.
LINES = {"ldr_imm_gen": (33007, 32921), "ldrb_imm": (33265, 33179), "ldrh_imm": (33523, 33437),
         "ldrsb_imm": (33781, 33695), "ldrsh_imm": (34039, 33953), "ldrsw_imm": (34297, 34211),
         "str_imm_gen": (34555, 34469), "strb_imm": (34813, 34727), "strh_imm": (35071, 34985)}


def msg(stem, pre, load):
    line = LINES[stem][0 if pre else 1] + (0 if load else 19)
    col = "113-{0}.114".format(line) if load else "107-{0}.108".format(line)
    return f'"sail-inputs/15-instrs64.sail:{line}.{col}"'


UNSIGNED = {"ldr_imm_gen": (0xBFC00000, 0xB9400000), "ldrb_imm": (0xFFC00000, 0x39400000),
            "ldrh_imm": (0xFFC00000, 0x79400000), "ldrsb_imm": (0xFF800000, 0x39800000),
            "ldrsh_imm": (0xFF800000, 0x79800000), "ldrsw_imm": (0xFFC00000, 0xB9800000),
            "str_imm_gen": (0xBFC00000, 0xB9000000), "strb_imm": (0xFFC00000, 0x39000000),
            "strh_imm": (0xFFC00000, 0x79000000)}


# Unscaled: decoder stem, SEE, decode draw base, the model's overlap assertion line (load; the store's is + 19).
NORMAL = {"ldr_imm_gen": ("ldur_gen", 680, 4616, 37599), "ldrb_imm": ("ldurb", 681, 4619, 37689),
          "ldrh_imm": ("ldurh", 682, 4622, 37779), "ldrsb_imm": ("ldursb", 683, 4625, 37869),
          "ldrsh_imm": ("ldursh", 684, 4628, 37959), "ldrsw_imm": ("ldursw", 685, 4631, 38049),
          "str_imm_gen": ("stur_gen", 687, 4637, 38229), "strb_imm": ("sturb", 688, 4640, 38319),
          "strh_imm": ("sturh", 689, 4643, 38409)}
# Unprivileged: as NORMAL.
UNPRIV = {"ldr_imm_gen": ("ldtr", 669, 4585, 36647), "ldrb_imm": ("ldtrb", 670, 4588, 36733),
          "ldrh_imm": ("ldtrh", 671, 4591, 36819), "ldrsb_imm": ("ldtrsb", 672, 4594, 36905),
          "ldrsh_imm": ("ldtrsh", 673, 4597, 36991), "ldrsw_imm": ("ldtrsw", 674, 4600, 37077),
          "str_imm_gen": ("sttr", 675, 4603, 37163), "strb_imm": ("sttrb", 676, 4606, 37249),
          "strh_imm": ("sttrh", 677, 4609, 37335)}


def mask_value(stem, pre):
    """The inventory mask/value: bit 24 clear, bit 21 clear, bits 11:10 = 11 (pre) or 01 (post)."""
    mask, value = UNSIGNED[stem]
    mask = mask | 0x01200C00
    value = (value & ~0x01000000) | {True: 0x0C00, False: 0x0400, None: 0, "unpriv": 0x0800}[pre]
    return f"0x{mask:08X}#32", f"0x{value:08X}#32"


def segment_arm(see):
    return (5, see - 602, 46) if see < 648 else (6, see - 648, 40) if see < 688 else (7, see - 688, 42)


def field(name, lo, width, rhs):
    return f"""private theorem field_{name} (x : Fields) : (encode x).extractLsb' {lo} {width} = {rhs} := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate {width} (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega
"""


def module(name, stem, see_u, size, opc, vpos, load, signed, dsz, regsize, pre):
    """`pre`: True (pre-index), False (post-index), None (unscaled) or "unpriv" (unprivileged)."""
    unpriv = pre == "unpriv"
    normal = pre is None or unpriv
    mode = "unpriv" if unpriv else "normal" if normal else "pre" if pre else "post"
    mask, value = mask_value(stem, pre)
    if normal:
        nstem, see, k0, line = (UNPRIV if unpriv else NORMAL)[stem]
        form = f"{nstem}_aarch64_instrs_memory_single_general_immediate_signed_offset_{mode}"
        bits = "0b10#2" if unpriv else "0b00#2"
    else:
        see = see_u - 1 if pre else see_u - 2
        form = f"{stem}_aarch64_instrs_memory_single_general_immediate_signed_{mode}_idx"
        bits = "0b11#2" if pre else "0b01#2"
        k0 = BASE[stem] - (3 if pre else 6)
    seg, arm, count = segment_arm(see)
    decoder = f"decode_{form}"
    k1, k2 = k0 + 1, k0 + 2
    hasv = vpos is not None
    fields = ("  v : BitVec 1\n" if hasv else "") + "  imm9 : BitVec 9\n  Rn : BitVec 5\n  Rt : BitVec 5\n"
    lemmas = [field("size", 30, 2, size), field("opc", 22, 2, opc), field("imm9", 12, 9, "x.imm9"),
              field("Rn", 5, 5, "x.Rn"), field("Rt", 0, 5, "x.Rt")]
    inj_fields = ["imm9", "Rn", "Rt"]
    onto = ["word.extractLsb' 12 9", "word.extractLsb' 5 5", "word.extractLsb' 0 5"]
    if hasv:
        lemmas.append(field("v", vpos, 1, "x.v"))
        inj_fields = ["v"] + inj_fields
        onto = [f"word.extractLsb' {vpos} 1"] + onto
    inj = "\n".join(f"  have h_{f} := field_{f} x; rw [h, field_{f}] at h_{f}" for f in inj_fields)
    pattern = "⟨v, imm9, Rn, Rt⟩" if hasv else "⟨imm9, Rn, Rt⟩"
    split = "rcases bit1_cases v with rfl | rfl <;>\n    " if hasv else ""
    if size == V:
        normalize = "dsimp only" if normal else "dsimp only at ho hq ⊢"
        split += normalize + " <;>\n    "
    vsplit = "rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, h] <;>\n    " if hasv else "simp only [dsz, regsz]\n  "
    memop = ".MemOp_LOAD" if load else ".MemOp_STORE"
    sgn = "true" if signed else "false"
    post = "false" if pre else "true"
    if load:
        body_args = "(wb wbU : Bool)"
        exec_call = (f"execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) {memop} x.Rn.toNat "
                     f"false\n    (offset x) {post} (regsz x) false {sgn} x.Rt.toNat true wbU wb")
        prog = f"loadProg 4463 4464 (dsz x) (regsz x) {sgn} x.Rn x.Rt (offset x) {post} wb wbU true"
        D = f"wbOverlapLD b (overlap x) fun wb wbU => {prog}"
        reads = f"wbOverlapLD_reads b _ fun _ _ => loadProg_reads _ _ _ _ _ _ _ _ _ _ _ _"
        block = f"wbDecodeLD c0 (overlap x) {msg(stem, pre, True)} (execBody x)"
        run_lemma = "wbDecodeLD_run _"
        exec_binders = "(wb wbU : Bool)"
        exec_lhs = "execBody x wb wbU u"
        exec_rhs = f"({prog}).run u"
        exec_run = f"exact loadW_run _ _ {sgn} (by decide) (by decide) (by decide) x.Rn x.Rt (offset x) {post} wb wbU true u hm"
        hmk = "fun wb wbU u hu => exec x wb wbU u (memReady_regs hu hm)"
    else:
        body_args = "(rtU : Bool)"
        exec_call = (f"execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (dsz x) {memop} x.Rn.toNat "
                     f"false\n    (offset x) {post} (regsz x) rtU false x.Rt.toNat true false true")
        prog = f"storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) {post} true false rtU true"
        D = f"wbOverlapST b (overlap x) fun rtU => {prog}"
        reads = f"wbOverlapST_reads b _ fun _ => storeProg_reads _ _ _ _ _ _ _ _ _ _ _"
        block = f"wbDecodeST (overlap x) {msg(stem, pre, False)} (execBody x)"
        run_lemma = "wbDecodeST_run"
        exec_binders = "(rtU : Bool)"
        exec_lhs = "execBody x rtU u"
        exec_rhs = f"({prog}).run u"
        exec_run = f"exact storeW_run _ (by decide) _ x.Rn x.Rt (offset x) {post} true false rtU true u hm"
        hmk = "fun rtU u hu => exec x rtU u (memReady_regs hu hm)"
    if normal:
        tcx = "(x.Rn.toNat != 31)"
        lmsg = f'"sail-inputs/15-instrs64.sail:{line}.113-{line}.114"'
        smsg = f'"sail-inputs/15-instrs64.sail:{line + 19}.107-{line + 19}.108"'
        nexec = f"execute_aarch64_instrs_memory_single_general_immediate_signed_offset_{mode}"
        if load:
            exec_call = (f"{nexec} (dsz x) {memop} x.Rn.toNat false\n    (offset x) false (regsz x) false {sgn} x.Rt.toNat "
                         f"(tc x) false false")
            prog = f"loadProg 4614 4615 (dsz x) (regsz x) {sgn} x.Rn x.Rt (offset x) false false false (tc x)"
            if unpriv:
                prog = f"Prog.bump 4583 (loadProg 4584 1676 (dsz x) (regsz x) {sgn} x.Rn x.Rt (offset x) false false false (tc x))"
            D = f"wbOverlapLD b false fun _ _ => {prog}"
            block = f"wbDecodeLD c0 false {lmsg} (execBody x)"
            exec_rhs = f"({prog}).run u"
            exec_run = (f"exact {'loadUP_run' if unpriv else 'loadN_run'} _ _ {sgn} (by decide) (by decide) (by decide) x.Rn "
                        f"x.Rt (offset x) false false false (tc x) u hm")
            if unpriv:
                reads = "wbOverlapLD_reads b _ fun _ _ => unprivLoad_reads _ _ _ _ _ _ _ _ _ _"
        else:
            exec_call = (f"{nexec} (dsz x) {memop} x.Rn.toNat false\n    (offset x) false (regsz x) rtU false x.Rt.toNat "
                         f"(tc x) false false")
            prog = f"storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false rtU (tc x)"
            if unpriv:
                prog = f"Prog.bump 4583 (storeProg 4584 1676 (dsz x) x.Rn x.Rt (offset x) false false false rtU (tc x))"
            D = f"wbOverlapST b false fun rtU => {prog}"
            block = f"wbDecodeST false {smsg} (execBody x)"
            exec_rhs = f"({prog}).run u"
            exec_run = (f"exact {'storeUP_run' if unpriv else 'storeN_run'} _ (by decide) _ x.Rn x.Rt (offset x) false false false "
                        f"rtU (tc x) u hm")
            if unpriv:
                reads = "wbOverlapST_reads b _ fun _ => unprivStore_reads _ _ _ _ _ _ _ _ _"
    kind = "load" if load else "store"
    fx = ("wbOverlapLD_fx b _ fun _ _ => loadProg_fx _ _ _ _ _ _ _ _ _ _ _ _" if load
          else "wbOverlapST_fx b _ fun _ => storeProg_fx _ _ _ _ _ _ _ _ _ _ _")
    if unpriv:
        fx = ("wbOverlapLD_fx b _ fun _ _ => unprivLoad_fx _ _ _ _ _ _ _ _ _ _" if load
              else "wbOverlapST_fx b _ fun _ => unprivStore_fx _ _ _ _ _ _ _ _ _")
    simpset = """simp (config := {decide := true}) [
        DECODER, undefined_MemOp, wbDecodeLD, wbDecodeST,TC
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz, offset, ho, hq,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl""".replace("DECODER", decoder).replace(
        "TC", " tc," if normal else "").replace("offset, ho, hq,", "offset," if normal else "offset, ho, hq,")
    if load:
        body = "refine ⟨?_, ?_⟩; rotate_left; (" + simpset + "); all_goals exact .Constraint_NONE"
    else:
        body = simpset
    exists = "∃ c0," if load else ""
    intro = "refine ⟨_, ?_⟩\n  " if load else ""
    obtain = "obtain ⟨_, hd⟩ := decodeBody x { s with regs := Register.SEE.set " + str(see) + " s.regs }\n  " if load else ""
    hd = "hd" if load else "decodeBody"
    title = f"{name.upper()} (immediate, {mode}-index)"
    ns = f"{name}Imm{mode.capitalize()}"
    if unpriv:
        name = name.replace("dr", "dtr").replace("tr", "ttr", 1) if name.startswith("St") else name.replace("dr", "dtr")
        title = f"{name.upper()} (unprivileged immediate)"
        ns = name
        decode_body = f"""  rcases x with {pattern}
  {split}({body})"""
    elif normal:
        name = name.replace("dr", "dur").replace("tr", "tur")
        title = f"{name.upper()} (unscaled immediate)"
        ns = name
        decode_body = f"""  rcases x with {pattern}
  {split}({body})"""
    else:
        decode_body = f"""  have ho : overlap x = decide (x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31) := by
    unfold overlap; rw [Bool.eq_iff_iff]; simp
  by_cases hP : x.Rn.toNat = x.Rt.toNat ∧ ¬x.Rn.toNat = 31
  · rw [decide_eq_true hP] at ho
    have hq := eq_true hP
    rcases x with {pattern}
    {split}({body})
  · rw [decide_eq_false hP] at ho
    have hq := eq_false hP
    rcases x with {pattern}
    {split}({body})"""
    if normal:
        defs = """/-- Tag-checked unless the base is SP. -/
def tc (x : Fields) : Bool := x.Rn.toNat != 31"""
        kitimport = "import IsaWitness.Std.Kit.LoadStore.Unpriv\n" if unpriv else "import IsaWitness.Std.Kit.LoadStore.Normal\n"
        what = (f"a general-register {kind} at EL0 privilege (no writeback)" if unpriv
                else f"a general-register {kind} (unscaled offset, no writeback)")
    else:
        defs = """/-- The writeback overlaps the transfer register. -/
def overlap (x : Fields) : Bool := (x.Rn.toNat == x.Rt.toNat) && (x.Rn.toNat != 31)"""
        kitimport = ""
        what = f"a general-register {kind} with writeback"
    return f"""{HEADER}
import IsaWitness.Std.Decode.LdstSegments
import IsaWitness.Std.Kit.LoadStore.Effects
{kitimport}import IsaWitness.Std.Inventory

/-! {title}: {what}. Generated by `tools/gen_ldst_index.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstSegments
open IsaWitness.Std.LdstKit IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubImm (bit1_cases)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.LoadStore.{ns}

abbrev form : Form := .«{form}»

structure Fields where
{fields}
def encode (x : Fields) : BitVec 32 :=
  {size} +++ 0b111000#6 +++ {opc} +++ 0b0#1 +++ x.imm9 +++ {bits} +++ x.Rn +++ x.Rt

{chr(10).join(lemmas)}
theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& {mask} = {value}
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
{inj}
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) : ∃ x, encode x = word := by
  refine ⟨⟨{", ".join(onto)}⟩, ?_⟩
  replace h : word &&& {mask} = {value} := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {{decide := true}}))
  omega

private theorem binding (x : Fields) : Binding (encode x) {see}
    ({decoder} x.Rt x.Rn x.imm9 {opc} {size}) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& {mask} = {value} := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : {seg} < segments.length := by
    change {seg} < 9
    decide
  let arm := List.get segments[{seg}] ⟨{arm}, by change {arm} < {count}; decide⟩
  have winner : segments[{seg}].find? (fun entry => entry.route.see == {see}) = some arm := by
    rfl
  have certificate : certifiedSegment catalog {seg} {mask} {value} none {see} = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s {seg} segmentIndex none {see} arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  rw [exactCall]
  change {decoder}
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 12 9)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    {{ s with regs := Register.SEE.set {see} s.regs }} = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_imm9, field_opc, field_size]

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := {dsz}

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := {regsize}

def offset (x : Fields) : BitVec 64 := sign_extend x.imm9 64

{defs}

noncomputable def execBody (x : Fields) {body_args} : SailM Unit :=
  {exec_call}

private theorem decodeBody (x : Fields) (s : State) : {exists}
    {decoder} x.Rt x.Rn x.imm9 {opc} {size} s =
      {block} (bumpState {k2} (bumpState {k1} (bumpState {k0} s))) := by
{decode_body}

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog := {D}

private theorem exec (x : Fields) {exec_binders} (u : State) (hm : MemReady u) : {exec_lhs} = {exec_rhs} := by
  unfold execBody
  {vsplit}{exec_run}

theorem decode_eq : EodCases.DecodeEq form encode D [{k0}, {k1}, {k2}] := by
  intro b real _ x pc s ready hb
  {obtain}rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready), {hd}]
  have hm := memReady_decode form.seeIndex [{k0}, {k1}, {k2}] (memReady_of ready)
  simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D]
  exact {run_lemma} b _ _ _ _ _ hb hm.nRW hm.aa64el0 ({hmk})

noncomputable def spec : FormSpec form :=
  EodCases.spec D [{k0}, {k1}, {k2}] ldstReads (fun b x => {reads}) encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

noncomputable def effects : FormEffects spec :=
  EodEffects.effects D [{k0}, {k1}, {k2}] ldstReads _ encode (fun b x => {fx})

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec
#print axioms step

end IsaWitness.Std.Forms.LoadStore.{ns}
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()
    for row in FORMS:
        for pre in (True, False, None, "unpriv"):
            if pre == "unpriv":
                fname = row[0].replace("dr", "dtr").replace("tr", "ttr", 1) if row[0].startswith("St") else row[0].replace("dr", "dtr")
                path = STD / f"Forms/LoadStore/Unpriv/{fname}.lean"
            elif pre is None:
                fname = row[0].replace("dr", "dur").replace("tr", "tur")
                path = STD / f"Forms/LoadStore/Unscaled/{fname}.lean"
            else:
                fname = row[0] + ("Pre" if pre else "Post")
                path = STD / f"Forms/LoadStore/Index/{fname}.lean"
            if args.names and fname not in args.names:
                continue
            source = module(*row, pre)
            source = lean_module_source(source)
            if args.check:
                assert path.read_text() == source, path
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(source)


if __name__ == "__main__":
    main()
