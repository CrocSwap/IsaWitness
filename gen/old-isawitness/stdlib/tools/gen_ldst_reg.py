#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate the general-register LDR*/STR* (register offset) forms on the LOAD/STORE kit.

Every form: `size 111 0 00 opc 1 Rm option S 10 Rn Rt`, decoded through `LdstSegments.decodeCertified`: UNDEF for
`option<1> = 0`, else three decode draws and the end of decode (`regDecode`, `EodCases`), then the register-offset
execute (`ExtendReg` then the shared body, `regLoad_run`/`regStore_run`). No writeback, so no overlap choice."""
from argparse import ArgumentParser

from gen_reg_data import HEADER, STD

from module_header import module_source as lean_module_source

V = "(1#1 +++ x.v)"
# name, decoder stem, SEE, size, opc, v position, load?, signed, dsz, regsize, scale, mask, value, first draw
FORMS = [
    ("Ldr", "ldr_reg_gen", 655, V, "0b01#2", 30, True, False,
     "if x.v = 1#1 then 64 else 32", "if x.v = 1#1 then 64 else 32", "if x.v = 1#1 then 3 else 2",
     0xBFE00C00, 0xB8600800, 4548),
    ("Ldrb", "ldrb_reg", 656, "0b00#2", "0b01#2", None, True, False, "8", "32", "0", 0xFFE00C00, 0x38600800, 4551),
    ("Ldrh", "ldrh_reg", 657, "0b01#2", "0b01#2", None, True, False, "16", "32", "1", 0xFFE00C00, 0x78600800, 4554),
    ("Ldrsb", "ldrsb_reg", 658, "0b00#2", V, 22, True, True, "8", "if x.v = 1#1 then 32 else 64", "0",
     0xFFA00C00, 0x38A00800, 4557),
    ("Ldrsh", "ldrsh_reg", 659, "0b01#2", V, 22, True, True, "16", "if x.v = 1#1 then 32 else 64", "1",
     0xFFA00C00, 0x78A00800, 4560),
    ("Ldrsw", "ldrsw_reg", 660, "0b10#2", "0b10#2", None, True, True, "32", "64", "2", 0xFFE00C00, 0xB8A00800, 4563),
    ("Str", "str_reg_gen", 662, V, "0b00#2", 30, False, False,
     "if x.v = 1#1 then 64 else 32", "if x.v = 1#1 then 64 else 32", "if x.v = 1#1 then 3 else 2",
     0xBFE00C00, 0xB8200800, 4569),
    ("Strb", "strb_reg", 663, "0b00#2", "0b00#2", None, False, False, "8", "32", "0", 0xFFE00C00, 0x38200800, 4572),
    ("Strh", "strh_reg", 664, "0b01#2", "0b00#2", None, False, False, "16", "32", "1", 0xFFE00C00, 0x78200800, 4575),
]


def segment_arm(see):
    return (5, see - 602, 46) if see < 648 else (6, see - 648, 40)


def field(name, lo, width, rhs):
    return f"""private theorem field_{name} (x : Fields) : (encode x).extractLsb' {lo} {width} = {rhs} := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate {width} (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega
"""


def module(name, stem, see, size, opc, vpos, load, signed, dsz, regsize, scale, mask, value, k0):
    seg, arm, count = segment_arm(see)
    mask, value = f"0x{mask:08X}#32", f"0x{value:08X}#32"
    form = f"{stem}_aarch64_instrs_memory_single_general_register"
    decoder = f"decode_{form}"
    ks = f"[{k0}, {k0 + 1}, {k0 + 2}]"
    hasv = vpos is not None
    fields = ("  v : BitVec 1\n" if hasv else "") + "  Rm : BitVec 5\n  opt : BitVec 3\n  S : BitVec 1\n  Rn : BitVec 5\n  Rt : BitVec 5\n"
    lemmas = [field("size", 30, 2, size), field("opc", 22, 2, opc), field("Rm", 16, 5, "x.Rm"),
              field("opt", 13, 3, "x.opt"), field("S", 12, 1, "x.S"), field("Rn", 5, 5, "x.Rn"),
              field("Rt", 0, 5, "x.Rt")]
    inj_fields = ["Rm", "opt", "S", "Rn", "Rt"]
    onto = ["word.extractLsb' 16 5", "word.extractLsb' 13 3", "word.extractLsb' 12 1", "word.extractLsb' 5 5",
            "word.extractLsb' 0 5"]
    if hasv:
        lemmas.append(field("v", vpos, 1, "x.v"))
        inj_fields = ["v"] + inj_fields
        onto = [f"word.extractLsb' {vpos} 1"] + onto
    inj = "\n".join(f"  have h_{f} := field_{f} x; rw [h, field_{f}] at h_{f}" for f in inj_fields)
    pattern = "⟨v, Rm, opt, S, Rn, Rt⟩" if hasv else "⟨Rm, opt, S, Rn, Rt⟩"
    vsplit = "rcases bit1_cases v with rfl | rfl <;>\n    " if hasv else ""
    normalize = "dsimp only <;>\n    " if size == V else ""
    xvsplit = "rcases bit1_cases x.v with h | h <;> simp only [dsz, regsz, scale, h] <;>\n    " if hasv else "simp only [dsz, regsz, scale]\n  "
    memop = ".MemOp_LOAD" if load else ".MemOp_STORE"
    sgn = "true" if signed else "false"
    if load:
        exec_call = (f"execute_aarch64_instrs_memory_single_general_register (dsz x) (kind x.opt) x.Rm.toNat {memop}\n"
                     f"    x.Rn.toNat false false (regsz x) false (shiftOf x) {sgn} x.Rt.toNat true false false")
        prog = f"regLoadProg (dsz x) (regsz x) {sgn} x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)"
        reads = "regLoadProg_reads _ _ _ _ _ _ _ _"
        fx = "regLoadProg_fx _ _ _ _ _ _ _ _"
        exec_run = f"exact regLoad_run _ _ {sgn} (by decide) (by decide) (by decide) x.Rn x.Rt x.Rm _ _ (shiftOf_le x) u hm"
    else:
        exec_call = (f"execute_aarch64_instrs_memory_single_general_register (dsz x) (kind x.opt) x.Rm.toNat {memop}\n"
                     f"    x.Rn.toNat false false (regsz x) false (shiftOf x) false x.Rt.toNat true false false")
        prog = f"regStoreProg (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)"
        reads = "regStoreProg_reads _ _ _ _ _ _"
        fx = "regStoreProg_fx _ _ _ _ _ _"
        exec_run = f"exact regStore_run _ (by decide) _ x.Rn x.Rt x.Rm _ _ (shiftOf_le x) u hm"
    kind_word = "load" if load else "store"
    simpset = """simp (config := {decide := true}) [
        DECODER, undefined_MemOp, regOkM, regUndefM, DecodeRegExtend, kind,
        undefined_bool_at, PreSail.undefined_bool_at, undefined_Constraint, internal_pick_at,
        PreSail.internal_pick_at, Sail.BitVec.access, Sail.BitVec.join1, execBody, dsz, regsz, scale, shiftOf,
        BtiStep.bumpsState, List.foldl,
        bumpState, bind, EStateM.bind, pure, EStateM.pure, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, Sail.Int.toNatChecked,
        Int.toNatChecked, shiftl8, natCast_bne31, natCast_beq] <;> rfl""".replace("DECODER", decoder)
    title = f"{name.upper()} (register)"
    return f"""{HEADER}
import IsaWitness.Std.Decode.LdstSegments
import IsaWitness.Std.Kit.LoadStore.RegOffset
import IsaWitness.Std.Inventory

/-! {title}: a general-register {kind_word} at `X[n] + extend(X[m]) << shift`. Generated by
`tools/gen_ldst_reg.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstSegments
open IsaWitness.Std.LdstKit IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubImm (bit1_cases)
open IsaWitness.Std.Forms.AddSubExtend (kind)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.LoadStore.{name}Reg

abbrev form : Form := .«{form}»

structure Fields where
{fields}
def encode (x : Fields) : BitVec 32 :=
  {size} +++ 0b111000#6 +++ {opc} +++ 0b1#1 +++ x.Rm +++ x.opt +++ x.S +++ 0b10#2 +++ x.Rn +++ x.Rt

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
    ({decoder} x.Rt x.Rn x.S x.opt x.Rm {opc} {size}) := by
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
    (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 12 1)
    (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5)
    (Sail.BitVec.slice (encode x) 22 2) (Sail.BitVec.slice (encode x) 30 2)
    {{ s with regs := Register.SEE.set {see} s.regs }} = _
  simp only [Sail.BitVec.slice, field_Rt, field_Rn, field_S, field_opt, field_Rm, field_opc, field_size]

/-- The transfer size in bits. -/
def dsz (x : Fields) : Nat := {dsz}

/-- The register size in bits. -/
def regsz (x : Fields) : Nat := {regsize}

/-- `log2` of the transfer size in bytes. -/
def scale (x : Fields) : Nat := {scale}

/-- The offset shift: `scale` when `S` is set. -/
def shiftOf (x : Fields) : Nat := if x.S = 1#1 then scale x else 0

theorem shiftOf_le (x : Fields) : shiftOf x ≤ 4 := by
  unfold shiftOf scale
  split <;> (try split) <;> omega

noncomputable def execBody (x : Fields) : SailM Unit :=
  {exec_call}

private theorem decodeBody (x : Fields) (s : State) :
    {decoder} x.Rt x.Rn x.S x.opt x.Rm {opc} {size} s =
      (if x.opt.getLsbD 1 then regOkM (execBody x) (BtiStep.bumpsState {ks} s) else regUndefM s) := by
  rcases x with {pattern}
  {vsplit}rcases bit1_cases S with rfl | rfl <;>
    rcases bit3_cases opt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    {normalize}({simpset})

/-- The decode as a program, for each FEAT_BTI value. -/
def D (b : Bool) (x : Fields) : Prog :=
  regDecode (x.opt.getLsbD 1) b {ks} ({prog})

private theorem exec (x : Fields) (u : State) (hm : MemReady u) : execBody x u = ({prog}).run u := by
  unfold execBody
  {xvsplit}{exec_run}

theorem decode_eq : EodCases.DecodeEq form encode D [] := by
  intro b real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready), decodeBody]
  have hm := memReady_decode form.seeIndex [] (memReady_of ready)
  simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D]
  exact regDecode_run _ b _ _ _ _ hb hm.nRW hm.aa64el0 (fun u hu => exec x u (memReady_regs hu hm))

noncomputable def spec : FormSpec form :=
  EodCases.spec D [] ldstReads (fun b x => regDecode_reads _ b _ ({reads})) encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

noncomputable def effects : FormEffects spec :=
  EodEffects.effects D [] ldstReads _ encode (fun b x => regDecode_fx _ b _ ({fx}))

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec
#print axioms step

end IsaWitness.Std.Forms.LoadStore.{name}Reg
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()
    for row in FORMS:
        if args.names and row[0] not in args.names:
            continue
        path = STD / f"Forms/LoadStore/Reg/{row[0]}.lean"
        source = module(*row)
        source = lean_module_source(source)
        if args.check:
            assert path.read_text() == source, path
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source)


if __name__ == "__main__":
    main()
