#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate exact bindings and field embeddings for register data-processing forms."""

from dataclasses import dataclass
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
STD = ROOT / "IsaWitness/Std"
MODEL = ROOT / ".model/ArmFull/Fn/M1049.lean"
HEADER = """ /-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/""".lstrip()


@dataclass(frozen=True)
class Field:
    name: str
    low: int
    width: int

    @property
    def high(self):
        return self.low + self.width - 1


def inventory(form, *, floor=None, reserved="[]"):
    pattern = rf"^  \| \.«{form}» => (.+)$"
    row = re.findall(pattern, (STD / "Inventory.lean").read_text(), re.MULTILINE)
    assert row[4:6] == ["none" if floor is None else f"some {floor}", reserved], (form, row[4:6])
    return int(row[1].removesuffix("#32"), 16), int(row[2].removesuffix("#32"), 16), int(row[3])


def pack(fields, mask, value, width=32):
    fields = {field.high: field for field in fields}
    chunks = []
    bit = width - 1
    while bit >= 0:
        if bit in fields:
            field = fields[bit]
            assert (mask >> field.low) & ((1 << field.width) - 1) == 0
            chunks.append(f"x.{field.name}")
            bit = field.low - 1
            continue
        high = bit
        while bit >= 0 and bit not in fields:
            assert mask & (1 << bit), (hex(mask), bit)
            bit -= 1
        fixed_width = high - bit
        chunks.append(f"{(value >> (bit + 1)) & ((1 << fixed_width) - 1)}#{fixed_width}")
    return " +++ ".join(chunks)


def encoding(form, mask, value, fields):
    fields = tuple(sorted(fields, key=lambda f: f.low, reverse=True))
    members = chr(10).join(f"  {f.name} : BitVec {f.width}" for f in fields)
    body = pack(fields, mask, value)
    projections = chr(10).join(f"""private theorem field_{f.name} (x : Fields) :
    (encode x).extractLsb' {f.low} {f.width} = x.{f.name} := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate {f.width} (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega
""" for f in fields)
    field_eqs = chr(10).join(f"  have h_{f.name} := field_{f.name} x\n  rw [h, field_{f.name}] at h_{f.name}"
                              for f in fields)
    extraction = ", ".join(f"word.extractLsb' {f.low} {f.width}" for f in fields)
    return f"""abbrev form : Form := .«{form}»

structure Fields where
{members}

def encode (x : Fields) : BitVec 32 := {body}

{projections}
private theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& {mask:#x}#32 = {value:#x}#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega

private theorem encode_inj : Function.Injective encode := by
  intro x y h
{field_eqs}
  cases x; cases y; simp_all

private theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨{extraction}⟩, ?_⟩
  replace h : word &&& {mask:#x}#32 = {value:#x}#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {{decide := true}}))
  omega
"""


def fixed_slice(low, width, value):
    return f"""  have slice_{low}_{width} : (encode x).extractLsb' {low} {width} = {value}#{width} := by
    exact sliceOfMask (lo := {low}) (len := {width}) (encode_mask x) (by decide)
"""


def register_binding(decoder, see, mask, value, fields, arguments, *, immediate=False, floor=None, carrier=False, segments=(), extra_setup="", extra_facts=(), dispatcher_source=None):
    module = MODEL.with_name("M0955.lean") if immediate else MODEL
    dispatch_name = "__DecodeA64_DataProcImm" if immediate else "__DecodeA64_DataProcReg"
    if dispatcher_source is not None:
        assert not immediate
        module, dispatch_name = dispatcher_source
    if segments:
        assert not immediate
        if dispatcher_source is None:
            dispatch_name = "__DecodeA64_DataProcFPSIMD"
        bodies = []
        for path, name in segments:
            source = " ".join(path.read_text().split())
            body = source.split(f"def {name} ", 1)[1].split(" def ", 1)[0]
            bodies.append(body)
        dispatcher = " ".join(bodies)
    else:
        dispatcher = " ".join(module.read_text().split()).split(f"def {dispatch_name} ", 1)[1]
    prefix = dispatcher.split(f"({decoder} ", 1)[0]
    assert len(prefix) < len(dispatcher), decoder
    equality = r"extractLsb\s+__opcode\s+(\d+)\s+(\d+)\)\)\s*==\s*\((0[xXbB][0-9a-fA-F]+|\d+)#\d+"
    tests = {(int(hi), int(lo), int(tag, 0)) for hi, lo, tag in re.findall(equality, prefix)}
    projections = {(lo, 1 + hi - lo) for hi, lo, _ in tests}
    fields = {(f.low, f.width): f.name for f in fields}
    fixed_args = {(lo, width) for lo, width, field in arguments if field is None}
    projections |= fixed_args
    constants = []
    facts = []
    for lo, width in sorted(projections):
        bits = (1 << width) - 1
        if (mask >> lo) & bits == bits:
            constants.append(fixed_slice(lo, width, (value >> lo) & bits))
            facts.append(f"slice_{lo}_{width}")
    for hi, lo, tag in sorted(tests):
        width = 1 + hi - lo
        low_mask = (1 << width) - 1
        known = (mask >> lo) & low_mask
        mismatch = ((value >> lo) ^ tag) & known
        if mismatch and known != low_mask:
            bit = lo + (mismatch & -mismatch).bit_length() - 1
            key = f"reject_{lo}_{width}_{tag}"
            constants.append(f"""  have {key} : ((encode x).extractLsb' {lo} {width} == {tag}#{width}) = false := by
    exact rejectMaskedSlice (lo := {lo}) (hi := {hi}) (bit := {bit}) ({tag}#{width})
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
""")
            facts.append(key)
    if dispatcher_source is not None:
        words = re.findall(r"__opcode\s*==\s*(0[xXbB][0-9a-fA-F]+|\d+)#32", prefix)
        for tag in sorted({int(word, 0) for word in words}):
            mismatch = (value ^ tag) & mask
            if not mismatch:
                continue
            bit = (mismatch & -mismatch).bit_length() - 1
            key = f"reject_word_{tag:x}"
            constants.append(f"""  have {key} : (encode x == {tag:#x}#32) = false := by
    apply rejectWord _ _ {bit}
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
""")
            facts.append(key)
    for bit in sorted({int(i) for i in re.findall(r"BitVec.access __opcode (\d+)", prefix)}):
        if mask & (1 << bit):
            key = f"bit_{bit}"
            val = "true" if (value >> bit) & 1 else "false"
            constants.append(f"""  have {key} :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (encode x) {bit}])) = BitVec.ofBool {val} := by
    rw [singletonAccess _ _ (by decide), bitOfMask (encode_mask x) (by decide)]
    rfl
""")
            facts.append(key)

    sf = "x.sf" if (31, 1) in fields else f"{(value >> 31) & 1}#1"
    exprs = []
    for lo, width, field in arguments:
        if field is None:
            exprs.append(f"{(value >> lo) & ((1 << width) - 1)}#{width}")
        elif (lo, width) in fields:
            assert fields[lo, width] == field
            exprs.append(f"x.{field}")
        else:
            derived = tuple(Field(name, start - lo, n)
                            for (start, n), name in fields.items() if lo <= start and start + n <= lo + width)
            assert derived, (lo, width, field)
            expr = pack(derived, mask >> lo, value >> lo, width)
            exprs.append(f"({expr})")
            key = f"packed_{lo}_{width}"
            constants.append(f"""  have {key} : (encode x).extractLsb' {lo} {width} = {expr} := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate {width} (rcases i with _ | i; · simp (config := {{decide := true}}))
    omega
""")
            facts.append(key)
    args = " ".join(exprs)
    assert not (carrier and floor is not None), "ranged real binding requires a separate kit"
    binding_kind = f"Binding (encode x) {see}" if floor is None else f"RangedBinding (encode x) {floor} {see}"
    decoder_call = f"{decoder} {args}"
    if carrier:
        binding_kind = f"RealBinding (encode x) {see}"
        decoder_call = f"fun real _ => {decoder} (real := real) {args}"
    readiness = "ready" if floor is None else "skipEarlier ready"
    simplify_readiness = "ready" if floor is None else "ready, skipEarlier"
    top = chr(10).join(
        f"""  have tag_{lo}_{width} :
      (Sail.BitVec.castWidth (m := {width}) (Sail.BitVec.extractLsb (encode x) {lo + width - 1} {lo})) =
        {rhs} := {proof}"""
        for lo, width, rhs, proof in
        [(25, 4, f"{(value >> 25) & 15}#4", f"sliceOfMask (lo := 25) (len := 4) (encode_mask x) (by decide)"),
         (26, 3, f"{(value >> 26) & 7}#3", f"sliceOfMask (lo := 26) (len := 3) (encode_mask x) (by decide)"),
         (25, 3, f"{(value >> 25) & 7}#3", f"sliceOfMask (lo := 25) (len := 3) (encode_mask x) (by decide)"),
         (25, 1, f"{(value >> 25) & 1}#1", f"sliceOfMask (lo := 25) (len := 1) (encode_mask x) (by decide)"),
         (27, 1, f"{(value >> 27) & 1}#1", f"sliceOfMask (lo := 27) (len := 1) (encode_mask x) (by decide)"),
         (31, 1, sf, "field_sf x" if (31, 1) in fields else
                     "sliceOfMask (lo := 31) (len := 1) (encode_mask x) (by decide)")])
    simp_facts = ", ".join(facts + [f"field_{name}" for name in fields.values()] + list(extra_facts))
    bindings = "".join(constants)
    segment_unfolds = "".join(f"    ArmFull.Functions.{name},\n" for _, name in segments)
    segment_finish = (
        f"  all_goals first | rfl | cases {decoder_call} _ <;> rfl"
        if segments else "  all_goals rfl"
    )
    return f"""private theorem binding (x : Fields) :
    {binding_kind} ({decoder_call}) := by
  constructor
  intro real _ pc s {readiness}
{top}
  rw [ArmFull.Functions.__DecodeA64]
  simp (config := {{decide := true}}) only [tag_25_4, tag_26_3, tag_25_3, tag_25_1, tag_27_1, tag_31_1,
    BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
{bindings}{extra_setup}  rw [ArmFull.Functions.{dispatch_name}]
  simp (config := {{decide := true}}) only [
{segment_unfolds}    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    {simp_facts},
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure, pure_bind,
    EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, {simplify_readiness}]
{segment_finish}
"""
