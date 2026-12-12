#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate a form binding against the checked ordered SIMD guard catalog."""
from functools import cache

from gen_reg_data import Field, inventory, pack
from gen_simd_routes import arms
from simd_segments import segment_paths


@cache
def catalog_arms():
    return tuple(arms(*entry, terminal=index == 15)
                 for index, entry in enumerate(segment_paths(15)))


def adapter(form, arguments, segment=None, cases=None, *, floor=None, reserved="[]",
            fields=None, encode_defs="encode", excluded=None, reject_proof="", real_decoder=False):
    mask, value, see = inventory(form, floor=floor, reserved=reserved)
    if segment is None:
        positions = [index for index, entries in enumerate(catalog_arms())
                     if any(candidate == see for candidate, _, _ in entries)]
        assert len(positions) == 1, (form, see, positions)
        segment = positions[0]
    if cases is None:
        cases = catalog_arms()[segment]
    found = [index for index, (candidate, _, _) in enumerate(cases) if candidate == see]
    assert len(found) == 1, (form, see, segment)
    position = found[0]
    decoder = "decode_" + form
    assert f"({decoder} " in cases[position][2], (form, see, segment)
    declared = None if fields is None else {(f.low, f.width): f.name for f in fields}
    decoded_fields, projection_facts, projections = [], [], []
    for lo, width, field in arguments:
        if field is None:
            assert ((mask >> lo) & ((1 << width) - 1)) == (1 << width) - 1
            constant = (value >> lo) & ((1 << width) - 1)
            proof = f"fixed{lo}"
            decoded_fields.append(f"{constant}#{width}")
            projections.append(f"""  have {proof} : (encode x).extractLsb' {lo} {width} = {constant}#{width} :=
    sliceOfMask (lo := {lo}) (len := {width}) pinned (by decide)
""")
        elif declared is None or declared.get((lo, width)) == field:
            proof = f"field_{field}"
            decoded_fields.append(f"x.{field}")
        else:
            members = tuple(Field(name, low - lo, size) for (low, size), name in declared.items()
                            if lo <= low and low + size <= lo + width)
            assert members, (form, lo, width, field)
            expression = pack(members, mask >> lo, value >> lo, width)
            proof = f"packed{lo}"
            decoded_fields.append(f"({expression})")
            projections.append(f"""  have {proof} : (encode x).extractLsb' {lo} {width} = ({expression}) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [{encode_defs}, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate {width} (rcases i with _ | i; · simp (config := {{decide := true}}))
    omega
""")
        projection_facts.append(proof)
    raw = " ".join(f"(Sail.BitVec.slice (encode x) {lo} {width})" for lo, width, _ in arguments)
    decoded = " ".join(decoded_fields)
    facts = ", ".join(projection_facts)
    certificate_exclusions = f" {excluded}" if excluded is not None else ""
    theorem_name = "decodeCertifiedWith" if excluded is not None else "decodeCertified"
    theorem_exclusions = f" {excluded} rejected" if excluded is not None else ""
    assert (excluded is None) == (not reject_proof)
    binding_type = f"Binding (encode x) {see}" if floor is None else f"RangedBinding (encode x) {floor} {see}"
    if real_decoder:
        assert floor is None
        binding_type = f"RealBinding (encode x) {see}"
    target = f"{decoder} {decoded}"
    if real_decoder:
        target = f"fun real _ => {decoder} (real := real) {decoded}"
    decoder_prefix = "(real := real) " if real_decoder else ""
    readiness = "ready" if floor is None else "earlier ready"
    minimum = "none" if floor is None else f"(some {floor})"
    lower = """    intro _ impossible
    cases impossible""" if floor is None else f"""    intro n eq
    have cutoff : n = {floor} := by simpa using eq.symm
    have noEarlier : ¬ Register.SEE.get s.regs < {floor} := of_decide_eq_false earlier
    omega"""
    return f"""theorem binding (x : Fields) : {binding_type} ({target}) := by
  constructor
  intro real _ pc s {readiness}
  have pinned : encode x &&& 0x{mask:08X}#32 = 0x{value:08X}#32 := encode_mask x
  let segments := blocks (real := real) pc (encode x)
  have segmentIndex : {segment} < segments.length := by
    change {segment} < 16
    decide
  let arm := List.get segments[{segment}] ⟨{position}, by change {position} < {len(cases)}; decide⟩
  have winner : segments[{segment}].find? (fun entry => entry.route.see == {see}) = some arm := by
    rfl
  have certificate : certifiedSegment catalog {segment} 0x{mask:08X}#32 0x{value:08X}#32 {minimum} {see}{certificate_exclusions} = true := by
    decide +kernel
  have lower : FromFloor {minimum} (Register.SEE.get s.regs) := by
{lower}
{reject_proof}  have exactCall := {theorem_name} (real := real) pc s {segment} segmentIndex {minimum} {see} arm pinned
    (restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready){theorem_exclusions} certificate winner
{"".join(projections)}  rw [exactCall]
  change {decoder} {decoder_prefix}{raw} {{ s with regs := Register.SEE.set {see} s.regs }} = _
  simp only [Sail.BitVec.slice, {facts}]
"""
