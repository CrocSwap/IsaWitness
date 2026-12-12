#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate the three exact Advanced SIMD reversal roots."""
from argparse import ArgumentParser

from gen_reg_data import STD
from gen_vector_arithmetic_forms import generate as unary_form
from gen_vector_bit_bindings import bit_forms

from module_header import module_renderer

lean_module_source = module_renderer(
    "dst", "exec", "execution", "geometry", "model", "modelFor", "result", "result_reads",
    "src", "wide",
)


def generate(name, form):
    kind, op, u = {"Rev16": ("half", 1, 0), "Rev32": ("word", 0, 1), "Rev64": ("double", 0, 0)}[name]
    source = unary_form(name, form, False, False, False)
    source = source.replace("VectorArithmetic.Binding", "VectorArithmetic.BitBinding")
    source = source.replace("VectorArithmetic.Execute", "VectorArithmetic.RevProgram")
    source = source.replace("wrapping integer arithmetic", "SIMD container reversal")
    source = source.replace("gen_vector_arithmetic_forms.py", "gen_vector_rev_forms.py")
    source = source.replace("Shape (width false (wide x))", f"RevLayout .{kind} (wide x)")
    source = source.replace("width false (wide x)", "dataSize (wide x)")
    source = source.replace("shape false", f"RevLayout.fromEncoding .{kind}")
    for declaration in ("Value_reads", "Value", "Model_run", "Model"):
        source = source.replace(f"unary{declaration} g false", f"rev{declaration} g")
    source = source.replace("VectorResult.result_run g.legal", "VectorResult.result_run (dataSize_legal _)")
    source = source.replace("[3911, 3912]", "[4737, 4738]")
    source = source.replace(f"decode_{form} d n size 0#1 q", f"decode_{form} d n {op}#1 size {u}#1 q")
    start = source.index(f"    simp (config")
    end = source.index("\n\ntheorem decode_eq", start)
    return source[:start] + f"""    simp (config := {{decide := true}}) only [decode_{form}, modelFor,
      RevLayout.fromEncoding, revModel, RevLayout.containers, RevLayout.group, RevLayout.bits,
      dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, bind, EStateM.bind] <;> rfl""" + source[end:]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, form, operation, _ in bit_forms():
        if operation != "rev":
            continue
        path = STD / f"Forms/VectorArithmetic/{name}.lean"
        source = generate(name, form)
        source = lean_module_source(source)
        if args.check:
            assert path.read_text() == source
        else:
            path.write_text(source)


if __name__ == "__main__":
    main()
