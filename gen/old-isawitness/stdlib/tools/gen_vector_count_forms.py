#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate exact CLS, CLZ and CNT roots using the unary SIMD binding template."""
from argparse import ArgumentParser

from gen_reg_data import STD
from gen_vector_arithmetic_forms import generate as unary_form
from gen_vector_bit_bindings import bit_forms

from module_header import module_renderer

lean_module_source = module_renderer(
    "dst", "exec", "execution", "geometry", "model", "modelFor", "result", "result_reads",
    "selected", "src", "wide",
)


def generate(name, form):
    mode = {"Cls": "sign", "Clz": "zero", "Cnt": "set"}[name]
    u = int(name == "Clz")
    source = unary_form(name, form, False, bool(u), False)
    source = source.replace("VectorArithmetic.Binding", "VectorArithmetic.BitBinding")
    source = source.replace("VectorArithmetic.Execute", "VectorArithmetic.CountProgram")
    source = source.replace("wrapping integer arithmetic", "vector element count")
    source = source.replace("gen_vector_arithmetic_forms.py", "gen_vector_count_forms.py")
    op = "true" if u else "false"
    for declaration in ("Value_reads", "Value", "Model_run", "Model"):
        source = source.replace(f"unary{declaration} g {op}", f"count{declaration} g .{mode}")
    source = source.replace("unaryModel,", "countModel, CountMode.seedSite, CountMode.counterSite,")
    source = source.replace("[3911, 3912]", "[4054, 4055]" if name == "Cnt" else "[4029, 4030]")
    reserved = "size != 0#2" if name == "Cnt" else "size == 3#2"
    select = f"""private def selected (wide : Bool) (size : BitVec 2) : Option (Shape (dataSize wide)) :=
  if {reserved} then none else shape false wide size

"""
    source = source.replace("private def geometry", select + "private def geometry", 1)
    source = source.replace("shape false (wide x) x.size", "selected (wide x) x.size")
    source = source.replace("shape false (q == 1#1) size", "selected (q == 1#1) size")
    source = source.replace("shape false (x.q == 1#1) x.size", "selected (x.q == 1#1) x.size")
    source = source.replace("modelFor, shape,", "modelFor, selected, shape,")
    if name == "Cnt":
        source = source.replace(f"decode_{form} d n size 0#1 q", f"decode_{form} d n size q")
    return source


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, form, _, _ in bit_forms():
        if name not in {"Cls", "Clz", "Cnt"}:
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
