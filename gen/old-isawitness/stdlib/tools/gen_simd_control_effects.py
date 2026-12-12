#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Instantiate the SIMD control lemmas for the four FormEffects facts."""
from argparse import ArgumentParser

from gen_reg_data import HEADER, STD

from module_header import module_source as lean_module_source

FACTS = (
    ("writes", "Writes", "{ws : List Loc}", "ws"),
    ("calls", "Calls", "{cs : List CallKind}", "cs"),
    ("choices", "ChoiceSites", "{ks : List Nat}", "ks"),
    ("noRaise", "NoRaise", "", ""),
)

TRANSPARENT = (
    ("askEL2", "SimdAccess", ""),
    ("askHost", "SimdAccess", ""),
    ("askFullA64", "SimdAccess", ""),
    ("askEL0Mode", "VectorEnable", ""),
    ("queryMode", "VectorEnable", "stream"),
    ("askEnabled", "VectorEnable", ""),
    ("lengthSetup", "SimdLength", "stream"),
)
ACCESS = ("checkEL3", "checkCptr", "checkFpen", "checkStreaming", "checkAdvSimd")


def fact_decl(prefix, fact, args, vals):
    flag = vals and " " + vals
    variable = args and " {" + args[1:-1] + "}"
    out = [
        f"private theorem {prefix}Closed{variable} : ControlClosed (fun p => p.{fact}{flag}) :=",
        f"  ⟨Prog.{fact}.test, Prog.{fact}.bump⟩",
    ]
    for name, namespace, uses_stream in TRANSPARENT:
        value = (" " + uses_stream) if uses_stream else ""
        param = "(stream : Bool) " if uses_stream else ""
        if name == "lengthSetup":
            datum = f"{{p : Prog}} (h : p.{fact}{flag})"
            program = "p"
        else:
            datum = f"{{k : Bool → Prog}} (h : ∀ b, (k b).{fact}{flag})"
            program = "k"
        out.extend([
            f"theorem {prefix}_{name}{variable} {param}{datum} :",
            f"    ({namespace}.{name}{value} {program}).{fact}{flag} :=",
            f"  SimdControlFacts.{name} {prefix}Closed{value} h",
        ])
    return "\n\n".join("\n".join(out[i:i+2 if i == 0 else i+3])
                      for i in [0] + list(range(2,len(out),3)))


FAULTS = """
section Faults

variable {ws : List Loc} {cs : List CallKind} {ks : List Nat}

theorem writes_fpTrap (el : BitVec 2) : (SimdAccess.fpTrap el).Writes ws := .call (fun _ => .done)
theorem calls_fpTrap (el : BitVec 2) (h : CallKind.fpAccessTrap ∈ cs) : (SimdAccess.fpTrap el).Calls cs :=
  .call (fun _ => h) (fun _ => .done)
theorem choices_fpTrap (el : BitVec 2) : (SimdAccess.fpTrap el).ChoiceSites ks := .call (fun _ => .done)

theorem writes_streamingTrap : SimdAccess.streamingTrap.Writes ws :=
  SimdControlFacts.streamingTrap writesClosed (fun _ => .choose (fun _ => .choose (fun _ => .choose (fun _ => .call (fun _ => .done)))))
theorem calls_streamingTrap (h : CallKind.takeException ∈ cs) : SimdAccess.streamingTrap.Calls cs :=
  SimdControlFacts.streamingTrap callsClosed (fun _ => .choose (fun _ => .choose (fun _ => .choose (fun _ =>
    .call (fun _ => h) (fun _ => .done)))))
theorem choices_streamingTrap (h1 : 721 ∈ ks) (h2 : 137 ∈ ks) (h3 : 6 ∈ ks) :
    SimdAccess.streamingTrap.ChoiceSites ks :=
  SimdControlFacts.streamingTrap choicesClosed (fun _ => .choose h1 (fun _ => .choose h2 (fun _ =>
    .choose h3 (fun _ => .call (fun _ => .done)))))
theorem noRaise_streamingTrap : SimdAccess.streamingTrap.NoRaise :=
  SimdControlFacts.streamingTrap noRaiseClosed (fun _ => .choose (fun _ => .choose (fun _ => .choose (fun _ =>
    .call (fun _ => .done)))))

"""


def access_fact(prefix, fact, vals, name):
    flag = vals and " " + vals
    fp = name in ("checkEL3", "checkCptr", "checkFpen", "checkAdvSimd")
    stream = name in ("checkStreaming", "checkAdvSimd")
    if fp and prefix == "noRaise":
        return ""
    params = []
    if prefix == "calls":
        if fp:
            params.append("(hf : CallKind.fpAccessTrap ∈ cs)")
        if stream:
            params.append("(ht : CallKind.takeException ∈ cs)")
    if prefix == "choices" and stream:
        params.append("(h1 : 721 ∈ ks) (h2 : 137 ∈ ks) (h3 : 6 ∈ ks)")
    params.append(f"(h : p.{fact}{flag})")
    out = [f"theorem {prefix}_{name} {{p : Prog}} {' '.join(params)} :",
           f"    (SimdAccess.{name} p).{fact}{flag} :="]
    if name == "checkAdvSimd":
        left = " hf" if prefix == "calls" else ""
        right = " ht" if prefix == "calls" else " h1 h2 h3" if prefix == "choices" else ""
        out.append(f"  {prefix}_checkFpen{left} ({prefix}_checkStreaming{right} h)")
    elif stream:
        args = " ht" if prefix == "calls" else " h1 h2 h3" if prefix == "choices" else ""
        out.append(f"  SimdControlFacts.{name} {prefix}Closed h ({prefix}_streamingTrap{args})")
    else:
        trap = "(fun el => calls_fpTrap el hf)" if prefix == "calls" else f"{prefix}_fpTrap"
        out.append(f"  SimdControlFacts.{name} {prefix}Closed h {trap} .raise")
    return "\n".join(out)


def generate():
    closures = "\n\n".join(fact_decl(*fact) for fact in FACTS)
    access = "\n\n".join(chunk for prefix, fact, _, vals in FACTS
                         for name in ACCESS if (chunk := access_fact(prefix, fact, vals, name)))
    return f"""{HEADER}
import IsaWitness.Std.Kit.SimdControlFacts

/-! Program effect facts for SIMD control. Generated by tools/gen_simd_control_effects.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdControlFacts
set_option autoImplicit false

namespace IsaWitness.Std.SimdEffectFacts

{closures}
{FAULTS}
{access}
end Faults

#print axioms writes_checkAdvSimd
#print axioms calls_checkAdvSimd
#print axioms choices_checkAdvSimd
#print axioms noRaise_askEnabled

end IsaWitness.Std.SimdEffectFacts
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = STD / "Kit/SimdEffectFacts.lean"
    source = generate()
    source = lean_module_source(source)
    if args.check:
        assert path.read_text() == source
    else:
        path.write_text(source)


if __name__ == "__main__":
    main()
