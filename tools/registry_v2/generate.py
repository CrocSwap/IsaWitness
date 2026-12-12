"""Build a V1 pilot card and *open* decoder ledgers. Run from the repo root."""
import argparse
import csv
from hashlib import sha256
import itertools
import json
from pathlib import Path
import re
import subprocess

MODEL = "bc9ef94fdf64eb659ba16ac8b5698a121f7bdb59"
INDEX = "2c5db1610989bf3e811e918064478fa8bb15836fc62a443d23ece8e4378d1cc6"
UNSUPPORTED = "decode_fsqrt_float_aarch64_instrs_float_arithmetic_unary"
PREFIX = "IsaWitness.Std.Cycle.RegistryV2."
FIELDS = ["group", "root", "form", "module", "theorem"]
NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*")


def read_index(raw):
    if sha256(raw).hexdigest() != INDEX:
        raise ValueError("unrecognized decoder index, including clause order or masks")
    index = json.loads(raw)
    keys = [k for g in index["groups"] for _, k, _ in g["clauses"]]
    forms = set(index["forms"])
    if len(keys) != len(set(keys)) or not forms <= set(keys) or UNSUPPORTED not in forms:
        raise ValueError("ambiguous root or stale inventory")
    return index


def registrations(index, lines):
    forms = set(index["forms"]) - {UNSUPPORTED}
    order = {(g["name"], k): (i, j) for i, g in enumerate(index["groups"])
             for j, (_, k, _) in enumerate(g["clauses"])}
    rows = csv.reader(lines, delimiter="\t")
    if next(rows, None) != FIELDS:
        raise ValueError("wrong manifest version")
    entries = {}
    used = set()
    for line, (group, root, form, module, theorem) in enumerate(rows, 2):
        key = group, root
        if key not in order or root not in forms or key in entries or form in used:
            raise ValueError(f"line {line}: orphan, excluded or duplicate key")
        if not all(NAME.fullmatch(n) for n in (form, module, theorem)):
            raise ValueError(f"line {line}: malformed Lean reference")
        used.add(form)
        entries[key] = form, module, theorem
    return dict(sorted(entries.items(), key=lambda kv: order[kv[0]]))


def ledger(index, entries, out):
    forms = set(index["forms"])
    with (out / "slots.tsv").open("w") as slots, (out / "pairs.tsv").open("w") as pairs:
        print("group", "rank", "see", "root", "local", "partition", sep="\t", file=slots)
        print("group", "first", "second", "status", sep="\t", file=pairs)
        for group in index["groups"]:
            name, clauses = group["name"], group["clauses"]
            for rank, (see, root, _) in enumerate(clauses):
                status = ("submitted" if (name, root) in entries else
                          "unsupported-v1" if root == UNSUPPORTED else
                          "pending-v1" if root in forms else "outside-v1")
                print(name, rank, see, root, status, "OPEN", sep="\t", file=slots)
            print(name, len(clauses), "-", "-", "group-end", "OPEN", sep="\t", file=slots)
            for (_, k, a), (_, j, b) in itertools.combinations(clauses, 2):
                if any(((v ^ w) & m & n) == 0 for m, v in a for n, w in b):
                    print(name, k, j, "OPEN-raw-overlap", sep="\t", file=pairs)
        print("__DecodeA64", "-", "-", "-", "decoder-end", "OPEN", sep="\t", file=slots)


def assembly(entries):
    imports = "".join(f"public import {PREFIX}{m}\n"
                      for m in sorted({v[1] for v in entries.values()}))
    snap = "(put (fun _ => none : Snapshot FormWitness Unit)\n      Form.«" + UNSUPPORTED[7:] + "» (.excluded ()))"
    proof = "  have h1 := h0.exclude Form.«" + UNSUPPORTED[7:] + "» ()\n"
    for i, ((_, root), (form, _, theorem)) in enumerate(entries.items(), 1):
        key = "Form.«" + root[7:] + "»"
        payload = "Forms." + form + ".witness"
        snap = f"(put {snap}\n      {key} (.enabled {payload}))"
        proof += f"  have h{i+1} := h{i}.register {key} {payload} {theorem}\n"
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {PREFIX}Tools.Census
{imports}
namespace IsaWitness.Std.RegistryV2
open Sail ArmFull IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open scoped Classical
set_option autoImplicit false
public section

/-- Generated local census only. Selection and retry are separate obligations. -/
theorem pilotInventory : PartTakenInventoryCensus2 PartTakenQ (lookup {snap}) := by
  have h0 : Census (fun _ => none : Snapshot FormWitness Unit)
      (ClassFacts (⟨fun _ w => Function.Injective w.spec.encode, fun _ w => CensusFpOK w,
        fun _ w => w.spec.Step, fun _ w => PartTakenCensusOK2 PartTakenQ w,
        fun _ w => ∀ c ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe,
        fun _ w => EncProgs w⟩ : Policy FormWitness)) := by
    intro k p hp
    cases hp
{proof}  exact inventory_census2 h{len(entries)+1}

end
end IsaWitness.Std.RegistryV2
"""


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("index", type=Path)
    cli.add_argument("manifest", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    tree = subprocess.check_output(["git", "rev-parse", "HEAD:model/ArmFull"], text=True).strip()
    if tree != MODEL or subprocess.check_output(["git", "status", "--porcelain", "--", "model/ArmFull"]):
        raise ValueError("wrong or modified model tree")
    index = read_index(args.index.read_bytes())
    entries = registrations(index, args.manifest.read_text().splitlines())
    if not entries:
        raise ValueError("empty pilot")
    args.output.mkdir(parents=True, exist_ok=True)
    ledger(index, entries, args.output)
    (args.output / "Generated.lean").write_text(assembly(entries))


if __name__ == "__main__":
    main()
