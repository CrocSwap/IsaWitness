"""Emit one independent Lean registration adapter per supplied evidence row."""
import argparse
import csv
from pathlib import Path
import re
import subprocess
from generate import MODEL, NAME, PREFIX, read_index

HEADER = ["root", "namespace", "data_module", "descriptor", "program", "policy_module",
          "census", "draws", "encodings", "proof_module", "proof"]
ID = re.compile(r"[A-Za-z][A-Za-z0-9_]*")


def adapters(index, lines):
    roots = {root: group["name"] for group in index["groups"]
             for _, root, _ in group["clauses"]}
    reader = csv.reader(lines, delimiter="\t")
    if next(reader, None) != HEADER:
        raise ValueError("unexpected header")
    output = {}
    seen = set()
    for number, row in enumerate(reader, 2):
        if len(row) != len(HEADER):
            raise ValueError(f"line {number}: field count")
        root, name, data, desc, prog, pol, census, draws, enc, leaf, proof = row
        if root in seen or root not in roots or name in output:
            raise ValueError(f"line {number}: duplicate or unknown registration")
        if not ID.fullmatch(name) or not all(NAME.fullmatch(t) for t in row[2:]):
            raise ValueError(f"line {number}: invalid Lean name")
        seen.add(root)
        imports = sorted({data, pol, leaf, "Tools.Census",
                          "Tools.Word"})
        head = "/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n"
        head += "".join(f"public import {PREFIX}{m}\n" for m in imports)
        policy = f"(localPolicy {census} {draws} {enc})"
        output[name] = head + f"""
namespace IsaWitness.Std.RegistryV2.Delta.{name}
set_option autoImplicit false
public section

local notation "Pin" => "{MODEL}"
local notation "Slot" => (Key.mk "{roots[root]}" "{root}" : Key Pin)
local notation "Payload" => (Entry.mk {desc} {prog} : Entry Slot)
local notation "Facts" => ClassFacts {policy}

variable {{R : Type}} {{base : Snapshot (fun k : Key Pin => Entry k) R}}

/-- This applies only to a fresh or explicitly excluded slot. A replacement
needs separate justification. The model, group and source root are fixed. -/
theorem register (old : Census base Facts) (fresh : lookup base Slot = none) :
    Census (put base Slot (.enabled Payload)) Facts ∧
    lookup (put base Slot (.enabled Payload)) Slot = some Payload ∧
    ∀ k e, lookup base k = some e →
      lookup (put base Slot (.enabled Payload)) k = some e := by
  refine ⟨old.register Slot Payload {proof}, lookup_iff.mpr (put_here _ _ _), ?_⟩
  intro k e hit
  have ne : Slot ≠ k := by
    intro eq
    subst k
    rw [fresh] at hit
    cases hit
  rw [lookup_elsewhere ne]
  exact hit

/-- Full-word result for the concrete descriptor. Coverage and retry remain
separate obligations at assembly. -/
theorem run_word {{w : BitVec 32}} {{s : State}} (entry : WordEntry Payload w s) :
    WordResult Payload w s :=
  wordResult {proof} entry

end
end IsaWitness.Std.RegistryV2.Delta.{name}
"""
    if not output:
        raise ValueError("empty adapter batch")
    return output


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("index", type=Path)
    cli.add_argument("manifest", type=Path)
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    tree = subprocess.check_output(["git", "rev-parse", "HEAD:model/ArmFull"], text=True).strip()
    if tree != MODEL or subprocess.check_output(["git", "status", "--porcelain", "--", "model/ArmFull"]):
        raise ValueError("wrong or modified model")
    results = adapters(read_index(args.index.read_bytes()), args.manifest.read_text().splitlines())
    args.out.mkdir(parents=True, exist_ok=True)
    for name, source in sorted(results.items()):
        target = args.out / (name + ".lean")
        if target.exists() and target.read_text() != source:
            raise ValueError(f"would overwrite an immutable adapter: {name}")
    for name, source in sorted(results.items()):
        target = args.out / (name + ".lean")
        if not target.exists():
            with target.open("x") as f:
                f.write(source)


if __name__ == "__main__":
    main()
