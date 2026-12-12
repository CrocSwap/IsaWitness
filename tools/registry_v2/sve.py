"""Check the additive descriptor batch against both pinned generator outputs.

Usage from repository root:
  python3 -B tools/registry_v2/sve.py INDEX_786 INDEX_794
The second index comes from c5fb54cc3cd using the same --decoder-index
command as the baseline. No checkout or root edit is necessary.
"""
import csv
import json
import re
import subprocess
import sys
from hashlib import sha256
from pathlib import Path
from generate import MODEL, read_index

STAGE = "60a29bbba3f5a2a3d7604390ce079b66030c5e8ac24283f64663816aba12a54d"
SVE = Path("IsaWitness/Std/Cycle/RegistryV2/Sve")


def rows(index, new, manifest):
    if index["groups"] != new["groups"]:
        raise ValueError("decoder order, masks or names changed")
    previous = set(index["forms"])
    current = set(new["forms"])
    if not previous <= current or len(current) != len(new["forms"]):
        raise ValueError("removed or duplicate form")
    extra = current - previous
    names = dict(manifest)
    if len(names) != len(manifest) or len(set(names.values())) != len(names):
        raise ValueError("duplicate key or Lean name")
    if extra != set(names):
        raise ValueError("manifest does not match added forms")
    for group in new["groups"]:
        for see, root, cubes in group["clauses"]:
            if root not in extra:
                continue
            if group["name"] != "__DecodeA64_SVE" or len(cubes) != 1:
                raise ValueError("outside single-mask SVE template")
            name = names[root]
            if not re.fullmatch(r"[a-z][a-zA-Z0-9]*", name):
                raise ValueError("malformed Lean name")
            mask, value = cubes[0]
            yield name, (
                f'def {name}Key : Key model := ⟨"__DecodeA64_SVE", "{root}"⟩\n'
                f'def {name} : Descriptor {name}Key := ⟨0x{mask:08x}#32, 0x{value:08x}#32, '
                f'[], {see}, none, false⟩'
            )


def check(index, new, manifest, desc, patterns):
    batch = list(rows(index, new, manifest))
    if len(batch) != len(manifest):
        raise ValueError("missing decoder site")
    expected = [f'def model : String := "{MODEL}"'] + [line for _, body in batch
                                                         for line in body.splitlines()]
    if [line for line in desc.splitlines() if line.startswith("def ")] != expected:
        raise ValueError("descriptor model, name, mask, floor or order mismatch")
    if re.findall(r"⟨(\w+)Key, (\w+)⟩", patterns) != [(n, n) for n, _ in batch]:
        raise ValueError("pattern order or key mismatch")


def main():
    tree = subprocess.check_output(["git", "rev-parse", "HEAD:model/ArmFull"], text=True).strip()
    if tree != MODEL or subprocess.check_output(["git", "status", "--porcelain", "--", "model/ArmFull"]):
        raise ValueError("wrong or modified model")
    index = read_index(Path(sys.argv[1]).read_bytes())
    raw = Path(sys.argv[2]).read_bytes()
    if sha256(raw).hexdigest() != STAGE:
        raise ValueError("wrong stage index")
    new = json.loads(raw)
    with Path(__file__).with_suffix(".tsv").open() as handle:
        reader = csv.reader(handle, delimiter="\t")
        if next(reader) != ["root", "name"]:
            raise ValueError("manifest header")
        manifest = list(reader)
    desc = (SVE / "Descriptors.lean").read_text()
    pats = (SVE / "Patterns.lean").read_text()
    check(index, new, manifest, desc, pats)
    check(index, new, manifest[::-1], desc, pats)
    for m, d, p in [
        (manifest[:-1], desc, pats),
        (manifest + manifest[:1], desc, pats),
        (manifest, desc.replace("1346,", "1347,"), pats),
        (manifest, desc.replace("0xfff0fc00", "0xfff0fc01", 1), pats),
        (manifest, desc, pats.replace("cntbKey", "dupKey")),
    ]:
        try:
            check(index, new, m, d, p)
        except ValueError:
            continue
        raise AssertionError("mutation escaped validation")
    print("decoder groups identical, eight descriptors and order exact, five controls rejected")


if __name__ == "__main__":
    main()
