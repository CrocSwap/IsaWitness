"""Reproduce the pinned source rank-to-key index. Run from the IsaWitness root.
The output must match the checked-in Lean files byte for byte.
"""

import hashlib
import json
import sys
from pathlib import Path

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("python3 source_names.py INDEX.json FRESH_OUTPUT")
raw = Path(sys.argv[1]).read_bytes()
assert (
    hashlib.sha256(raw).hexdigest()
    == "2c5db1610989bf3e811e918064478fa8bb15836fc62a443d23ece8e4378d1cc6"
)
index = json.loads(raw)
dest = Path(sys.argv[2])
dest.mkdir()
model = Path("IsaWitness/Std/Cycle/RegistryV2/Model")


def module(name, body, imports=(), extra="", proof=False):
    p = dest / Path(name.replace(".", "/") + ".lean")
    p.parent.mkdir(parents=True, exist_ok=True)
    header = "/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n"
    for i in imports:
        header += "public import IsaWitness.Std.Cycle.RegistryV2.Model." + i + "\n"
    header += extra
    header += "\nnamespace IsaWitness.Std.Cycle.RegistryV2.Model\nset_option autoImplicit false\n"
    header += (
        "public section" if proof else "@[expose] public section"
    ) + "\nuniverse u\n\n"
    p.write_text(
        header + body.strip() + "\n\nend\nend IsaWitness.Std.Cycle.RegistryV2.Model\n"
    )


groups = index["groups"]
names = sorted((r, g["name"], key) for g in groups for r, key, _ in g["clauses"])
assert [r for r, g, key in names] == list(range(1, 2813))
assert len({key for _, _, key in names}) == 2812
op = "open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve\nnamespace Bridge\n"


def leaf(k, b, im=(), p=False, extra=""):
    module(
        "Bridge." + k, op + b + "\nend Bridge\n", ["Bridge." + x for x in im], extra, p
    )


def tree(block, pad="    "):
    if len(block) == 1:
        _r, g, k = block[0]
        return 'some ⟨"' + g + '", "' + k + '"⟩'
    n = len(block) // 2
    more = pad + "  "
    return f"if r < {block[n][0]} then\n{more}{tree(block[:n], more)}\n{pad}else\n{more}{tree(block[n:], more)}"


def page(i):
    block = names[i : i + 128]
    low = block[0][0]
    high = block[-1][0]
    t = tree(block)
    leaf(
        "Page" + str(low),
        f"""
def SourceNames.page{low} (r : Int) : Option (Key model) :=
  if r < {low} || r > {high} then none
  else
    {t}
""",
        extra="public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors\n",
    )


for i in range(0, 2812, 128):
    page(i)
starts = list(range(1, 2813, 128))


def pages(keys, pad="  "):
    if len(keys) == 1:
        return f"SourceNames.page{keys[0]} r"
    mid = len(keys) // 2
    more = pad + "  "
    return f"if r < {keys[mid]} then\n{more}{pages(keys[:mid], more)}\n{pad}else\n{more}{pages(keys[mid:], more)}"


leaf(
    "NameAt",
    f"""
/-- Source identity at an actual SEE rank for this pinned model.
Every rank outside the manifest returns none. -/
def nameAt (r : Int) : Option (Key model) :=
  {pages(starts)}
""",
    ["Page" + str(i) for i in starts],
)
prefix = "public import IsaWitness.Std.Cycle.RegistryV2.Bind.PinnedGroup\npublic import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryKeys\nimport all IsaWitness.Std.Base.Inventory.Defs\n"
cases = "\n".join(
    "    " + " ".join(["rfl"] * min(16, 786 - i)) for i in range(0, 786, 16)
)
leaf(
    "LegacyName",
    f"""
open IsaWitness.Std.RegistryV2.Bind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem legacy_name (f : Form) :
    nameAt f.seeIndex = some (legacyKey pinnedGroup f) :=
  Form.casesOn (motive := fun t => nameAt t.seeIndex = some (legacyKey pinnedGroup t)) f
{cases}
""",
    ["NameAt"],
    True,
    prefix,
)
leaf(
    "PatternName",
    """
open IsaWitness.Std.RegistryV2.Sve

theorem pattern_name {t : Pattern model} (ht : t ∈ patterns) :
    nameAt t.descriptor.seeIndex = some t.key := by
  simp only [patterns, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
""",
    ["NameAt"],
    True,
    "public import IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns\n",
)

files = sorted((dest / "Bridge").glob("*.lean"))
for p in files:
    assert p.read_bytes() == (model / "Bridge" / p.name).read_bytes(), p
assert len(files) == 25
print("Reproduced", len(files), "source name modules")
