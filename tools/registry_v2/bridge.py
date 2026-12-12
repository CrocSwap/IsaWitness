"""Reproduce the model rank bridge. Run from the IsaWitness root.
The output must match the checked-in Lean files byte for byte.
"""

import hashlib
import json
import re
import sys
from pathlib import Path

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("python3 bridge.py INDEX.json FRESH_OUTPUT")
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


# Reify the guards without copying any instruction implementations.
op = "open Sail IsaWitness.Std.Decode.SimdRouting\nnamespace Bridge\n"
base = "public import IsaWitness.Std.Base.Decode.SimdRouting\n"
atom = re.compile(
    r"\(Sail\.BitVec\.castWidth \(m := (\d+)\) \(Sail\.BitVec\.extractLsb __opcode (\d+) (\d+)\)\) == \((\w+)#(\d+) : \(BitVec (\d+)\)\)"
)


def guard(s):
    def leaf(m):
        a, h, l, v, b, c = m.groups()
        assert int(h) - int(l) + 1 == int(a) == int(b) == int(c)
        return f"(.slice {l} {a} {v}#{a})"

    if "let b__0" in s:
        a = s.split(" && ((let b__0")[0]
        return "(.both " + guard(a) + " (.invert (.slice 3 2 3#2)))"
    s = re.sub(
        r"__opcode == (\w+)#32",
        r"(Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb __opcode 31 0)) == (\1#32 : (BitVec 32))",
        s,
    )
    t = atom.sub(leaf, s).replace(" : Bool", "")
    assert "__opcode" not in t
    t = t.replace("&&", "∧").replace("||", "∨")
    stack = []
    for v in re.findall(r"\(|\)|∧|∨|[^()∧∨]+", t):
        v = v.strip()
        if v == ")":
            x = stack.pop()
            if stack[-1] in ["∧", "∨"]:
                op = stack.pop()
                y = stack.pop()
                x = "(." + ("both" if op == "∧" else "either") + " " + y + " " + x + ")"
            elif x.startswith(".slice"):
                x = "(" + x + ")"
            assert stack.pop() == "("
            stack.append(x)
        elif v:
            stack.append(v)
    assert len(stack) == 1
    return stack[0]


def emit(k):
    text = (model / (k + "Sites.lean")).read_text()
    par = "(real : Type) [SailReal real] " if "(real : Type)" in text else ""
    arg = "real " if par else ""
    name = k[:1].lower() + k[1:]
    rows = re.findall(r"^    ⟨(.*?), (\d+), \(do$", text, re.MULTILINE)
    assert len(rows) == text.count("    ⟨") > 0
    data = ",\n    ".join("⟨" + guard(g) + ", " + r + "⟩" for g, r in rows)
    module(
        "Bridge." + k + "Routes",
        op
        + f"""
def {name}Routes : List Route :=
  [ {data} ]

end Bridge
""",
        extra=base,
    )
    proof = "rfl"
    if "__opcode ==" in text:
        proof = f"simp only [tests, {name}Routes, List.map_cons, List.map_nil, Guard.test, BitVec.extractLsb'_eq_self]\n  rfl"
    if k == "Load6":
        proof = """have nested :
      (!(if (Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb (BitVec.slice w 0 5) 4 3) == 3#2)
          then true else false)) = (!(w.extractLsb' 3 2 == 3#2)) := by
    change (!(if ((w.extractLsb' 0 5).extractLsb' 3 2 == 3#2) then true else false)) = _
    rw [BitVec.extractLsb'_extractLsb'_of_le (by decide)]
    cases (w.extractLsb' 3 2 == 3#2) <;> rfl
  simp only [load6Sites, nested]
  rfl"""
    module(
        "Bridge." + k + "View",
        op
        + f"""
theorem {name}_view {par}(w : BitVec 32) :
    view ({name}Sites {arg}w) = tests w {name}Routes := by
  {proof}

end Bridge
""",
        [k + "Sites", "Bridge.View", "Bridge.Tests", "Bridge." + k + "Routes"],
        proof=True,
    )


for source in sorted(model.glob("*Sites.lean")):
    if not source.name.startswith("SMESeg"):
        emit(source.stem.removesuffix("Sites"))
op = "open Sail IsaWitness.Std.Decode.SimdRouting\nnamespace Bridge\n"


def leaf(k, b, im, proof=False):
    module(
        "Bridge." + k,
        op + b + "\nend Bridge\n",
        ["Bridge." + x for x in im],
        proof=proof,
    )


leaf(
    "TestsAppend",
    """
theorem tests_append (w : BitVec 32) (xs ys : List Route) :
    tests w (xs ++ ys) = tests w xs ++ tests w ys :=
  List.map_append
""",
    ["Tests"],
    True,
)
for k, g, p, n in [
    ("BranchExcSys", "branchExcSys", "BranchExcSys", 1),
    ("DataProcReg", "dataProcReg", "DataProcReg", 1),
    ("LoadStore", "loadStore", "Load", 9),
    ("DataProcFPSIMD", "dataProcFPSIMD", "DataProcFPSIMDSeg", 16),
    ("Sve", "sve", "SVESeg", 29),
]:
    keys = [p + str(i) for i in range(n)] if n > 1 else [p]
    names = [x[:1].lower() + x[1:] for x in keys]
    deps = ["TableLaw", "RankCorrect"] + [x + "View" for x in keys]
    if n > 1:
        table = " ++\n  ".join(x + "Routes" for x in names)
        leaf(
            k + "Routes",
            f"""
def {g}Routes : List Route :=
  {table}
""",
            [x + "Routes" for x in keys] + ["Tests"],
        )
        deps += [k + "Routes", "TestsAppend"]
        props = ",\n    ".join(x + "_view" for x in names)
        tactic = f"""rw [choose, winner_rank]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
    {g}Routes, tests_append, {props}]"""
    else:
        tactic = (
            f"rw [choose, winner_rank, List.flatMap_nil, List.nil_append, {g}_view]"
        )
    leaf(
        k + "Law",
        f"""
theorem {g}_law : TableLaw .{g} {g}Routes := by
  intro real inst w see
  {tactic}
""",
        deps,
        True,
    )

# Short priority certificates and the two boundary probes.
base = (
    Path("IsaWitness/Std/Base/Inventory/Defs.lean")
    .read_text()
    .split("def Form.reserved :")[1]
    .split("def Form.witness :")[0]
)
chunks = {}
for g in index["groups"]:
    group = g["name"][12:]
    if group not in ["DataProcReg", "DataProcFPSIMD", "BranchExcSys", "LoadStore"]:
        continue
    selected = [
        (r, n[7:])
        for r, n, ps in g["clauses"]
        if n in index["forms"] and r != 1036 and "«" + n[7:] + "» => []" in base
    ]
    law = group[:1].lower() + group[1:]
    for i in range(0, len(selected), 12):
        rows = selected[i : i + 12]
        key = "Batch" + str(rows[0][0])
        body = "namespace Bridge\nset_option maxRecDepth 8192\nset_option maxHeartbeats 3000000\n"
        for r, k in rows:
            body += f"""
theorem aligned_{r} : Aligned .«{k}» :=
  certify {law}_law _ (by rfl) (by rfl)
"""
        module(
            "Bridge." + key,
            body + "\nend Bridge\n",
            ["Bridge.Certify", "Bridge." + group + "Law"],
            "import all IsaWitness.Std.Base.Inventory.Defs\n",
            True,
        )
        chunks[key] = (group, [r for r, k in rows])
    print(group, len(selected))
assert sum(len(y) for _, y in chunks.values()) == 738
(dest / "batches.json").write_text(json.dumps(chunks))

for g, law, r, key in [
    (
        "DataProcFPSIMD",
        "dataProcFPSIMD",
        1036,
        "zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip",
    ),
    ("Sve", "sve", 1349, "CNTD_R_S__"),
]:
    module(
        "Bridge.Cert" + str(r),
        f"""
namespace Bridge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem aligned_{r} : Aligned .«{key}» :=
  certify {law}_law _ (by rfl) (by rfl)

end Bridge
""",
        ["Bridge.Certify", "Bridge." + g + "Law"],
        "import all IsaWitness.Std.Base.Inventory.Defs\n",
        True,
    )
op = "open Sail IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Cycle\nnamespace Bridge\n"
xs = [
    (r, k)
    for g in index["groups"]
    if g["name"] == "__DecodeA64_DataProcImm"
    for r, k, _ in g["clauses"]
    if k in index["forms"]
]


def proof_leaf(k, b, im, proof, ext):
    module("Bridge." + k, op + b + "\nend Bridge\n", im, ext, proof)


body = ""
for r, key in xs:
    body += f"""
theorem aligned_{r} : Aligned .«{key[7:]}» :=
  certify imm_law _ (by rfl) (by rfl)
"""
proof_leaf(
    "ImmAligned",
    body,
    ["Bridge.Certify", "Bridge.ImmLaw"],
    True,
    "import all IsaWitness.Std.Base.Inventory.Defs\n",
)

# Split only where a reserved subcube can affect a decision.
base = Path("IsaWitness/Std/Base/Inventory/Defs.lean").read_text()


def field(k):
    block = base.split("def Form." + k + " :", 1)[1].split("\ndef ", 1)[0]
    return dict(re.findall(r"\| \.«([^»]+)» => (.+)", block))


ranks = field("seeIndex")
mask = field("mask")
value = field("value")
res = field("reserved")


def num(s):
    return int(s.split("#")[0], 0)


groups = {n[7:]: g["name"][12:] for g in index["groups"] for _, n, _ in g["clauses"]}


def expr(m, v, holes, law, pad):
    for a, b in holes:
        if (b ^ v) & m & a:
            continue
        bits = a & ~m
        if not bits:
            return (
                f"(refine_skip 0x{a:08x}#32 0x{b:08x}#32 (by decide) (by rfl) (by rfl))"
            )
        bit = bits & -bits
        nextpad = pad + "  "
        left = expr(m | bit, v, holes, law, nextpad)
        right = expr(m | bit, v | bit, holes, law, nextpad)
        return (
            f"(refine_split {bit.bit_length() - 1}\n{nextpad}{left}\n{nextpad}{right})"
        )
    return f"(refine_take {law} (by rfl) (by rfl))"


for f, rs in res.items():
    if rs == "[]":
        continue
    g = groups[f]
    law = g[:1].lower() + g[1:] + "_law"
    r = ranks[f]
    holes = [(num(m), num(v)) for m, v in re.findall(r"\((0x\w+)#32, (0x\w+)#32\)", rs)]
    assert len(holes) == rs.count("(") > 0
    body = expr(num(mask[f]), num(value[f]), holes, law, "    ")
    module(
        "Bridge.Split" + r,
        f"""
namespace Bridge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem aligned_{r} : Aligned .«{f}» :=
  refine_root _
    {body}

end Bridge
""",
        ["Bridge.Refinement", "Bridge." + g + "Law"],
        "import all IsaWitness.Std.Base.Inventory.Defs\n",
        True,
    )

root = Path("IsaWitness/Std")
fs = re.findall(
    r"^  \| «([^»]+)»$",
    (root / "Base/Inventory/Defs.lean")
    .read_text()
    .split("inductive Form where")[1]
    .split("def Form.name")[0],
    re.MULTILINE,
)
assert len(fs) == 786
deps = set()
lookup = {}
for p in (dest / "Bridge").glob("*.lean"):
    for r, k in re.findall(
        r"theorem aligned_(\d+) : Aligned .«([^»]+)»", p.read_text()
    ):
        assert k not in lookup
        deps.add(p.stem)
        lookup[k] = r
assert len(lookup) == 785
lookup["udf_perm_undef_aarch64_instrs_udf"] = "1017"
proof = "\n".join("    aligned_" + lookup[k] for k in fs)
module(
    "Bridge.LegacyAligned",
    f"""
open Sail
namespace Bridge

private theorem aligned_1017 : Aligned .udf_perm_undef_aarch64_instrs_udf := by
  intro real inst w see hm _ lt
  rw [udf real w see hm lt]
  rfl

set_option maxRecDepth 8192 in
theorem legacy_aligned (f : Form) : Aligned f :=
  Form.casesOn (motive := Aligned) f
{proof}

end Bridge
""",
    ["Bridge.Udf"] + ["Bridge." + k for k in sorted(deps)],
    proof=True,
)
op = "open Sail ArmFull IsaWitness.Std.Decode.SimdRouting\nopen IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve\nnamespace Bridge\n"
module(
    "Bridge.PatternRank",
    op
    + """
def PatternRank (p : Pattern model) : Prop :=
  ∀ (real : Type) [SailReal real] (w : BitVec 32) (see : Int),
    w &&& p.descriptor.mask = p.descriptor.value → see < p.descriptor.seeIndex →
      (choose real w see (select w)).map Prod.fst = some p.descriptor.seeIndex

end Bridge
""",
    ["Bridge.Choose", "Select", "Bridge.Tests"],
    "public import IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns\n",
)
body = """
private theorem checked (p : Pattern model)
    (top : groupCert p.descriptor.mask p.descriptor.value groupCases = some .sve)
    (cert : selectTarget p.descriptor.mask p.descriptor.value none p.descriptor.seeIndex []
        sveRoutes = true) : PatternRank p := by
  intro real inst w see pin lt
  rw [group_sound pin top, sve_law real w see]
  exact rank_target sveRoutes pin (by intro j h; cases h) lt (by intro x hx; cases hx) cert

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
"""
keys = ["whilelo", "cntb", "dup", "ptrue", "ld1bBr", "ld1bBi", "st1bBr", "st1bBi"]
for k in keys:
    body += f"""
private theorem aligned_{k} : PatternRank ⟨{k}Key, {k}⟩ :=
  checked _ (by rfl) (by rfl)
"""
body += (
    """
theorem pattern_rank {p : Pattern model} (hp : p ∈ patterns) : PatternRank p := by
  simp only [patterns, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with """
    + " | ".join(["rfl"] * len(keys))
    + "\n"
    + "".join("  · exact aligned_" + k + "\n" for k in keys)
)
module(
    "Bridge.SveAligned",
    op + body + "\nend Bridge\n",
    ["Bridge.PatternRank", "Bridge.SveLaw", "Bridge.Target", "Bridge.GroupSound"],
    proof=True,
)

files = sorted((dest / "Bridge").glob("*.lean"))
for p in files:
    assert p.read_bytes() == (model / "Bridge" / p.name).read_bytes(), p
assert len(files) == 219
print("Reproduced", len(files), "bridge modules")
