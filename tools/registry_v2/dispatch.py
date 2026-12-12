"""Rebuild the 74 ordered site tables and 4 segment chains in a fresh directory.
Run from the IsaWitness root with the pinned index from tools/registry_v2/README.md.
The output is a candidate for Lean checking, never a correctness certificate.
"""

import hashlib
import json
import pathlib
import re
import subprocess
import sys
import textwrap
from pathlib import Path

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("python3 dispatch.py INDEX.json FRESH_OUTPUT")

P = pathlib.Path

index = P(sys.argv[1])
assert (
    hashlib.sha256(index.read_bytes()).hexdigest()
    == "2c5db1610989bf3e811e918064478fa8bb15836fc62a443d23ece8e4378d1cc6"
)
assert (
    subprocess.check_output(
        ["git", "rev-parse", "HEAD:model/ArmFull"], text=True
    ).strip()
    == "bc9ef94fdf64eb659ba16ac8b5698a121f7bdb59"
)
groups = {g["name"]: g["clauses"] for g in json.loads(index.read_bytes())["groups"]}
dest = P(sys.argv[2])
dest.mkdir()
out = dest / "source"
out.mkdir()
data = {}
for src in sorted(P("model/ArmFull/Fn").glob("M*.lean")):
    t = src.read_text()
    for m in re.finditer(
        r"^def (__DecodeA64_\w+) .*? : SailM (Unit|Bool) := do\n", t, re.MULTILINE
    ):
        n, ty = m.groups()
        end = t.index("\n\n", m.end())
        body = t[m.start() : end]
        ranks = [int(x) for x in re.findall(r"writeReg\s+SEE\s+(\d+)", body)]
        roots = re.findall(r"\((decode_\w+)", body)
        calls = re.findall(r"\((__DecodeA64_\w+__seg\d+)", body)
        assert n not in data
        data[n] = (src.stem, ty, ranks, roots, calls)
        (out / n).write_text(body)
for n, ls in groups.items():
    seq = data[n][4] or [n]
    rr = [x for a in seq for x in data[a][2]]
    dd = [x for a in seq for x in data[a][3]]
    assert rr == [x[0] for x in ls] and dd == [x[1] for x in ls], n
    if data[n][4]:
        assert seq == [n + "__seg" + str(i) for i in range(len(seq))]
        assert [data[x][1] for x in seq] == ["Bool"] * (len(seq) - 1) + ["Unit"]
    print(n, len(seq), len(ls))
assert len(data) == 81
(out / "layout.json").write_text(json.dumps(data))

src = out
query = dest / "Names.lean"
query.write_text(
    "import ArmFull\nopen Sail ArmFull ArmFull.Functions\n"
    + "".join(
        "#check @" + x + "\n"
        for x in sorted(set(data) | {n for v in data.values() for n in v[3]})
    )
)
with (dest / "Names.log").open("w") as log:
    subprocess.run(
        ["lake", "env", "lean", str(query)], stdout=log, check=True, timeout=90
    )


def module(name, body, imports=(), extra="", proof=False):
    p = dest / "generated" / Path(name.replace(".", "/") + ".lean")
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


pat = re.compile(
    r"let\s+(w__\d+)\s+←\s+\(\(\s*do\s+if\s+(.*?)\s+then\s+\(do\s+let\s+(w__\d+)\s+←\s+\(\(\s*do\s+readReg\s+SEE\s*\)\s*:\s*SailM\s+Int\s*\)\s+\(pure\s+\(\(\(\3\s+<b\s+(\d+)\)\s*:\s*Bool\)\)\)\)\s+else\s+\(pure\s+false\)\s*\)\s*:\s*SailM\s+Bool\s*\)\s+if\s+\(\1\s*:\s*Bool\)\s+then\s+\(do\s+writeReg\s+SEE\s+\4\s*\n",
    re.DOTALL,
)


def emit(n, fn, ty, key, count):
    t = (src / ("__DecodeA64_" + n)).read_text()
    if key == "Load6":
        a = t.index("let w__432 ←")
        b = t.index("writeReg SEE 661", a)
        raw = " ".join(t[a:b].split())
        g, h = raw.split(" then (do if ")
        inner, end = h.split(" then (do let w__430")
        inner = inner.replace("0 5) ((", "0 5); ((")
        raw = (
            g
            + " && "
            + inner
            + " then (do let w__430"
            + end.replace("else (pure false)) else", "else")
        )
        t = t[:a] + raw + " " + t[b:]
    pos = t.index(":= do") + 5
    sites = []
    real = "__DecodeA64_" + n in reals
    params = "(real : Type) [SailReal real] " if real else ""
    arg = "real " if real else ""
    rarg = "(real := real) " if real else ""
    for i in range(count):
        m = pat.match(t, pos + len(t[pos:]) - len(t[pos:].lstrip()))
        assert m, (i, t[pos:].strip()[:110])
        start = m.end()
        depth = 1
        for j in range(start, len(t)):
            depth += (t[j] == "(") - (t[j] == ")")
            if depth == 0:
                break
        body = textwrap.indent(textwrap.dedent(t[start:j]), "        ")
        body = re.sub(
            r"\((decode_\w+)",
            lambda x: x[0] + (" (real := real)" if x[1] in reals else ""),
            body,
        )
        guard = " ".join(m[2].split())
        sites.append("    ⟨" + guard + ", " + m[4] + ", (do\n" + body + ")⟩")
        pos = j + 1
        if i < count - 1:
            a = re.match(r"\s+else\s+\(do", t[pos:])
            assert a, t[pos : pos + 100]
            pos += a.end()
    tail = re.sub(r"\s+", "", t[pos:])
    expected = (
        "else(do(__ArmCertEndOfDecode())sailThrow((Error_Undefined())))"
        if ty == "Unit"
        else "else(puretrue)"
    )
    assert tail == expected + ")" * (count - 1), (n, tail, expected, count)
    op = "open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception\n"
    name = key[0].lower() + key[1:]
    module(
        key + "Sites",
        op
        + "\ndef "
        + name
        + "Sites "
        + params
        + "(__opcode : BitVec 32) : List (Site "
        + ty
        + ") := [\n"
        + ",\n".join(sites)
        + " ]",
        ["Site"],
        "public import ArmFull.Fn." + fn + "\n",
    )
    miss = "terminal" if ty == "Unit" else "(pure true)"
    lemma = ""
    tactic = "rfl"
    if key == "Load6":
        lemma = """
private theorem nested (a b : Bool) (k : SailM Bool) :
    (if a then (if b then k else pure false) else pure false) =
    (if a && b then k else pure false) := by
  cases a <;> rfl
"""
        tactic = "unfold __DecodeA64_LoadStore__seg6\n  simp only [nested]\n  rfl"
    module(
        key + "Eq",
        op
        + lemma
        + f"""
theorem {name}_eq {params}(pc : Int) (w : BitVec 32) :
    __DecodeA64_{n} {rarg}pc w = compileSites {miss} ({name}Sites {arg}w) := by
  {tactic}
""",
        [key + "Sites", "Compile"] + (["Terminal"] if ty == "Unit" else []),
        proof=True,
    )
    name = key[0].lower() + key[1:]
    miss = "terminal" if ty == "Unit" else "(pure true)"
    module(
        key + "First",
        f"""open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

theorem {name}_first {params}(pc : Int) (w : BitVec 32) (s : SequentialState Regs oracleChoiceSource) :
    __DecodeA64_{n} {rarg}pc w s =
      resumeSite {miss} (firstSite (Register.SEE.get s.regs) ({name}Sites {arg}w)) s := by
  rw [{name}_eq]
  exact first_correct _ _ _
""",
        [key + "Eq", "FirstCorrect"],
        proof=True,
    )


reals = set(
    re.findall(r"^@(\w+)", (src.parent / "Names.log").read_text(), re.MULTILINE)
)
assert len(reals) == 667
for n, (fn, ty, rr, roots, seq) in data.items():
    if not rr or len(rr) == 1:
        continue
    short = n.removeprefix("__DecodeA64_")
    k = (
        short.replace("__seg", "Seg")
        .replace("DataProcImm", "Imm")
        .replace("LoadStoreSeg", "Load")
    )

    assert (n in reals) == any(x in reals for x in roots)
    emit(short, fn, ty, k, len(rr))
    print(k)

op = "open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions\n"
for g, k, label, count, rs in [
    ("LoadStore", "Load", "loadStore", 9, []),
    ("DataProcFPSIMD", "DataProcFPSIMDSeg", "fpSimd", 16, [*range(10), 14]),
    ("SME", "SMESeg", "sme", 17, [1, 5, 6, 7, 8, 15, 16]),
    ("SVE", "SVESeg", "sve", 29, [0, 1, 2, 3, 4, 10, 17]),
]:
    params = "(real : Type) [SailReal real] " if rs else ""
    arg = "real " if rs else ""
    rarg = "(real := real) " if rs else ""
    keys = [k + str(i) for i in range(count)]
    names = [x[0].lower() + x[1:] for x in keys]
    site = [
        x + "Sites " + ("real " if i in rs else "") + "w" for i, x in enumerate(names)
    ]
    realcall = [
        "__DecodeA64_"
        + g
        + "__seg"
        + str(i)
        + " "
        + ("(real := real) " if i in rs else "")
        + "pc w"
        for i in range(count)
    ]

    def chain(xs):
        return "chain (" + xs[-1] + ") [\n    " + ",\n    ".join(xs[:-1]) + "]"

    group = chain(
        [
            "runSite "
            + ("terminal" if i == count - 1 else "(pure true)")
            + " ("
            + s
            + ")"
            for i, s in enumerate(site)
        ]
    )
    module(
        g + "Run",
        op
        + f"""
def {label}Run {params}(w : BitVec 32) : SailM Unit :=
  {group}
""",
        ["RunSite", "Terminal", "Chain"] + [x + "Sites" for x in keys],
    )
    eqs = ",\n    ".join(x + "_eq" for x in names)
    module(
        g + "Correct",
        op
        + f"""
theorem {label}_correct {params}(pc : Int) (w : BitVec 32) :
    __DecodeA64_{g} {rarg}pc w = {label}Run {arg}w := by
  change {chain(realcall)} = _
  simp only [{eqs}, run_correct]
  rfl
""",
        [g + "Run", "RunCorrect"] + [x + "Eq" for x in keys],
        "public import ArmFull.Fn." + ("M1546" if g == "SME" else "M1547") + "\n",
        True,
    )

files = sorted((dest / "generated").glob("*.lean"))
assert len(files) == 230
base = P("IsaWitness/Std/Cycle/RegistryV2/Model")
for p in files:
    assert p.read_bytes() == (base / p.name).read_bytes(), p
print("Verified", len(files), "generated modules")
