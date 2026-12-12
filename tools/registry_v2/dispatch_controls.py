"""After building Partition, run two positive and four negative controls in a fresh directory."""

import json
import re
import subprocess
import sys
from pathlib import Path

if not __debug__ or len(sys.argv) != 2:
    raise SystemExit("python3 dispatch_controls.py FRESH_OUTPUT")
r = Path(sys.argv[1])
r.mkdir()
pkg = Path("packages/Cycle/.lake/build").resolve()
rel = "IsaWitness/Std/Cycle/RegistryV2/Model/Partition"
setup = json.loads((pkg / "ir" / (rel + ".setup.json")).read_text())
old = setup["name"]
setup["name"] = "CheckReg"
art = str(pkg / "lib/lean" / rel)
setup["importArts"][old] = [
    [art + ".olean", art + ".olean.server"],
    [art + ".ir.sig", art + ".ir"],
]
config = r / "CheckReg.setup.json"
config.write_text(json.dumps(setup))
expect = []

base = Path("IsaWitness/Std/Cycle/RegistryV2/Model")
body = (base / "ImmSites.lean").read_text().split("def immSites")[1].split("\nend")[0]
pieces = body.split("    ⟨")
assert len(pieces) == 24
pieces[1], pieces[2] = pieces[2], pieces[1]
s = """module
import IsaWitness.Std.Cycle.RegistryV2.Model.Partition
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception
namespace IsaWitness.Std.Cycle.RegistryV2.Model
"""
for name, t in [
    ("baseline", body),
    ("swap", "    ⟨".join(pieces)),
    ("flip", body.replace("0x22#8", "0x23#8", 1)),
    ("operand", body.replace("slice __opcode 0 5", "slice __opcode 1 5", 1)),
]:
    s += (
        "def "
        + name
        + t
        + "\nexample (pc : Int) (w : BitVec 32) : __DecodeA64_DataProcImm pc w = compileSites terminal ("
        + name
        + " w) := by rfl\n"
    )
    if name != "baseline":
        expect.append(s.count("\n"))
part = (
    (base / "LoadStoreCorrect.lean").read_text().split("  change ")[1].split(" = _")[0]
)
for n, t in [
    ("baseLoad", part),
    ("omit", part.replace("    __DecodeA64_LoadStore__seg1 pc w,\n", "")),
]:
    s += (
        "example (pc : Int) (w : BitVec 32) : __DecodeA64_LoadStore pc w = "
        + t
        + " := by rfl\n"
    )
    if n != "baseLoad":
        expect.append(s.count("\n"))
(r / "CheckReg.lean").write_text(s + "end IsaWitness.Std.Cycle.RegistryV2.Model\n")
proc = subprocess.run(
    ["lake", "env", "lean", "--setup=" + str(config), str(r / "CheckReg.lean")],
    text=True,
    check=False,
    stdout=subprocess.PIPE,
    stderr=subprocess.STDOUT,
    timeout=90,
)
(r / "controls.log").write_text(proc.stdout)
errs = [line for line in proc.stdout.splitlines() if "error:" in line]
assert proc.returncode == 1 and len(errs) == 4, errs
for line, number in zip(errs, expect, strict=True):
    assert re.search(
        rf"CheckReg\.lean:{number}:\d+: error: Tactic `rfl` failed", line
    ), line
print(
    "Both original equations passed. Swapped sites, flipped guard, changed operand and omitted segment all failed rfl."
)
