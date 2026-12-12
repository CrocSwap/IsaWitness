#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Crocodile Labs Inc.
# SPDX-License-Identifier: Apache-2.0
"""Run the query-draw scan over the built library (every library module except the generated Choice closure).

Writes a temporary Lean file that imports every library module and runs `#query_draw_scan`
(tools/census/QueryDrawScan.lean supplies the command); output census/query-draw-scan.tsv.
Run from the package directory after `lake build`.
"""
import subprocess
import tempfile
from pathlib import Path

mods = sorted(str(p.with_suffix("")).replace("/", ".") for p in Path("IsaWitness/Std").rglob("*.lean")
              if p.name != "Std.lean" and "/Choice/" not in str(p))  # Choice: generated keep lemmas
body = Path("tools/census/QueryDrawScan.lean").read_text().replace("import Lean\n", "", 1)
header = "import Lean\n" + "".join(f"import {m}\n" for m in mods)
# imports must precede the module doc and copyright comment
body = body.split("open Lean Meta Elab Command", 1)[1]
src = header + "open Lean Meta Elab Command" + body + "\n#query_draw_scan\n"
with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=".", delete=False) as f:
    f.write(src)
    tmp = f.name
try:
    subprocess.run(["lake", "env", "lean", "-j1", "-M12288", tmp], check=True)
finally:
    Path(tmp).unlink()
