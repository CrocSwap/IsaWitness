#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""C2f: a row of NAMESPACES.tsv may not vanish or change. One named row may change its folder, to one named folder.
There the runtime has exactly nine Lean files, each with its sum."""
import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import rwcheck

was, now = rwcheck.RENAMED_ROW
other = ("Std", "ext", "external", "-")
cases = [
    ("nothing changed", [was, other], [was, other], []),
    ("the named row changes to the named folder", [was, other], [now, other], []),
    ("the named row vanishes", [was, other], [other], [was]),
    ("the named row gets another folder", [was, other], [was[:3] + ("vendor/else",), other], [was]),
    ("the named row gets another kind", [was, other], [("Sail", "model", "code", now[3]), other], [was]),
    ("another row vanishes beside it", [was, other], [now], [other]),
    ("another row takes the named folder", [was, other], [was, ("Std",) + now[1:]], [other]),
    ("the way back", [now, other], [was, other], [now]),
]
for name, old, new, lost in cases:
    got = rwcheck.lost_rows(old, new)
    assert got == lost, f"{name}: {got}"
folder = now[3] + "/"
nine = {folder + n for n in rwcheck.RUNTIME_FILES}
one, extra = folder + "Sail/Attr.lean", folder + "Sail/New.lean"
files = [
    ("as expected, with other files beside", nine | {folder + "LICENSE", "a.lean"}, set(), nine | {"model/b.lean"}, ""),
    ("a file is missing", nine - {one}, set(), nine, "tree: missing ['Sail/Attr.lean'], not expected []"),
    ("its sum is missing", nine, set(), nine - {one}, "list of sums: missing ['Sail/Attr.lean'], not expected []"),
    ("file and sum are missing", nine - {one}, set(), nine - {one}, "tree: missing ['Sail/Attr.lean'], not expected []"),
    ("a file more", nine | {extra}, set(), nine, "tree: missing [], not expected ['Sail/New.lean']"),
    ("a file more, with its sum", nine | {extra}, set(), nine | {extra}, "tree: missing [], not expected ['Sail/New.lean']"),
    ("a link in place of a file", nine, {one}, nine, f"links ['{one}']"),
]
for name, tree, links, listed, want in files:
    got = rwcheck.runtime_files_wrong(tree, links, listed)
    assert got == want, f"{name}: {got}"
listing = "model/CANONICAL-SOURCES.sha256"
good = {p: p.encode() for p in nine}
good[listing] = "".join(f"{hashlib.sha256(good[p]).hexdigest()}  {p}\n" for p in sorted(nine)).encode()
sums = [
    ("every sum right", good, []),
    ("one byte more in a file", good | {one: good[one] + b" "}, [f"{listing}: {one} differs"]),
    ("a file is missing", {p: b for p, b in good.items() if p != one}, [f"{listing}: {one} missing"]),
    ("the list is missing", {p: b for p, b in good.items() if p != listing}, [f"{listing} is missing"]),
]
for name, blobs, want in sums:
    got = rwcheck.sha256_manifest(set(blobs), blobs, "", listing)
    assert got == want, f"{name}: {got}"
assert ("", listing) in rwcheck.MODEL_MANIFESTS
print(f"test-c2f-rows: {len(cases)} + {len(files)} + {len(sums)} cases OK")
