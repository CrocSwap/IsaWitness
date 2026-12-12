#!/usr/bin/env python3
"""check.py OUT REPO: compare a regen.sh run with the committed model.

* raw_tree_sha256: the generator output under OUT/raw/ArmFull, every file except lakefile.toml and
  lake-manifest.json (they name the absolute --lean-lib-path), hashed as sorted "sha256  path" lines.
* Post-passed files under OUT/post are compared with model/CANONICAL-SOURCES.sha256 (ArmFull under
  model/, Sail runtime under vendor/lean-sail/).
* A mismatch is accepted only if ACCEPTANCE.json lists the file under expected_differences and every
  differing line is a "Type quantifiers" doc-comment line that is equal to the committed one once Sail's
  existential counters (k_ex<digits>_) are erased. Line counts must be equal.
Writes OUT/check.json; exit status 0 iff no unaccepted difference.
"""
import hashlib, json, os, re, sys
from pathlib import Path

out, repo = Path(sys.argv[1]), Path(sys.argv[2])
src = repo / "model" / "sources"
acc = json.loads((src / "ACCEPTANCE.json").read_text())
expected = {d["path"]: d for d in acc.get("expected_differences", [])}

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def tree_hash(root, skip=()):
    rows = sorted(f"{sha(p)}  {p.relative_to(root).as_posix()}" for p in root.rglob("*")
                  if p.is_file() and p.name not in skip)
    return hashlib.sha256(("\n".join(rows) + "\n").encode()).hexdigest(), len(rows)

raw_h, raw_n = tree_hash(out / "raw" / "ArmFull", skip=("lakefile.toml", "lake-manifest.json"))
post_h, post_n = tree_hash(out / "post")

KEX = re.compile(r"k_ex\d+_")
def doc_only(a, b):
    la, lb = a.splitlines(), b.splitlines()
    if len(la) != len(lb): return False, -1
    n = 0
    for x, y in zip(la, lb):
        if x == y: continue
        n += 1
        if "Type quantifiers:" not in x or "Type quantifiers:" not in y or KEX.sub("K", x) != KEX.sub("K", y):
            return False, n
    return True, n

canon = {}
for line in (repo / "model" / "CANONICAL-SOURCES.sha256").read_text().splitlines():
    h, p = line.split(None, 1); canon[p] = h
def post_path(p):
    return out / "post" / (p[len("model/"):] if p.startswith("model/") else p[len("vendor/lean-sail/"):])

matched, accepted, failed, missing = 0, [], [], []
for p, h in sorted(canon.items()):
    q = post_path(p)
    if not q.exists(): missing.append(p); continue
    if sha(q) == h: matched += 1; continue
    ok, n = doc_only((repo / p).read_text(), q.read_text()) if p in expected else (False, 0)
    (accepted if ok else failed).append({"path": p, "differing_lines": n})
listed = {p for p in canon}
extra = sorted(f"model/{q.relative_to(out / 'post').as_posix()}" for q in (out / "post").rglob("*.lean")
               if not q.relative_to(out / "post").as_posix().startswith("Sail")
               and f"model/{q.relative_to(out / 'post').as_posix()}" not in listed)
unused = sorted(set(expected) - {a["path"] for a in accepted})
res = {"raw_tree_sha256": raw_h, "raw_files": raw_n, "post_tree_sha256": post_h, "post_files": post_n,
       "canonical_files": len(canon), "byte_identical": matched, "accepted_differences": accepted,
       "unaccepted_differences": failed, "missing": missing, "extra": extra,
       "expected_but_identical": unused,
       "verdict": "PASS" if not (failed or missing or extra) else "FAIL"}
(out / "check.json").write_text(json.dumps(res, indent=2) + "\n")
print(json.dumps({k: (len(v) if isinstance(v, list) else v) for k, v in res.items()}))
sys.exit(0 if res["verdict"] == "PASS" else 1)
