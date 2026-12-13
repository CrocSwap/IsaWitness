#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""ModelIface G-data recorder (D597; surge-stageb). Not run at land. Turns the dump of the g_sig% summaries
(record.py's chain oleans -> Dump.lean -> one row per function: name + 9 FnSummary fields as Lean source) into the
committed generator inputs:

  inputs/modeliface_g/lists.tsv   one row per distinct Loc list: id, parent id (its longest proper prefix that is
                                  itself a listed list, or empty), the remaining elements (", "-separated), and
                                  their Loc.bit values (", "-separated; from --bits, made by loc_bits.lean.in)
  inputs/modeliface_g/sigs.tsv    one row per function: name, writes list id, reads list id, elChange, raises,
                                  calls, mayFail, choice (the last five as Lean source)

  record_data.py DUMP.tsv --bits BITS.tsv [--inputs DIR] [--diff]   --diff: report changes against the current inputs
  BITS.tsv: element <TAB> Loc.bit, for every element (loc_bits.lean.in evaluates them)
"""
import argparse, sys
from pathlib import Path


def elements(lit):
    assert lit.startswith("[") and lit.endswith("]"), lit[:80]
    body, out, depth, cur = lit[1:-1], [], 0, ""
    for ch in body:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return tuple(out)


def compress(dump, bits):
    rows, lists = [], set()
    for line in open(dump):
        c = line.rstrip("\n").split("\t")
        if len(c) != 10:
            sys.exit(f"record_data: bad dump row ({len(c)} columns): {c[0]}")
        w, r = elements(c[1]), elements(c[3])
        if c[2] != f"(IsaWitness.ModelIface.maskOf {c[1]})" or c[4] != f"(IsaWitness.ModelIface.maskOf {c[3]})":
            sys.exit(f"record_data: {c[0]}: mask field is not maskOf of its list")
        lists.update((w, r))
        rows.append((c[0], w, r, c[5:]))
    order = sorted(lists, key=lambda t: (len(t), t))
    ids = {t: f"L{i:04d}" for i, t in enumerate(order)}
    out_lists = []
    for t in order:
        p = ()
        for k in range(len(t) - 1, 0, -1):
            if t[:k] in ids:
                p = t[:k]
                break
        rest = t[len(p):]
        miss = [e for e in rest if e not in bits]
        if miss:
            sys.exit(f"record_data: no Loc.bit for {miss[:3]} (rerun loc_bits.lean.in on the new elements)")
        out_lists.append((ids[t], ids[p] if p else "", ", ".join(rest), ", ".join(str(bits[e]) for e in rest)))
    out_sigs = [(f, ids[w], ids[r], *rest) for f, w, r, rest in rows]
    return out_lists, out_sigs


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dump"); ap.add_argument("--bits", required=True)
    ap.add_argument("--inputs", default="inputs/modeliface_g"); ap.add_argument("--diff", action="store_true")
    a = ap.parse_args()
    bits = dict(l.rstrip("\n").split("\t") for l in open(a.bits) if l.strip())
    lists, sigs = compress(a.dump, {k: int(v) for k, v in bits.items()})
    d = Path(a.inputs)
    d.mkdir(parents=True, exist_ok=True)
    lt = "".join("\t".join(r) + "\n" for r in lists)
    st = "".join("\t".join(r) + "\n" for r in sigs)
    if a.diff and (d / "sigs.tsv").exists():
        old = {l.split("\t", 1)[0]: l for l in (d / "sigs.tsv").read_text().splitlines()}
        new = {l.split("\t", 1)[0]: l for l in st.splitlines()}
        ch = [f for f in new if f in old and old[f] != new[f]]
        print(f"diff: {len(new) - len(set(new) & set(old))} new, {len(set(old) - set(new))} gone, {len(ch)} changed "
              f"(list ids are renumbered when lists change; compare sigs, not ids)")
    (d / "lists.tsv").write_text(lt)
    (d / "sigs.tsv").write_text(st)
    print(f"{len(lists)} lists ({len(lt)} bytes), {len(sigs)} sigs ({len(st)} bytes)")


if __name__ == "__main__":
    main()
