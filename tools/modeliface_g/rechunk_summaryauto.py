#!/usr/bin/env python3
"""D813 chain cut: re-chunk the SummaryAuto summaries by call-depth level.

Inputs (read only): the 43 SummaryAuto/S*.lean modules, a callee table (function TAB monadic callees, from the Gen's
own `monadicCallees` run against the landed oleans) and the land-store times. Output: SummaryAuto/L<lv>P<k>.lean pieces
(level lv = 1 + the deepest callee level inside SummaryAuto), each about TARGET_S A725-s of estimated work, importing
every piece of level lv-1 (so the closure is all lower levels, a superset of each function's callees). The 43 old
modules become thin public re-exports of the pieces that hold their own and all earlier functions, so their import
closure, and the only consumer (Kit.SysTableCore.Restoring), are unchanged.

usage: rechunk.py SUMMARYAUTO_DIR CALLEES_TSV TIMES_TSV [TARGET_S]"""
import collections, math, os, re, sys

D, CALLEES, TIMES = sys.argv[1:4]
TARGET_S = float(sys.argv[4]) if len(sys.argv) > 4 else 10.0
PFX = "IsaWitness.ModelIface.Core.P.Model.SummaryAuto"
BASE_PUBLIC = ["IsaWitness.ModelIface.Core.Interface.Roots", "IsaWitness.ModelIface.Core.P.Model.Summary.Gen"]
BASE_PRIVATE = ["IsaWitness.ModelIface.Core.P.Model.Summary.Gen", "IsaWitness.ModelIface.Core.P.Model.Summary.Laws",
                "IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core"]

old = sorted(f[:-5] for f in os.listdir(D) if re.fullmatch(r"S\d\dC\d+P\d+(P\d+)?\.lean", f))
order, home, count = [], {}, collections.Counter()           # global (planner, callee-first) function order
for m in old:
    for blk in re.findall(r"#sum_gen_slice \[(.*?)\]", open(os.path.join(D, m + ".lean")).read(), re.S):
        for n in re.findall(r"ArmFull\.Functions\.[A-Za-z0-9_'.]+[A-Za-z0-9_']", blk):
            order.append(n); home[n] = m; count[m] += 1
assert len(order) == len(set(order)), "a function appears twice"
calls = {}
for line in open(CALLEES):
    n, _, cs = line.rstrip("\n").partition("\t")
    calls[n] = [c for c in cs.split() if c in home]
missing = [n for n in order if n not in calls]
assert not missing, f"no callee row for {len(missing)} functions, e.g. {missing[:3]}"
times = {}
for line in open(TIMES):                                     # latest row per module wins
    c = line.rstrip("\n").split("\t")
    if len(c) >= 3:
        try: times[c[0]] = float(c[2])
        except ValueError: pass
cost = {n: times.get(f"{PFX}.{home[n]}", 1.0) / count[home[n]] for n in order}
if os.environ.get("COSTS"):                                   # the Gen's own SUM_GEN_LOG: name, ok/FAIL, ms, ...
    for line in open(os.environ["COSTS"]):
        c = line.rstrip("\n").split("\t")
        if len(c) >= 3 and c[0] in cost and c[2].isdigit():
            cost[c[0]] = int(c[2]) / 1000.0
OVERHEAD_S = float(os.environ.get("OVERHEAD_S", "0"))       # fixed cost per piece (imports, env setup)
CALLEE_IMPORTS = os.environ.get("IMPORTS") == "callee"

level = {}
for n in order:                                              # callee-first order: callees already have a level
    assert all(c in level for c in calls[n]), f"{n} calls a later function"
    level[n] = 1 + max((level[c] for c in calls[n]), default=0)

pieces = {}                                                   # (lv, k) -> [functions in global order]
for lv in sorted(set(level.values())):
    fs = [n for n in order if level[n] == lv]
    k = max(1, math.ceil(sum(cost[n] for n in fs) / max(TARGET_S - OVERHEAD_S, 1.0)))
    bins = [[0.0, i, []] for i in range(k)]                   # LPT: heaviest first into the lightest bin
    for n in sorted(fs, key=lambda n: (-cost[n], order.index(n))):
        b = min(bins, key=lambda b: (b[0], b[1]))
        b[0] += cost[n]; b[2].append(n)
    rank = {n: i for i, n in enumerate(order)}
    for _, i, members in bins:
        if members:
            pieces[(lv, i + 1)] = sorted(members, key=rank.get)
name = {key: f"L{key[0]:02d}P{key[1]:02d}" for key in pieces}
where = {n: key for key, fs in pieces.items() for n in fs}

def slice_body(fs):
    """One name per line; a name too long for its comma (C6, 100 chars) keeps the line to itself."""
    out = []
    for i, n in enumerate(fs):
        last = i == len(fs) - 1
        if last:
            out.append(f"  {n}")
        elif len(n) + 3 > 100:
            out.append(f"  {n}\n  ,")
        else:
            out.append(f"  {n},")
    return "\n".join(out)

def imports(public, private):
    out = ["module"] + [f"public import {m}" for m in public] + [f"import {m}" for m in private]
    return "\n".join(out) + "\n"

for f in os.listdir(D):                                       # stale pieces from an earlier run
    if re.fullmatch(r"L\d\dP\d\d\.lean", f):
        os.remove(os.path.join(D, f))
for key, fs in sorted(pieces.items()):
    lv = key[0]
    if CALLEE_IMPORTS:                                        # only the pieces holding this piece's callees
        below = sorted({f"{PFX}.{name[where[c]]}" for n in fs for c in calls[n] if where[c] != key})
    else:
        below = [f"{PFX}.{name[k]}" for k in sorted(pieces) if k[0] == lv - 1]
    est = sum(cost[n] for n in fs)
    how = ("the pieces holding\nits functions' monadic callees" if CALLEE_IMPORTS
           else "every piece one level\ndown, whose import closure is all lower levels")
    text = imports(BASE_PUBLIC + below, BASE_PRIVATE + below) + f"""
/-! SummaryAuto summaries: {len(fs)} functions at call-depth level {lv}, about {est:.0f} A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-{lv} function
calls monadic SummaryAuto functions of lower levels only; this piece imports {how}. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
""" + slice_body(fs) + "\n]\n"
    open(os.path.join(D, name[key] + ".lean"), "w").write(text)

seen = []
for m in old:                                                 # thin re-exports, same closure as before
    seen += [n for n in order if home[n] == m]
    need = sorted({name[where[n]] for n in seen})
    text = imports(BASE_PUBLIC + [f"{PFX}.{p}" for p in need], []) + f"""
/-! Re-export (D813 chain cut): the summaries this module and every earlier planner module held
now live in the level pieces imported above. The name and import closure stay for consumers. -/
"""
    open(os.path.join(D, m + ".lean"), "w").write(text)

L = max(level.values())
print(f"{len(order)} functions, {L} levels, {len(pieces)} pieces (target {TARGET_S:g} s), {len(old)} re-exports")
for lv in range(1, L + 1):
    ks = [k for k in pieces if k[0] == lv]
    mx = max(sum(cost[n] for n in pieces[k]) for k in ks)
    print(f"  level {lv:2d}: {len(ks):2d} pieces, {sum(len(pieces[k]) for k in ks):4d} functions, max piece {mx:5.1f} s")
