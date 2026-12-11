#!/usr/bin/env python3
"""Track A port (decision 90): copy the split old tree into IsaWitnessF, mapping module paths to layers.

usage: port.py <old repo worktree> <IsaWitnessF> [--map-only]
Mapping, in priority order:
  1. lane manifests ~/fleet/tools/lanes/fresh/*.tsv rows `old_module<TAB>new_module...` (prefix IsaWitness.Std. optional);
     a split module's two halves follow its row: X.Defs -> the Defs sibling, X -> the Internal sibling.
  2. MOVES below (decision 90 concept moves).
  3. the lane of lane-map.tsv -> its layer root; a path already under that root keeps its name.
Namespaces are not changed (architecture Q6). Imports and backticked module-name literals are rewritten.
"""
import re, sys, os, glob, collections
from pathlib import Path
OLD, NEW = Path(sys.argv[1]), Path(sys.argv[2])
P = "IsaWitness.Std."
LAYER = {"base": "Base", "model": "Model", "kit": "Kit", "arch": "Arch", "forms": "Forms", "formsupport": "Forms",
         "userview": "UserView", "userview-upper": "UserView", "uv-decode": "UserView", "summaryauto": "Model",
         "release": "Release"}
MOVES = [  # (old prefix, lane) -- decision 90 / architecture section 2
    ("Kit.Run", "model"), ("Kit.Agree", "model"), ("Kit.Regime", "model"), ("Kit.SimdAccess", "model"),
    ("Kit.EndOfDecode", "model"), ("Kit.AlwaysErr", "model"), ("Summary", "model"), ("SummaryAuto", "model"),
    ("UserView.Btt.BttAuto", "model"), ("UserView.Btt.BttKeep", "model"),
    ("Translate.", "arch"), ("Exception.", "arch"), ("Memory.AccDesc", "arch"), ("Memory.Mpam", "arch"),
    ("Memory.GcsPush", "arch"), ("Memory.Security", "arch"),
    ("UserView.L1Card", "release"), ("UserView.ReleaseProjection", "release"),
    ("Forms.", "formsupport"), ("ApiTools", "base"),
    ("Kit.Closure.", "model"), ("Kit.LocFrame.", "model"),   # decision 93: generic closure/frame tooling below Summary
]
ORDER = ["Base", "Model", "Kit", "Arch", "Forms", "UserView", "Cycle", "Release", "Chip"]
def guess(short):
    first = short.split(".")[0]
    return {"Cycle": "cycle-?", "Kit": "kit", "Forms": "forms", "UserView": "userview"}.get(first, "arch")
def full(m):
    m = m.strip()
    if m.startswith("IsaWitness."): return m
    return P + m
lane = {}
for l in open(os.path.expanduser("~/fleet/tools/lanes/lane-map.tsv")):
    a = l.rstrip("\n").split("\t")
    if a and a[0].startswith("IsaWitness"): lane[a[0]] = a[1]
# source modules
src = {}
for root in ("stdlib", "chip"):
    for f in (OLD / root).rglob("*.lean"):
        rel = f.relative_to(OLD / root)
        if rel.parts[0] != "IsaWitness" or ".lake" in rel.parts: continue
        src[".".join(rel.with_suffix("").parts)] = f
def base_of(m): return m[:-5] if m.endswith(".Defs") else m
# 1. manifests
man = {}
for f in sorted(glob.glob(os.path.expanduser("~/fleet/tools/lanes/fresh/*.tsv"))):
    io, ino = 0, 1
    for l in open(f):
        h = l.lstrip("# ").rstrip("\n").split("\t")
        if "old_module" in h and "new_module" in h:
            io, ino = h.index("old_module"), h.index("new_module"); continue
        if l.startswith("#") or not l.strip(): continue
        a = l.rstrip("\n").split("\t")
        if len(a) <= max(io, ino) or a[io].startswith("("): continue
        tgt = [x.strip() for x in a[ino].split("+")]
        if not all(re.match(r"^[A-Za-z][\w.]*$", x) for x in tgt): continue
        tgt = [full(x) for x in tgt]
        man[full(a[io])] = tgt
def sib(new, kind):
    """The Defs or Internal half of a manifest target."""
    if kind == "Defs":
        if ".Internal." in new: return new.replace(".Internal.", ".Defs.", 1)
        if ".Defs." in new or new.endswith(".Defs"): return new
        return new + ".Defs"
    if ".Defs." in new: return new.replace(".Defs.", ".Internal.", 1)
    return new
def layer_root(m):
    short = m[len(P):] if m.startswith(P) else m
    for pre, ln in MOVES:
        if short.startswith(pre): return ln
    ln = lane.get(base_of(m)) or guess(short)
    if ln == "base" and short.startswith("UserView."): return "userview"   # decision 93: ProjStep & co. are not base
    return ln
FORCE = [  # (old prefix, lane): decision 93 concept placements, applied before manifests
    ("UserView.EffectsAuto", "kit"), ("UserView.SimdEffectsAuto", "kit"), ("UserView.ExclusiveEffectsAuto", "kit"),
    ("UserView.LocAlg", "model"),
    ("UserView.ReleaseProjection", "userview"), ("UserView.El0ReleaseQueries", "userview"),
    ("UserView.ReleaseSetupFrame", "userview"),
    ("Exception.Never", "kit"),                                            # burn-5 R2: a Kit tool
]
FORCE_NAME = {f"UserView.{x}": f"Arch.Fetch.{x}" for x in               # burn-5 R1: old Architecture-package fetch view
              ("FetchControl", "FetchLocal", "FetchStmt", "FetchTransport", "FetchWord", "V22")}
mp, why = {}, {}
for m in sorted(src):
    b = base_of(m); isdefs = m.endswith(".Defs")
    if m[len(P):] in FORCE_NAME or base_of(m)[len(P):] in FORCE_NAME:
        k = base_of(m)[len(P):]; mp[m] = P + FORCE_NAME[k] + (".Defs" if isdefs else ""); why[m] = "force"; continue
    fl = next((ln for pre, ln in FORCE if m[len(P):].startswith(pre)), None)
    if fl:
        L = LAYER[fl]; short = m[len(P):]
        mp[m] = P + L + "." + (short[4:] if short.startswith("Kit.") else short); why[m] = "force"; continue
    if b in man:
        tg = man[b]
        if len(tg) == 2: mp[m] = tg[0] if isdefs else tg[1]
        else: mp[m] = sib(tg[0], "Defs" if isdefs else "Internal") if (isdefs or (b + ".Defs") in src) else tg[0]
        why[m] = "manifest"; continue
    if m.startswith("IsaWitness.Chip"): mp[m] = m; why[m] = "chip"; continue
    if m == "IsaWitness.Std": continue                                  # old facade: dropped
    ln = layer_root(m)
    if ln in ("tests", "tools", None, "lane") or (ln not in LAYER and not ln.startswith("cycle")):
        why[m] = f"skip:{ln}"; continue
    layer = "Cycle" if ln.startswith("cycle") else LAYER[ln]
    short = m[len(P):]
    root = P + layer
    if short == layer or short.startswith(layer + "."): mp[m] = m
    elif ln in ("model", "base") and short.startswith("Kit."): mp[m] = root + "." + short[4:]
    elif ln == "arch" and short.startswith("Arch."): mp[m] = P + short
    else: mp[m] = root + "." + short
    why[m] = ln
# collisions
inv = collections.defaultdict(list)
for o, n in mp.items(): inv[n].append(o)
coll = {n: os for n, os in inv.items() if len(os) > 1}
with open(NEW / "PORTMAP.tsv", "w") as f:
    f.write("# old_module\tnew_module\tsource_of_rule\n")
    for o in sorted(mp): f.write(f"{o}\t{mp[o]}\t{why[o]}\n")
    for o in sorted(set(src) - set(mp)): f.write(f"{o}\t-\t{why.get(o,'dropped')}\n")
c = collections.Counter(v.split(":")[0] if v.startswith("skip") else v for v in why.values())
print("rules:", dict(c)); print("mapped", len(mp), "of", len(src), "collisions", len(coll))
for n, os_ in list(coll.items())[:10]: print("COLLISION", n, os_)
lay = collections.Counter(n.split(".")[2] if n.startswith(P) else "Chip" for n in mp.values())
print("by layer:", dict(lay))
# layering fixpoint: a module imported from a lower layer moves down to the importer's layer
def lay(n): return "Chip" if n.startswith("IsaWitness.Chip") else n.split(".")[2]
def place(o, layer):
    cur = mp[o]
    rest = cur[len(P):].split(".", 1)[1] if cur.startswith(P) else cur
    if layer == "Kit" or not rest.startswith("Kit."): pass
    return P + layer + "." + rest
THM = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:public|private|protected|noncomputable|nonrec)\s+)*(?:theorem|lemma)\b", re.M)
_dcache = {}
def isdefs(o):
    if o not in _dcache:
        n = mp[o]
        _dcache[o] = o.endswith(".Defs") or n.endswith(".Defs") or ".Defs." in n or not THM.search(src[o].read_text())
    return _dcache[o]
IMPS0 = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)", re.M)
deps = {o: [x for x in IMPS0.findall(src[o].read_text()) if x in mp] for o in mp}
demoted = {}
rdeps = collections.defaultdict(list)
for o, ds in deps.items():
    for d in ds: rdeps[d].append(o)
def rank(o): return ORDER.index(lay(mp[o]))
def down_cone(b, floor):   # b and its imports above layer floor
    seen, st = set(), [b]
    while st:
        x = st.pop()
        if x in seen or rank(x) <= floor: continue
        seen.add(x); st += deps[x]
    return seen
def up_cone(a, ceil):      # a and its importers below layer ceil
    seen, st = set(), [a]
    while st:
        x = st.pop()
        if x in seen or rank(x) >= ceil: continue
        seen.add(x); st += rdeps[x]
    return seen
nmoves = collections.Counter(); frozen = []; retarget = {}
for it in range(20000):
    bad = [(o, d) for o in sorted(mp) for d in deps[o]
           if "Chip" not in (lay(mp[o]), lay(mp[d])) and rank(d) > rank(o)]
    if not bad: break
    o, d = bad[0]
    lo, ld = lay(mp[o]), lay(mp[d])
    if not isdefs(d) and (d + ".Defs") in mp and (o, d) not in retarget and o != d + ".Defs":
        retarget[(o, d)] = d + ".Defs"; deps[o] = [y for y in deps[o] if y != d] + [d + ".Defs"]; continue
    if isdefs(d) and nmoves[d] < 4:          # decision 93 (1): definitions move down
        x, tl, how = d, lo, "Defs down"
    else:                                    # decision 93 (2): the importer moves up
        x, tl, how = o, ld, "importer up"
    nmoves[x] += 1
    if nmoves[x] > 8: frozen.append((o, d)); deps[o] = [y for y in deps[o] if y != d]; continue
    demoted.setdefault(x, (mp[x], how, d if how == "importer up" else o))
    demoted[x] = (demoted[x][0], how, d if how == "importer up" else o)
    mp[x] = place(x, tl); why[x] = how
undone = [k for k in retarget if rank(k[1]) <= rank(k[0])]   # original import no longer upward: keep it
for k in undone: del retarget[k]
print("retargets undone (importer moved up):", len(undone))
print("fixpoint iterations", it, "unresolved", frozen[:5], "retargeted imports X -> X.Defs:", len(retarget))
with open(NEW / "PORTMAP-retarget.tsv", "w") as f:
    for (o, d), r in sorted(retarget.items()): f.write(f"{o}\t{d}\t->{r}\n")
with open(NEW / "PORTMAP-demoted.tsv", "w") as f:
    for k in sorted(demoted): f.write(f"{k}\t->{mp[k]}\t{demoted[k][1]}\tvia {demoted[k][2]}\n")
print("moved:", len(demoted), collections.Counter((v[0].split('.')[2], lay(mp[k])) for k, v in demoted.items()))
inv = collections.defaultdict(list)
for o, n in mp.items(): inv[n].append(o)
coll = {n: os for n, os in inv.items() if len(os) > 1}
print("collisions after demotion", len(coll), list(coll.items())[:5])
# layering: an import must not point to a higher layer
def lay(n): return "Chip" if n.startswith("IsaWitness.Chip") else n.split(".")[2]
IMPS = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)", re.M)
up = collections.Counter(); upx = collections.defaultdict(list)
for o, n in mp.items():
    for tgt in IMPS.findall(src[o].read_text()):
        tgt = retarget.get((o, tgt), tgt)
        if tgt in mp and ORDER.index(lay(mp[tgt])) > ORDER.index(lay(n)):
            up[(lay(n), lay(mp[tgt]))] += 1; upx[(lay(n), lay(mp[tgt]))].append(f"{o} -> {tgt}")
with open(NEW / "PORTMAP-upward.tsv", "w") as f:
    for k in sorted(upx):
        for e in upx[k]: f.write(f"{k[0]}<{k[1]}\t{e}\n")
print("upward imports (layer -> higher layer):", dict(up))
if "--map-only" in sys.argv or coll: sys.exit(0 if not coll else 3)
# copy with import + module-literal rewrite
IMP = re.compile(r"^(\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?)([A-Za-z0-9_.]+)(.*)$")
lit = re.compile(r"`(IsaWitness\.(?:Std|Chip)[A-Za-z0-9_.]*)")
nlit = 0; missing = collections.Counter()
for o, n in mp.items():
    t = src[o].read_text().split("\n")
    for i, ln_ in enumerate(t):
        mm = IMP.match(ln_)
        if mm and mm.group(2).startswith("IsaWitness."):
            tgt = mm.group(2)
            tgt = retarget.get((o, tgt), tgt)
            if tgt in mp: t[i] = mm.group(1) + mp[tgt] + mm.group(3)
            else: missing[tgt] += 1
    s = "\n".join(t)
    def rl(x):
        global nlit
        if x.group(1) in mp and mp[x.group(1)] != x.group(1): nlit += 1; return "`" + mp[x.group(1)]
        return x.group(0)
    s = lit.sub(rl, s)
    dst = NEW / (n.replace(".", "/") + ".lean"); dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_text(s)
print("copied", len(mp), "module-literal rewrites", nlit, "imports of unmapped modules", sum(missing.values()))
for k, v in missing.most_common(15): print("UNMAPPED-IMPORT", k, v)
