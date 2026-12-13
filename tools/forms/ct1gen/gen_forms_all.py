#!/usr/bin/env python3
"""ct-1 (D578/D585): partition an Ext6 whole-tree dump into private Forms Data modules.
Usage: gen_forms_all.py EXT6_ALL.out WORKTREE [MAX_LINES]
- family(form) = IsaWitness.Std.Forms.<A>.<B> of its spec; a definition used by exactly one family goes to
  IsaWitness/Forms/<A>/<B>/Data*.lean, one used by several to IsaWitness/Forms/Common/Data<k>.lean (layered by
  dependency so imports form a DAG), shards capped at MAX_LINES (default 1500) lines.
- Emission per declaration is gen_forms_data.py's (same respelling, Prop split, aux skipping, wrapping)."""
import re, sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_forms_data_lib as G

ext, wt = sys.argv[1], sys.argv[2]
MAXL = int(sys.argv[3]) if len(sys.argv) > 3 else 1500
D, I, S, F = G.load(ext)
keep, skipped = G.select(D, I)
# source-copied definitions call same-module helpers by dot notation (`control.lower`), which the probe's
# deps miss for structural recursion: add every same-module definition named `<T>.<field>` for such a `.field`
_by_mod_short = collections.defaultdict(list)
for n in D: _by_mod_short[(D[n]["mod"], G.pub(n).rsplit(".", 1)[-1])].append(n)
_ind_pub = {G.pub(x) for x in G.INDN} | {G.pub(x) for x in G.IND}
def _reaches_n(c, n, lim=4000):
    st, seen = [c], set()
    while st and len(seen) < lim:
        x = st.pop()
        if x == n: return True
        if x in seen or x not in D: continue
        seen.add(x); st += D[x]["deps"]
    return False
_st = [n for n in keep if G.is_rec(D, n)]; _n_dot = 0
while _st:
    n = _st.pop()
    if not G.is_rec(D, n) or "a" not in D[n] or not D[n]["a"]: continue
    for f in set(re.findall(r"\.([a-z][\w']*)\b", G.slice_src(D[n]["mod"], D[n]["a"], D[n]["b"]))):
        for c in _by_mod_short.get((D[n]["mod"], f), ()):
            if c == n or G.pub(c).rsplit(".", 1)[0] not in _ind_pub: continue
            if _reaches_n(c, n): continue   # c already depends on n: a back edge, not a helper
            if c not in D[n]["deps"]: D[n]["deps"].append(c)
            if c not in keep:
                keep.add(c); _n_dot += 1; _st.append(c)
                _st2 = list(D[c]["deps"])
                while _st2:
                    d = _st2.pop()
                    if d in D and d not in keep: keep.add(d); _st2 += D[d]["deps"]; _st.append(d)
print(f"dot-notation helpers added: {_n_dot}", file=sys.stderr)
# instances are not in the probe output: copy the `instance` blocks of the kept declarations' source files
# whose text names a kept declaration or inductive of that file (e.g. `instance : Monad Effects`)
_kept_by_mod = collections.defaultdict(set)
for n in keep: _kept_by_mod[D[n]["mod"]].add(G.pub(n).rsplit(".", 1)[-1])
for n in G.INDN: _kept_by_mod[G.IND[n]["mod"]].add(G.pub(n).rsplit(".", 1)[-1])
_n_inst = 0
for mod, shorts in list(_kept_by_mod.items()):
    src = G._lines(os.path.join(G.SRC, *mod.split(".")) + ".lean"); stack = []
    for i, ln in enumerate(src):
        mns = re.match(r"^namespace\s+(\S+)", ln)
        if mns: stack.append(mns.group(1)); continue
        if re.match(r"^end\b", ln) and stack: stack.pop(); continue
        if not re.match(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:noncomputable\s+)?instance\b", ln): continue
        b = i + 1
        while b < len(src) and src[b].strip() and not re.match(r"^\S", src[b]): b += 1
        txt = "".join(src[i:b])
        if not set(re.findall(r"[\w']+", txt)) & shorts: continue
        ns = ".".join(stack) if stack else "IsaWitness.Std"
        if not ns.startswith("IsaWitness.Std"): ns = "IsaWitness.Std." + ns
        name = f"{ns}.inst_L{i + 1}"
        D[name] = dict(mod=mod, a=i + 1, b=b, lv="", deps=[], ty="", val="", src=True)
        keep.add(name); _n_inst += 1
print(f"instances copied from source: {_n_inst}", file=sys.stderr)
# declarations the probe never recorded (tactic-built defs such as Convert.scaledBounds) that a source-copied
# declaration names: copy them from the same source file too, to a fixpoint
_known_short = collections.defaultdict(set)
for _n in list(D) + list(G.TH) + list(G.IND): _known_short[G.pub(_n).rsplit(".", 1)[-1]].add(_n)
# index of top-level declarations in the v10 Forms/Kit/Model sources: (short) -> [(full, mod, a, b)]
_SRCIDX = collections.defaultdict(list)
_DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:def|abbrev|theorem|lemma)\s+([\w.']+)")
for _root, _ds, _fs in os.walk(os.path.join(G.SRC, "IsaWitness", "Std")):
    if re.search(r"/(Cycle|Arch|Chip|UserView|Release|Proof|Probe)(/|$)", _root): continue
    for _f in _fs:
        if not _f.endswith(".lean"): continue
        _p = os.path.join(_root, _f); _mod = os.path.relpath(_p, G.SRC)[:-5].replace(os.sep, ".")
        _src = G._lines(_p); _stack = []
        for i, ln in enumerate(_src):
            mns = re.match(r"^namespace\s+(\S+)", ln)
            if mns: _stack.append(mns.group(1)); continue
            if re.match(r"^end\b", ln) and _stack: _stack.pop(); continue
            m = _DECL.match(ln)
            if not m: continue
            b = i + 1
            while b < len(_src) and (not _src[b].strip() and b + 1 < len(_src) and re.match(r"^\s", _src[b + 1]) or re.match(r"^\s+\S", _src[b])): b += 1
            ns = ".".join(_stack) if _stack else "IsaWitness.Std"
            if not ns.startswith("IsaWitness.Std"): ns = "IsaWitness.Std." + ns
            full = f"{ns}.{m.group(1)}"
            _SRCIDX[m.group(1).rsplit(".", 1)[-1]].append((full, _mod, i + 1, b))
_n_unrec = 0; _st = [n for n in keep if G.is_rec(D, n)]
# explicit extras (EXTRASRC.txt, full names relative to IsaWitness.Std): unrecorded declarations named only by
# copied theorems, which this scan (definitions only) cannot see
_xp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "EXTRASRC.txt")
for _x in (open(_xp).read().split() if os.path.exists(_xp) else []):
    _full = "IsaWitness.Std." + _x
    for c in _SRCIDX.get(_x.rsplit(".", 1)[-1], ()):
        if c[0] == _full and _full not in D:
            D[_full] = dict(mod=c[1], a=c[2], b=c[3], lv="", deps=[], ty="", val="", src=True)
            keep.add(_full); _n_unrec += 1; _st.append(_full)
while _st:
    n = _st.pop()
    if not D[n].get("a"): continue
    mod = D[n]["mod"]; txt = G.slice_src(mod, D[n]["a"], D[n]["b"])
    bare = set(re.findall(r"(?<![\w.'])([a-z][\w']*)", txt)); dots = set(re.findall(r"(?<=\.)([a-z][\w']*)", txt))
    caps = set(re.findall(r"\b([A-Z][\w']*)\b", txt))
    _bnd = set()   # locally bound names (binders, fun/let/have/obtain, match patterns) are not references
    for g in re.findall(r"[({⦃\[]\s*([\w' ]+?)\s*:(?!=)", txt): _bnd.update(g.split())
    for g in re.findall(r"\b(?:fun|intro|rintro|∀|∃|λ)\s+([\w' _]+?)\s*(?:=>|,|:)", txt): _bnd.update(g.split())
    _bnd.update(re.findall(r"\b(?:let|have|obtain|set)\s+([\w']+)", txt))
    for g in re.findall(r"\|\s*\.?[\w.']+([\w' ]*)=>", txt): _bnd.update(g.split())
    bare -= _bnd
    bare -= set(re.findall(r"(?m)^[ \t]+([a-z_][\w']*)(?:[ \t]+[\w'_]+)*[ \t]*:=", txt))
    bare -= set(re.findall(r"(?:\bwith|,|\{)\s*([a-z_][\w']*)\s*:=", txt))
    bare -= dots   # also written dotted somewhere (`Effects.signal`): a qualified reference, not this file's bare name
    for tok in bare:
        if tok in _known_short: continue
        cands = [c for c in _SRCIDX.get(tok, ()) if c[0] not in D and c[0] not in G.TH]
        same = [c for c in cands if c[1] == mod and tok in bare]
        pick = same   # conservative: bare, same file, not bound, not a field (dot calls go through EXTRASRC.txt)
        if not pick: continue
        name, cmod, a, b = pick[0]
        print(f"unrecorded: {G.pub(name)[15:]} <- {G.pub(n)[15:]} ({tok})", file=sys.stderr)
        D[name] = dict(mod=cmod, a=a, b=b, lv="", deps=[], ty="", val="", src=True)
        keep.add(name); _known_short[tok].add(name); _n_unrec += 1; _st.append(name)
print(f"unrecorded source definitions copied: {_n_unrec}", file=sys.stderr)
fam = lambda n: n.split(".")[3] if n.startswith("IsaWitness.Std.Forms.") else None
# users: forms reaching each kept decl (defs via deps; inductives via the defs that mention them)
deps = {n: [d for d in D[n]["deps"] if d in keep or d in G.INDN] for n in keep}
# cited theorems: those named in the emitted data (kept values, data fields), closed under their citations
_parts = [D[n]["val"] for n in keep]
for _, a in S: _parts += [a[i] for i in (1, 2, 6, 9, 11) if i < len(a)]
for e in F.values(): _parts += [e[i] for i in (2, 4, 6, 8, 10, 12) if i < len(e)]
_toks = set(re.findall(r"[\w.'«»]+", "\n".join(_parts)))
_rel = lambda t: t[len("IsaWitness.Std."):] if t.startswith("IsaWitness.Std.") else t
cites = collections.defaultdict(list)   # decl -> theorems it names
for n in keep:
    ts = set(re.findall(r"[\w.'«»]+", D[n]["val"]))
    cites[n] = [t for t in G.TH if (_rel(t) in ts or t in ts) and G.TH[t]["a"] > 0]
_short_th = collections.defaultdict(list)
for t in G.TH: _short_th[t.rsplit(".", 1)[-1]].append(t)
_srctoks = set()
for n in keep:   # source-copied definitions cite theorems by (short) name in their source text
    if G.is_rec(D, n): _srctoks |= set(re.findall(r"[\w']+", G.slice_src(D[n]["mod"], D[n]["a"], D[n]["b"])))
_far = lambda t: bool(re.search(r"\.(Cycle|Arch|Chip|UserView|Release|Proof|Probe)\b", G.TH[t]["mod"])) or _proofy(t)
VALIDY = re.compile(r"(?:\.|\bProg\.)(Reads|Writes|Calls|Raises|ChoiceSites|NoRaise|Safe|FramesOK|CallArgs|DrawsSafe)\b|\.Frames\b")
def _proofy(t):   # spec/witness/step facts are replaced by FormValid (generic step); never copied
    x = G.TH[t]; head = G.slice_src(x["mod"], x["a"], min(x["b"], x["a"] + 3))
    # Valid-layer facts over Prog (reads/writes/frames/...) come from lane-c's family lemmas (D660), and the
    # setRegs frame proofs are gone from Prog (D656): Data copies neither
    stmt = head.split(":=")[0]
    return bool(G.PROOFY.search(head)) or bool(VALIDY.search(stmt))
# theorems the kept definitions need (printed values cite them, source copies name them): copied with their
# closure even when Valid-shaped (e.g. ExecSpec proof fields), since the definition cannot elaborate without
_far_mod = lambda t: bool(re.search(r"\.(Cycle|Arch|Chip|UserView|Release|Proof|Probe)\b", G.TH[t]["mod"]))
_req = [t for t in G.TH if G.TH[t]["a"] > 0 and t.rsplit(".", 1)[-1] in _srctoks and not _far_mod(t)
        and not G.PROOFY.search(G.slice_src(G.TH[t]["mod"], G.TH[t]["a"], min(G.TH[t]["b"], G.TH[t]["a"] + 3)))]
_req += [t for n in keep for t in cites[n]]
for n in keep:   # a source-copied definition's own-module theorems it names (frame proofs etc.), far or not
    if G.is_rec(D, n):
        tk = set(re.findall(r"[\w']+", G.slice_src(D[n]["mod"], D[n]["a"], D[n]["b"])))
        _req += [t for s in tk for t in _short_th.get(s, ()) if G.TH[t]["mod"] == D[n]["mod"]]
thm = set()
def _close(st, valid_ok):
    while st:
        x = st.pop()
        if x in thm or x not in G.TH or G.TH[x]["a"] == 0: continue
        if (_proofy(x) if not valid_ok else bool(G.PROOFY.search(G.slice_src(G.TH[x]["mod"], G.TH[x]["a"], min(G.TH[x]["b"], G.TH[x]["a"] + 3))))): continue
        thm.add(x); st += G.TH[x]["deps"]
_close(list(_req), True)
_n_req = len(thm)
# theorems the form data text names (spec fields): Valid-shaped ones are left to the family lemmas (D660)
_close([t for t in G.TH if G.TH[t]["a"] > 0 and _rel(t) in _toks], False)
print(f"theorems required by definitions: {_n_req}; total {len(thm)}", file=sys.stderr)
_def_by_short = collections.defaultdict(list)
for d in keep: _def_by_short[d.rsplit(".", 1)[-1]].append(d)
# simp-set names unresolved by the probe: resolve via the v10 source index (same file, else same directory)
_idx = G.src_index(); _known = {t.rsplit(".", 1)[-1] for t in G.TH} | {n.rsplit(".", 1)[-1] for n in D}
_queue = list(thm); _added = 0
while _queue:
    t = _queue.pop(); x = G.TH[t]
    for s in G.simp_names(G.slice_src(x["mod"], x["a"], x["b"])):
        if s in _known: continue
        cands = [c for c in _idx.get(s, []) if not re.search(r"\.(Cycle|Arch|Chip|UserView|Release|Proof|Probe|Summary)\b", c[0])]
        pick = [c for c in cands if c[0] == x["mod"]] or [c for c in cands if c[0].rsplit(".", 1)[0] == x["mod"].rsplit(".", 1)[0]] or (cands if len(cands) == 1 and "_" in s and len(s) > 6 else [])
        if not pick: continue
        mod, a, b = pick[0]
        if mod.startswith(G.BASE_MODS) and G.in_new_base(s): continue
        if G.PROOFY.search(G.slice_src(mod, a, min(b, a + 3))): continue
        _nss = re.findall(r"(?m)^namespace\s+(\S+)", "".join(G._lines(os.path.join(G.SRC, *mod.split(".")) + ".lean")[:a]))
        full = (_nss[-1] + "." if _nss else "") + s
        _tk = set(re.findall(r"[\w']+", G.slice_src(mod, a, b)))
        _dd = [d for s2 in _tk for d in _def_by_short.get(s2, ())
               if D[d]["mod"] == mod or full.startswith(d.rsplit(".", 1)[0] + ".") or len(_def_by_short[s2]) == 1]
        G.TH[full] = dict(mod=mod, a=a, b=b, deps=_dd); thm.add(full); _known.add(s); _queue.append(full); _added += 1
print(f"simp-set lemmas resolved from source: {_added}", file=sys.stderr)
for t in thm:
    deps[t] = [d for d in G.TH[t]["deps"] if (d in keep or d in G.INDN or d in thm) and d != t]
for n in keep: deps[n] = deps[n] + [t for t in cites[n] if t in thm]
# Prop-structure field theorems are emitted as their whole structure: give each the union of its siblings' deps
def _is_field_thm(t):
    x = G.TH[t]; return not re.match(r"\s*(?:/--(?:(?!-/).|\n)*-/\s*)?(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma)\b", G.slice_src(x["mod"], x["a"], x["b"]))
_ft = {t for t in thm if _is_field_thm(t)}
_sib = collections.defaultdict(set)
for t in _ft: _sib[t.rsplit(".", 1)[0]].update(deps[t])
for t in _ft: deps[t] = sorted((set(deps[t]) | _sib[t.rsplit(".", 1)[0]]) - {t})
_def_by_short = collections.defaultdict(list)
for d in keep: _def_by_short[d.rsplit(".", 1)[-1]].append(d)
_thm_by_short = collections.defaultdict(list)
for t in thm: _thm_by_short[t.rsplit(".", 1)[-1]].append(t)
# source-copied definitions cite the names their source text uses: add the D/thm names it mentions
def _opened(n):
    if n in _opened_cache: return _opened_cache[n]
    x = D[n] if n in D else G.TH[n] if n in G.TH else G.IND[n]
    _opened_cache[n] = r = {o.split(".")[-1] for o in G.opens_for(x["mod"], x["a"])} if x["a"] > 0 else set()
    return r
def _opened_unused(n):
    x = D[n] if n in D else G.TH[n]
    return {o.split(".")[-1] for o in G.opens_for(x["mod"], x["a"])} if x["a"] > 0 else set()
_ind_by_short0 = collections.defaultdict(list)
for _n in G.INDN: _ind_by_short0[G.pub(_n).rsplit(".", 1)[-1]].append(_n)
def _best_thm(n, tok):
    """The copied theorem a token in n's source names, if Lean would resolve it from n."""
    s = tok.rsplit(".", 1)[-1]
    if tok == G.pub(n).rsplit(".", 1)[-1]: return None
    cs = [t for t in _thm_by_short.get(s, ()) if t != n]
    if "." in tok: cs = [t for t in cs if G.pub(t).endswith("." + tok)] or cs
    if len(cs) == 1 and "." in tok and G.pub(cs[0]).endswith("." + tok): return cs[0]
    if "." in tok:   # `Compare.program_reads` from Forms.Branch.CBNZ: relative to an enclosing namespace
        parts = G.pub(n).split(".")[:-1]
        for j in range(len(parts), 0, -1):
            hit = [t for t in cs if G.pub(t) == ".".join(parts[:j]) + "." + tok]
            if hit: return hit[0]
    op = _opened(n)
    good = [t for t in cs if G.pub(n).startswith(G.pub(t).rsplit(".", 1)[0] + ".")
            or G.pub(t).rsplit(".", 1)[0].split(".")[-1] in op]
    return max(good, key=lambda t: _lcp(G.pub(t), G.pub(n))) if good else None
def _visible_ind(n, s):
    """The inductive a bare token s in n's source names, if one is visible from n (Lean-like)."""
    if s == G.pub(n).rsplit(".", 1)[-1]: return None
    cs = [c for c in _ind_by_short0.get(s, ()) if c != n]
    if not cs: return None
    op = _opened(n)
    good = [c for c in cs if n.startswith(c.rsplit(".", 1)[0] + ".") or c.rsplit(".", 1)[0].split(".")[-1] in op]
    return max(good, key=lambda c: _lcp(c, n)) if good else None
def _sel_open_deps(n):
    """Names a selective `open X (a b)` before n lists: n depends on them (they must be declared first)."""
    x = D[n] if n in D else G.TH[n]
    if x["a"] <= 0: return set()
    out = set()
    for o in G._opens_for(x["mod"], x["a"]):
        m = re.match(r"^([\w.]+) \(([^)]*)\)$", o)
        if not m: continue
        for nm in m.group(2).split():
            full = f"IsaWitness.Std.{m.group(1)}.{nm}"
            if full != n and (full in keep or full in thm): out.add(full)
    return out
def _lcp(a, b):
    k = 0
    for x, y in zip(a.split("."), b.split(".")):
        if x != y: break
        k += 1
    return k
def _best_def(n, tok):
    """The definition a bare/dotted token in n's source most plausibly names (Lean-like resolution)."""
    s = tok.rsplit(".", 1)[-1]
    if tok == G.pub(n).rsplit(".", 1)[-1]: return None   # its own name (the declaration header)
    cs = [d for d in _def_by_short.get(s, ()) if d != n]
    if tok.count("."):   # dotted: the candidate must end with the written suffix
        cs = [d for d in cs if d.endswith("." + tok)] or cs
    if not cs: return None
    dotted = tok.count(".") and all(d.endswith("." + tok) for d in cs)
    if len(cs) == 1 and dotted: return cs[0]
    op = _opened(n)
    good = [d for d in cs if n.startswith(d.rsplit(".", 1)[0] + ".") or d.rsplit(".", 1)[0].split(".")[-1] in op]
    if not good: return None   # several candidates, none visible from n: not a reference Lean would resolve
    vi = _visible_ind(n, s) if s != G.pub(n).rsplit(".", 1)[-1] else None
    if vi and _lcp(vi, n) > max(_lcp(d, n) for d in good): return None   # a nearer inductive shadows it
    return max(good, key=lambda d: _lcp(d, n))
_opened_cache = {}
def _src_of(n):
    x = D[n] if n in D else G.TH[n]; return G.slice_src(x["mod"], x["a"], x["b"])
for n in list(keep) + list(thm):
    if (n in D and G.is_rec(D, n)) or (n in thm and n not in D):
        txt = _src_of(n)
        toks = set(re.findall(r"[\w.'«»]+", txt))
        # field names being set (`{ s with f := ..`, `f := ..` lines, `where` fields) are not references
        _fl = re.findall(r"(?m)^[ \t]+([a-z_][\w']*)(?:[ \t]+[\w'_]+)*[ \t]*:=", txt) \
              + re.findall(r"(?:\bwith|,|\{)\s*([a-z_][\w']*)\s*:=", txt)
        _fc = collections.Counter(_fl)
        toks -= {f for f, c in _fc.items()   # only names that occur solely as fields being set
                 if len(re.findall(rf"(?<![\w.']){re.escape(f)}(?![\w'])", txt)) <= c}
        if n in _ft:   # a field of a copied structure: the other field names are its own, not references
            toks -= {x.rsplit(".", 1)[-1] for x in _ft if x.rsplit(".", 1)[0] == n.rsplit(".", 1)[0]}
        deps[n] = sorted(set(deps[n]) | {t for s in toks for t in [_best_thm(n, s)] if t}
                         | {d for s in toks for d in [_best_def(n, s)] if d}
                         | {c for s in toks for c in [_visible_ind(n, s)] if c}
                         | _sel_open_deps(n))
print(f"theorems copied {len(thm)}", file=sys.stderr)
G.OPENED.clear()
def _reaches(a, b, seen=None):
    """True if a (transitively, via deps already computed) depends on b: adding b -> a would be a cycle."""
    st, seen = [a], set()
    while st:
        x = st.pop()
        if x == b: return True
        if x in seen: continue
        seen.add(x); st.extend(deps.get(x, ()))
    return False
_ind_by_short = collections.defaultdict(list)
for n in G.INDN: _ind_by_short[G.pub(n).rsplit(".", 1)[-1]].append(n)
for n in G.INDN:
    deps[n] = [d for d in G.IND[n]["deps"] if (d in keep or d in G.INDN) and d != n]
    x = G.IND[n]; toks = set(re.findall(r"[\w']+", G.slice_src(x["mod"], x["a"], x["b"])))
    for s in toks:   # names in the copied source (types of fields/ctors) the probe's deps may miss
        if s == G.pub(n).rsplit(".", 1)[-1]: continue   # its own name
        c = _visible_ind(n, s)
        if c and not _reaches(c, n): deps[n].append(c)
        d = _best_def(n, s)
        if d and d in keep and not _reaches(d, n): deps[n].append(d)
roots = {}
for s, _ in S:
    f = s.rsplit(".", 1)[0]
    roots[f] = [x for x in (s, f + ".effects") if x in D]
# copied custom tactics (simd_reads, sys_mem) name definitions in their quotations: every theorem or
# source copy that uses one depends on those names (resolved in the tactic's own namespace)
def _tac_deps(tac):
    mod, head = G.TACTIC_SRC[tac]
    src = G._lines(os.path.join(G.SRC, *mod.split(".")) + ".lean")
    a = next(i for i, l in enumerate(src) if l.startswith(head)); b = a + 1
    while b < len(src) and src[b].strip(): b += 1
    nss = [m.group(1) for l in src[:a] for m in [re.match(r"^namespace\s+(\S+)", l)] if m]
    ns = nss[-1] if nss else "IsaWitness.Std"
    out = set()
    for s in set(re.findall(r"[\w']+", "".join(src[a:b]))):
        cs = list(_def_by_short.get(s, [])) + list(_thm_by_short.get(s, []))
        good = [c for c in cs if G.pub(c).rsplit(".", 1)[0] == ns] or (list(cs) if len(cs) == 1 else [])
        out.update(good[:1])
    return out
_TACD = {tac: _tac_deps(tac) for tac in G.TACTIC_SRC}
for n in list(deps):
    x = D.get(n) or G.TH.get(n)
    if not x or x["a"] <= 0 or not (n in thm or G.is_rec(D, n)): continue
    txt = G.slice_src(x["mod"], x["a"], x["b"])
    for tac, ds in _TACD.items():
        if re.search(rf"\b{tac}\b", txt): deps[n] = list(dict.fromkeys(list(deps[n]) + [d for d in ds if d != n]))
# an instance is used implicitly: every declaration that depends on its subject type depends on it
for inst in [n for n in keep if D[n].get("src") and ".inst_L" in n]:
    head = G.slice_src(D[inst]["mod"], D[inst]["a"], D[inst]["b"]).split("where")[0].split(":=")[0]
    subj = {d for s in set(re.findall(r"[\w']+", head)) for d in [_best_def(inst, s) or _visible_ind(inst, s)] if d}
    for n in list(deps):
        if n != inst and subj & set(deps[n]) and not _reaches(inst, n): deps[n] = list(deps[n]) + [inst]
users = collections.defaultdict(set)
for t in thm: users[t]  # placeholder: theorems inherit users via the walk below
for form, rs in roots.items():
    stack, seen = [d for r in rs for d in D[r]["deps"]], set()
    while stack:
        x = stack.pop()
        if x in seen: continue
        seen.add(x); users[x].add(fam(form))
        stack.extend(deps.get(x, []))
home = {}
for n in list(keep) + list(G.INDN) + list(thm):
    us = users.get(n) or ({fam(n)} if fam(n) else set())
    home[n] = next(iter(us)) if len(us) == 1 else "Common"
# a Common declaration's dependencies are Common too (keeps imports family -> Common only, no cycles)
changed = True
while changed:
    changed = False
    for n, h in list(home.items()):
        if h != "Common": continue
        for d in deps.get(n, []):
            if d in home and home[d] != "Common": home[d] = "Common"; changed = True
# dependency depth for ordering/layering
# break remaining cycles: inside a strongly connected component keep only edges the probe itself reported
def _probe_deps(n):
    x = D.get(n) or G.TH.get(n) or G.IND.get(n) or {}
    return set(x.get("deps", ()))
def _sccs():
    sys.setrecursionlimit(100000)
    idx, low, on, st, out, c = {}, {}, set(), [], [], [0]
    def sc(v):
        idx[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
        for w in deps.get(v, ()):
            if w not in home: continue
            if w not in idx: sc(w); low[v] = min(low[v], low[w])
            elif w in on: low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            comp = []
            while True:
                w = st.pop(); on.discard(w); comp.append(w)
                if w == v: break
            if len(comp) > 1: out.append(set(comp))
    for v in sorted(home):
        if v not in idx: sc(v)
    return out
def _find_cycle(comp):
    """One cycle inside comp, as a list of edges (u, v)."""
    start = min(comp); path, pos, seen = [start], {start: 0}, set()
    it = {start: iter([d for d in deps.get(start, ()) if d in comp])}
    while path:
        u = path[-1]; nxt = next(it[u], None)
        if nxt is None: seen.add(path.pop()); pos.pop(u, None); continue
        if nxt in pos: cyc = path[pos[nxt]:] + [nxt]; return list(zip(cyc, cyc[1:]))
        if nxt in seen: continue
        pos[nxt] = len(path); path.append(nxt); it[nxt] = iter([d for d in deps.get(nxt, ()) if d in comp])
    return []
_cs = None
_dropped = []
for _round in range(20000):
    _cs = _sccs() if _round % 50 == 0 or not _cs else _cs
    if not _cs: break
    comp = _cs[0]; cyc = _find_cycle(comp)
    if not cyc: _cs = _sccs(); continue
    guess = [(u, v) for u, v in cyc if v not in _probe_deps(u)]
    u, v = (guess or cyc)[-1]   # drop one guessed (token-resolved) edge of the cycle; probe edges only if none
    deps[u] = [d for d in deps[u] if d != v]; _dropped.append((u, v, bool(guess)))
    if not _find_cycle(comp): _cs = _sccs()
print(f"cycle edges dropped: {len(_dropped)} (probe edges among them: {sum(1 for x in _dropped if not x[2])})", file=sys.stderr)
_left = _sccs()
print(f"dependency cycles left: {len(_left)} {[sorted(c)[:2] for c in _left][:5]}", file=sys.stderr)
depth = {}
def dep_of(n, st=()):
    if n in depth: return depth[n]
    if n in st: return 0
    ds = [dep_of(d, st + (n,)) for d in deps.get(n, []) if d in home]
    depth[n] = 1 + max(ds, default=0); return depth[n]
for n in sorted(home): dep_of(n)
if os.environ.get("DBG"):
    for q in os.environ["DBG"].split(","):
        x = q
        while x:
            print("DBG", depth.get(x), x, file=sys.stderr)
            nx = [d for d in deps.get(x, []) if d in home]
            x = max(nx, key=lambda d: depth.get(d, 0)) if nx else None
            if x and depth.get(x, 0) == 0: print("DBG cycle?", x, file=sys.stderr); break
groups = collections.defaultdict(list)
for n, h in home.items(): groups[h].append(n)
modules = {}   # module name -> list of decls
for h, ns in groups.items():
    ns.sort(key=lambda n: (depth[n], n))
    base = "IsaWitness.Forms.Common.Data" if h == "Common" else f"IsaWitness.Forms.{h}.Data"
    chunk, k, lines = [], 0, 0
    for n in ns:
        L = G.est_lines(D, I, n)
        if chunk and lines + L > MAXL:
            modules[f"{base}{k}"] = chunk; chunk, lines, k = [], 0, k + 1
        chunk.append(n); lines += L
    if chunk: modules[f"{base}{k}" if k else base] = chunk
where = {n: m for m, ns in modules.items() for n in ns}
# C9: declarations whose source uses npow_eq_spec take `[SailRealPow.Facts]`; so must everything that uses them
_srp = {n for n in where if (n in D and G.is_rec(D, n) or n in thm)
        and re.search(r"(?<![\w.'])(?:Sail\.SailReal\.|Model\.SailReal\.)?npow_eq_spec\b", _src_of(n))}
_rev = collections.defaultdict(set)
for n in where:
    for d in deps.get(n, ()): _rev[d].add(n)
_st = list(_srp)
while _st:
    x = _st.pop()
    for u in _rev.get(x, ()):
        if u not in _srp: _srp.add(u); _st.append(u)
G.NEEDS_SRP = _srp
print(f"declarations taking SailRealPow.Facts: {len(_srp)}", file=sys.stderr)
G.LOCAL_FULL.update(G.pub(t)[len("IsaWitness.Std."):] for t in thm if t.startswith("IsaWitness.Std."))
G.EMITTED.update(G.pub(n)[len("IsaWitness.Std."):] for n in where if n.startswith("IsaWitness.Std."))
G._OPENS_CACHE.clear(); G._NSES = None; G.OPENED.clear(); G._NSIDX = None
BASE_TYPES = {"Prog", "Loc", "Footprint", "Case", "Atom", "Call", "Exc", "Undef", "Form", "State"}
for n in where:
    r = G.pub(n)[len("IsaWitness.Std."):] if n.startswith("IsaWitness.Std.") else ""
    if r.count(".") == 1 and r.split(".")[0] in BASE_TYPES: G.BASE_METHODS.add(tuple(r.split(".")))
# per-form data defs: their own shards per family (Forms.<A>.Table<k>), importing every Data shard they cite
FORMMOD = {}
_by_rel = {G.pub(n)[len("IsaWitness.Std."):]: mm for n, mm in where.items() if G.pub(n).startswith("IsaWitness.Std.")}
byfam = collections.defaultdict(list)
for s_, a in S:
    if fam(s_) and s_.rsplit(".", 1)[0] in F: byfam[fam(s_)].append((s_, a))
tables = {}
for f, fs in byfam.items():
    per = max(1, MAXL // 16)
    for k in range(0, len(fs), per):
        tables[f"IsaWitness.Forms.{f}.Table{k // per}"] = fs[k:k + per]
summary = []
for m, fs in tables.items():
    cited = set()
    for s_, a in fs:
        form = s_.rsplit(".", 1)[0]
        for r in (s_, form + ".effects"):
            if r in D: cited.update(D[r]["deps"])
    imps = sorted({where[d] for d in cited if d in where})
    text = G.emit(D, I, F, [], fs, m, imps)
    _need = {_by_rel[t] for t in set(re.findall(r"[\w.'«»]+", text)) if t in _by_rel} - set(imps) - {m}
    if _need:   # names the emitted table text uses that the probe deps missed (e.g. reduced spec fields)
        imps = sorted(set(imps) | _need); text = G.emit(D, I, F, [], fs, m, imps)
    p = os.path.join(wt, *m.split(".")) + ".lean"
    os.makedirs(os.path.dirname(p), exist_ok=True); open(p, "w").write(text)
    summary.append((m, 0, len(fs), text.count("\n") + 1, len(imps)))
for m, ns in sorted(modules.items(), key=lambda kv: (not kv[0].startswith("IsaWitness.Forms.Common"), kv[0])):
    def _ord(x):   # (group, shard index): a shard imports only earlier shards of its own group
        g = x.rstrip("0123456789"); k = x[len(g):]
        return g, int(k) if k else 0
    imps = sorted({where[d] for n in ns for d in deps.get(n, []) if d in where and where[d] != m
                   and not (_ord(where[d])[0] == _ord(m)[0] and _ord(where[d])[1] > _ord(m)[1])
                   and not (where[d].startswith("IsaWitness.Forms.Common") is False and m.startswith("IsaWitness.Forms.Common"))})
    forms = []
    text = G.emit(D, I, F, ns, forms, m, imps)
    p = os.path.join(wt, *m.split(".")) + ".lean"
    os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p, "w").write(text)
    summary.append((m, len(ns), len(forms), text.count("\n") + 1, len(imps)))
for r in sorted(summary): print("\t".join(map(str, r)))
print(f"modules {len(modules)} decls {len(where)} lines {sum(r[3] for r in summary)}", file=sys.stderr)
