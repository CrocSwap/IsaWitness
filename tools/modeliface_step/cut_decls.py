#!/usr/bin/env python3
"""Cut declarations out of v10 modules into Step private modules (D696/D698 LeakFacts proofs; D706 Step.Interface.Ready). PORT SCRIPT (D713): output is ordinary source; retires after the land.

Input tools/modeliface_step/cut.tsv: v10_module, step_module, targets (comma-separated short decl names).
For each row: the target declarations plus every declaration of the same v10 module they reach (identifier
references, transitively), in source order, with all structural lines kept (module header, namespace/section/end,
open, variable, set_option, attribute). Proof text is verbatim. A target declared `private` is promoted (the
modifier dropped; statement unchanged) so Step.Export can cite it. Imports: as gen_step_port.py rewrites them
(this module is imported by it); an import of a Cycle module is an error (the cut must be Cycle-free).
Usage: cut_decls.py --v10 DIR [--repo .]
"""
import argparse, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_step_port as G

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?((?:(?:private|protected|noncomputable|public|meta|partial|unsafe)\s+)*)"
                  r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\s+([^\s:({\[]+)")
STRUCT = re.compile(r"^(namespace|section|end|open|variable|set_option|universe|attribute|noncomputable section|public section|@\[expose\] public section|export)\b")
# syntax-level commands are kept whole (a tactic macro is not a constant, so no usage graph sees it)
SYNTAX = re.compile(r"^(?:(?:local|scoped|private|public)\s+)*(syntax|macro|macro_rules|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix|declare_syntax_cat)\b")
TOK = re.compile(r"[^\W\d][\w'.!?]*")

def segments(lines):
    """[(kind, name, start, end, mods)]: 'decl' segments (with an attached doc comment / attribute lines above) and
    'struct' lines; plain comments and blank lines between declarations are dropped."""
    def is_attach(l):
        return l.startswith("/--") or (l.startswith("@[") and not DECL.match(l) and "section" not in l)
    segs, i, n = [], 0, len(lines)
    while i < n:
        l = lines[i]
        if is_attach(l) or DECL.match(l):
            start = i
            while i < n and not DECL.match(lines[i]):      # skip the attached doc comment / attributes
                i += 1
            if i == n: break
            m = DECL.match(lines[i])
            j = i + 1
            while j < n and not DECL.match(lines[j]) and not STRUCT.match(lines[j]) and not SYNTAX.match(lines[j]) \
                    and not is_attach(lines[j]):
                j += 1
            segs.append(("decl", m.group(3), start, j, m.group(1)))
            i = j
        elif SYNTAX.match(l):
            j = i + 1
            while j < n and (lines[j].startswith((" ", "\t")) or not lines[j].strip()) and not DECL.match(lines[j]):
                j += 1
            segs.append(("struct", None, i, j, ""))
            i = j
        elif STRUCT.match(l):
            segs.append(("struct", None, i, i + 1, ""))
            i += 1
        else:
            i += 1
    return segs

def cut(src, targets, closure=True):
    lines = src.split("\n")
    hdr_end, depth = 0, 0
    for k, l in enumerate(lines):                       # header: module + imports + leading comments
        in_c = depth > 0 or l.lstrip().startswith(("/-", "--"))
        depth += l.count("/-") - l.count("-/")
        if in_c or l.strip() == "module" or G.IMPORT.match(l) or not l.strip():
            hdr_end = k + 1
            continue
        break
    body = lines[hdr_end:]
    segs = segments(body)
    decls = {s[1].split(".")[-1]: s for s in segs if s[0] == "decl"}
    full = {s[1]: s for s in segs if s[0] == "decl"}
    def refs(s):
        txt = "\n".join(body[s[2]:s[3]])
        out = set()
        for t in TOK.findall(txt):
            for cand in (t, t.split(".")[-1]):
                if cand in full or cand in decls: out.add(cand)
        return out
    want, todo = set(), list(targets)
    for sg in segs:                       # declarations a kept macro/syntax command names (invisible to the graph)
        if closure and sg[0] == "struct" and SYNTAX.match(body[sg[2]]):
            todo += list(refs(sg))
    missing = [t for t in targets if t not in full and t not in decls]
    if missing: raise SystemExit(f"cut: targets not found: {missing}")
    while todo:
        t = todo.pop()
        s = full.get(t) or decls.get(t)
        if s is None or s[1] in want: continue
        want.add(s[1])
        if closure: todo += list(refs(s) - {s[1]})   # interface rows: exactly the targets (closure from Lean)
    out = lines[:hdr_end]
    def no_cycle_open(x):
        if not x.startswith("open "): return x
        toks = [t for t in x[5:].split() if not t.startswith("IsaWitness.Std.Cycle")]
        return ("open " + " ".join(toks)) if toks else ""
    for s in segs:
        if s[0] == "struct":
            out += [no_cycle_open(x) for x in body[s[2]:s[3]]]
        elif s[1] in want:
            seg = body[s[2]:s[3]]
            if s[1] in targets or s[1].split(".")[-1] in targets:
                seg = [re.sub(r"^(\s*(?:@\[[^\]]*\]\s*)?)private\s+", r"\1", x, count=1) if DECL.match(x) else x for x in seg]
            out += seg
    return "\n".join(out), sorted(want)

def remove_decls(src, names):
    """src with the named top-level declarations (and their attached doc comments) removed."""
    lines = src.split("\n")
    hdr_end, depth = 0, 0
    for k, l in enumerate(lines):
        in_c = depth > 0 or l.lstrip().startswith(("/-", "--"))
        depth += l.count("/-") - l.count("-/")
        if in_c or l.strip() == "module" or G.IMPORT.match(l) or not l.strip():
            hdr_end = k + 1
            continue
        break
    body = lines[hdr_end:]
    drop, gone = set(), []
    for sg in segments(body):
        if sg[0] == "decl" and (sg[1] in names or sg[1].split(".")[-1] in names):
            drop |= set(range(sg[2], sg[3])); gone.append(sg[1])
    missing = [n for n in names if n not in gone and not any(g.split(".")[-1] == n for g in gone)]
    if missing: raise SystemExit(f"remove_decls: not found: {missing}")
    return "\n".join(lines[:hdr_end] + [l for i, l in enumerate(body) if i not in drop]), gone

def add_import(src, mod, v10_form=False):
    """Add `public import mod` after the last import (mod is a Step module; v10_form: the text still has v10
    imports, so the Step name is marked to pass through port_module unchanged)."""
    lines = src.split("\n")
    last = max(i for i, l in enumerate(lines) if G.IMPORT.match(l))
    return "\n".join(lines[:last + 1] + [f"public import {mod}"] + lines[last + 1:])

def v10_imports(v10, m, public_only=False, memo={}):
    if (m, public_only) not in memo:
        p = G.mod_path(v10, m)
        pat = r"^public (?:meta )?import (?:all )?([\w.«»]+)" if public_only else r"^(?:public )?(?:meta )?import (?:all )?([\w.«»]+)"
        memo[(m, public_only)] = re.findall(pat, open(p).read(), re.M) if os.path.exists(p) else []
    return memo[(m, public_only)]

def closure(v10, roots):
    """What importing `roots` makes visible: the roots and, transitively, their PUBLIC imports (module system:
    a private import does not re-export)."""
    seen, todo = set(), list(roots)
    while todo:
        x = todo.pop()
        if x in seen: continue
        seen.add(x); todo += v10_imports(v10, x, public_only=True)
    return seen

def retarget_imports(txt, v10, drop, needs):
    """Drop imports of modules in `drop` (Cycle, the 22) and import directly every needed module the remaining
    imports no longer reach."""
    lines = txt.split("\n")
    kept_imports, out = [], []
    for l in lines:
        m = G.IMPORT.match(l)
        if m and (m.group(4) in drop or m.group(4).startswith("IsaWitness.Std.Cycle.")):
            continue
        if m: kept_imports.append(m.group(4))
        out.append(l)
    if needs is None:
        return "\n".join(out), []
    reach = closure(v10, kept_imports)
    add = [n for n in needs if n.startswith("IsaWitness.") and n not in reach]
    sub = {n: closure(v10, v10_imports(v10, n)) for n in add}        # minimal: drop what another addition reaches
    add = sorted(n for n in add if not any(n in sub[o] for o in add if o != n))
    last = max(i for i, l in enumerate(out) if G.IMPORT.match(l))
    return "\n".join(out[:last + 1] + [f"public import {n}" for n in add] + out[last + 1:]), add

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=".")
    ap.add_argument("--v10", required=True)
    ap.add_argument("--kept", help="append (v10_module, kept decl) rows here")
    ap.add_argument("--needs", help="tsv (v10_module, module a kept decl uses), from the v10 oleans (rf/CutMods.lean)")
    ap.add_argument("--v10check", help="write the cuts in v10 form under this dir instead (no import rewriting)")
    ap.add_argument("--iface-needs", help="closure tsv (v10_module, constant, kind) for interface modules (rf/DefClosure.lean)")
    ap.add_argument("--drop", help="file of v10 modules whose imports are dropped (the D695 22)")
    a = ap.parse_args()
    cfg = os.path.join(a.repo, "tools/modeliface_step")
    pm = G.tsv(os.path.join(a.repo, "IsaWitness/ModelIface/Step/PORTMAP.tsv"))
    step_of = {r[0]: r[1] for r in pm if r[1] != "-"}
    imap = {}
    for f in sorted(x for x in os.listdir(cfg) if x.startswith("importmap") and x.endswith(".tsv")):
        for r in G.tsv(os.path.join(cfg, f)):
            got = [] if r[1].strip() == "-" else [x.strip() for x in r[1].split(",") if x.strip()]
            imap[r[0]] = imap.get(r[0], []) + [x for x in got if x not in imap.get(r[0], [])]
    bad = 0
    iface_chunks = {}                  # step interface module -> [(v10 module, cut body)]
    rows = [(r, False) for r in G.tsv(os.path.join(cfg, "cut.tsv"))]
    ip = os.path.join(cfg, "interface.tsv")
    rows += [(r, True) for r in (G.tsv(ip) if os.path.exists(ip) else [])]
    for r, iface in rows:
        v10m, stepm, targets = r[0], r[1], [x.strip() for x in r[2].split(",") if x.strip()]
        txt, kept = cut(open(G.mod_path(a.v10, v10m)).read(), targets, closure=not iface)
        if iface:
            extra = sorted(set(kept) - set(targets))
            if extra:
                print(f"{v10m}: interface also takes same-module helpers {extra}", file=sys.stderr)
            iface_chunks.setdefault(stepm, []).append((v10m, txt))
            continue
        if a.kept:
            with open(a.kept, "a") as kf:
                kf.write("".join(f"{v10m}\t{k}\n" for k in kept))
        if a.needs:
            rows = [l for l in open(a.needs) if l.startswith(v10m + "\t")]
            needs = {l.split("\t")[1].strip() for l in rows if "#" not in l} if rows else None
            if needs is None:
                print(f"  {stepm}: no olean data (unbuilt in v10); imports kept, Cycle/22 ones dropped", file=sys.stderr)
            drop = set(open(a.drop).read().split()) if a.drop else set()
            txt, added = retarget_imports(txt, a.v10, drop, needs)
            print(f"  {stepm}: +{len(added)} direct imports", file=sys.stderr)
        if a.v10check:                     # the cut in v10 form (v10 imports minus Cycle/22), to check against v10 oleans
            q = os.path.join(a.v10check, *stepm.split(".")) + ".lean"
            os.makedirs(os.path.dirname(q), exist_ok=True)
            open(q, "w").write(txt + "\n")
            continue
        unmapped = {}
        txt = G.port_module(txt, step_of, imap, unmapped, v10m, facts=not iface)
        cyc = [t for t in unmapped if t.startswith("IsaWitness.Std.Cycle.")]
        print(f"{stepm}: {len(targets)} targets, {len(kept)} decls kept; unmapped imports {sorted(unmapped)}", file=sys.stderr)
        if unmapped:
            bad += 1
            continue
        p = G.mod_path(a.repo, stepm)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, "w").write(txt + ("\n" if not txt.endswith("\n") else ""))
    dop = os.path.join(cfg, "iface-drop-opens.txt")
    drop_opens = set(open(dop).read().split()) if os.path.exists(dop) else set()
    for stepm, chunks in iface_chunks.items():
        # one module for all chunks: imports = the closure modules (a.iface_needs: v10_module TAB constant ...)
        # that are not chunk sources, mapped to rewrite names; bodies concatenated in interface.tsv order
        srcs = {v for v, _ in chunks}
        need = sorted({l.split("\t")[0] for l in open(a.iface_needs) if l.strip() and not l.startswith("MISSING")} - srcs)
        imports, unm = [], []
        for n in need:
            root = n.split(".")[0]
            if root in ("Init", "Lean"): continue                      # prelude / not needed by defs
            if root in ("ArmFull", "Sail"):                            # the vendored model umbrella
                if "ArmFull" not in imports: imports.append("ArmFull")
                continue
            if root == "Std":
                if n not in imports: imports.append(n)
                continue
            if n in imap: imports += [x for x in imap[n] if x not in imports and ".Core.Tools." not in x]   # defs need no [T]
            else: unm.append(n)
        if unm:
            print(f"{stepm}: unmapped closure modules {unm}", file=sys.stderr); bad += 1; continue
        bodies = []
        for v, t in chunks:
            ls = t.split("\n")
            k, depth = 0, 0
            while k < len(ls):
                l = ls[k]
                in_c = depth > 0 or l.lstrip().startswith(("/-", "--"))
                depth += l.count("/-") - l.count("-/")
                if in_c or l.strip() == "module" or G.IMPORT.match(l) or not l.strip(): k += 1; continue
                break
            body = ls[k:]
            if drop_opens:                 # namespaces an [F] module cannot see (probe class unknown-namespace)
                def keep(x):
                    if not x.startswith("open "): return x
                    toks = [t for t in x[5:].split() if t not in drop_opens]
                    return ("open " + " ".join(toks)) if toks else ""
                body = [keep(x) for x in body]
            bodies.append(f"-- from v10 {v}\nsection\n" + "\n".join(body).rstrip() + "\nend\n")
        doc = ["/-! Generated by tools/modeliface_step/cut_decls.py (D706): Step [F] definitions that Forms",
               "private may import. Base + ModelIface vocabulary only, never Forms.Api. Do not edit. -/", ""]
        txt = "\n".join(["module", ""] + [f"public import {m}" for m in imports] + [""] + doc
                        + ["@[expose] public section", ""] + bodies) + "\n"
        p = G.mod_path(a.repo, stepm)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, "w").write(txt)
        print(f"{stepm}: {len(chunks)} chunks, {len(imports)} imports", file=sys.stderr)
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
