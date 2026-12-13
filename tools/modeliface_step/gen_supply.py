#!/usr/bin/env python3
"""D782 supply: names Step cites from v10 modules whose [F] replacement (importmap) lacks them. For each such v10
module M: the missing declarations plus their same-module closure, verbatim (cut_decls.cut), minus those the [F]
replacement already declares, become IsaWitness.ModelIface.Step.Supply.<M tail>, imported wherever M was
(importmap-supply.tsv). Visibility only changes (private targets are promoted); statements and proofs are v10's.
Usage: gen_supply.py --v10 DIR --names TSV(name, v10_module) [--repo .] [--rewrite DIR]"""
import argparse, os, re, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_step_port as G, cut_decls as C

NS = re.compile(r"^namespace\s+(\S+)"); END = re.compile(r"^end(?:\s+(\S+))?\s*$")

def full_names(text):
    """Fully qualified declared names (namespace stack tracked; `private`/`protected` ignored)."""
    st, out = [], set()
    for l in text.split("\n"):
        m = NS.match(l)
        if m: st.append(m.group(1)); continue
        m = END.match(l)
        if m and st and (m.group(1) is None or m.group(1) == st[-1]): st.pop(); continue
        sf = re.match(r"^shim_fact\s+(\S+)", l)            # Step.Shims: the v10 name of a ModelFacts field
        if sf: out.add(sf.group(1)); continue
        d = C.DECL.match(l)
        if d:
            n = d.group(3)
            if n.startswith("_root_."): out.add(n[7:])
            else: out.add(".".join(st + [n]))
    return out

_RW = {}
def declared_closure(rw, mods):
    """Full names declared in the rewrite modules `mods` and everything they import (transitively)."""
    seen, todo, out = set(), list(mods), set()
    while todo:
        m = todo.pop()
        if m in seen: continue
        seen.add(m)
        p = G.mod_path(rw, m)
        if not os.path.exists(p): p = G.mod_path(os.path.join(rw, "model"), m)     # the model sub-package
        if not os.path.exists(p): continue
        if m not in _RW:
            t = open(p).read()
            _RW[m] = (full_names(t), [x.group(4) for l in t.split("\n") for x in [G.IMPORT.match(l)] if x])
        out |= _RW[m][0]; todo += _RW[m][1]
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default="."); ap.add_argument("--v10", required=True)
    ap.add_argument("--names", required=True); ap.add_argument("--rewrite", default=os.path.expanduser("~/fleet/rw/IsaWitness-rewrite"))
    a = ap.parse_args()
    cfg = os.path.join(a.repo, "tools/modeliface_step")
    pm = G.tsv(os.path.join(a.repo, "IsaWitness/ModelIface/Step/PORTMAP.tsv"))
    step_of = {r[0]: r[1] for r in pm if r[1] != "-"}
    imap = {}
    for f in sorted(x for x in os.listdir(cfg) if x.startswith("importmap") and x.endswith(".tsv")):   # incl. last run's supply rows: supplies import each other
        for r in G.tsv(os.path.join(cfg, f)):
            got = [] if r[1].strip() == "-" else [x.strip() for x in r[1].split(",") if x.strip()]
            imap[r[0]] = imap.get(r[0], []) + [x for x in got if x not in imap.get(r[0], [])]
    want = collections.defaultdict(set)
    for r in G.tsv(a.names):
        if r[1] in imap and r[1] not in step_of: want[r[1]].add(r[0].split(".")[-1])
    rows = []
    for m, names in sorted(want.items()):
        src = open(G.mod_path(a.v10, m)).read()
        probe_imp = G.port_module(C.cut(src, sorted(n for n in names if n in declared_in_text(src) or True and False) or [], closure=False)[0]
                                  if False else "\n".join(l for l in src.split("\n") if l.strip() == "module" or G.IMPORT.match(l)),
                                  step_of, imap, {}, "x")
        imps = [x.group(4) for l in probe_imp.split("\n") for x in [G.IMPORT.match(l)] if x] + imap[m] + [G.SHIMS]
        imap_m = [t for t in imap[m] if not t.startswith("IsaWitness.ModelIface.Step.Supply.")]
        have = declared_closure(a.repo, imps)      # repo = rewrite merged + Step ports: everything the supply sees
        syn = {n for n in names if re.search(r'^(?:(?:local|scoped)\s+)?(?:macro|syntax)\s+"%s"' % re.escape(n), src, re.M)}
        dn = sorted(names - syn)
        if dn:
            txt = C.cut(src, dn, closure=True)[0]
        else:                                    # syntax only: header + the macro blocks
            txt = C.cut(src, [], closure=True)[0] if False else "\n".join(
                l for l in src.split("\n") if l.strip() == "module" or G.IMPORT.match(l) or l.startswith(("open ", "namespace ")))
        for n in sorted(syn):                    # tactic macros are not constants: copy the command verbatim
            ls = src.split("\n")
            i = next(k for k, l in enumerate(ls) if re.match(r'^(?:(?:local|scoped)\s+)?(?:macro|syntax)\s+"%s"' % re.escape(n), l))
            j = i + 1
            while j < len(ls) and (ls[j][:1] in (" ", "\t") or not ls[j].strip()) and ls[j].strip(): j += 1
            txt += "\n\n" + "\n".join(ls[i:j]).replace("scoped macro", "macro").replace("local macro", "macro")
        fn = full_names(txt); dupf = fn & have
        dup = {n.split(".")[-1] for n in dupf} - {n.split(".")[-1] for n in fn - dupf}   # short names, unambiguous
        if dup:
            txt = C.remove_decls(txt, sorted(dup))
            txt = txt[0] if isinstance(txt, tuple) else txt
        if not declared_in_text(txt) and not syn: continue
        tail = m.split("IsaWitness.Std.", 1)[1]
        me = "IsaWitness.ModelIface.Step.Supply." + tail
        unmapped = {}
        imap_self = {k: [t for t in v if t != me] for k, v in imap.items()}
        out = G.port_module(txt, step_of, imap_self, unmapped, me)
        out = "\n".join(l for l in out.split("\n"))
        k = max(i for i, l in enumerate(out.split("\n")) if G.IMPORT.match(l))
        ls = out.split("\n"); ls[k + 1:k + 1] = [f"public import {t}" for t in imap[m] if t != me]
        body = "\n".join(ls); mac = ""
        if syn:
            k2 = body.find("\nmacro ")
            body, mac = body[:k2], body[k2:]
            mac = "\n".join(l if len(l) <= 100 else l.replace(" | ", "\n  | ") for l in mac.split("\n"))
        out = G.wrap_deep(G.wrap_lists(G.wrap_app(G.wrap_long(G.wrap_proofs(body))))) + mac
        G.write(G.mod_path(a.repo, me), out + ("" if out.endswith("\n") else "\n"), False)
        rows.append((m, me)); print(me, sorted(declared_in_text(txt) | syn), file=sys.stderr)
    with open(os.path.join(cfg, "importmap-supply.tsv"), "w") as f:
        f.write("v10_module\treplacement (D782 supply, gen_supply.py)\n")
        for m, me in rows: f.write(f"{m}\t{me}\n")
    print(len(rows), "supply modules")

def declared_in_text(t):
    return {m.group(3).split(".")[-1] for l in t.split("\n") for m in [C.DECL.match(l)] if m}

if __name__ == "__main__":
    main()
