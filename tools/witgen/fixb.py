"""C17 fix B (boss, rule 4: no gate change): hypothesis-free public forms of the generated
fixture lemmas. A post-pass over one generated family (state, Sys, Start, Arm, W):

* in the defining module the lemma becomes `private`; for `subtype`/`forall` kinds a public
  closed form `NAME_F (p : {q : T // P q}) : BODY[q]` follows it, with
  `NAME_F_nonempty : Nonempty {q : T // P q}` (the precondition is satisfiable: non-vacuity is
  stated, not assumed);
* every other module of the family that names the lemma gets a private shim with the original
  name and signature, `:= NAME_F ⟨…⟩`, so the copied hand texts and templates are unchanged.

C17 then sees only closed public statements. The Prop binders move into subtype preconditions
whose non-emptiness is proved in the defining module.

usage: fixb.py <dir with the family's .lean files> <state name> <arm name> <W .lean path>
"""
import re, sys

# name, defining module ("" state, "Sys", "Start", "Arm"), mode, non-emptiness proof
# (@S@ = the state namespace; the subtype is `{q : T // P}` for one variable, else
# `{q : T1 × T2 // P}`).
KINDS = [
    ("readByte", "", "subtype", "⟨⟨0x48, by decide⟩⟩"),
    ("cfgAt_low", "", "subtype", "⟨⟨0x48, by decide⟩⟩"),
    ("backed", "", "subtype", "⟨⟨0, .inl (by decide)⟩⟩"),
    ("byteC_tables", "", "subtype", "⟨⟨0, by decide⟩⟩"),
    ("layout", "Sys", "subtype",
     "by obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (total 0#64); exact ⟨⟨(0#64, c), hc⟩⟩"),
    ("normalLeaf", "Start", "subtype", "⟨⟨0x48, by decide⟩⟩"),
    ("readsBacked", "Start", "private", None),
    ("hnuW", "Arm", "subtype",
     "by obtain ⟨c, acc, ha, hIn, -⟩ := @S@.cfg0; exact ⟨⟨(c, acc), hIn.cfg, ha⟩⟩"),
    ("hnuWa", "Arm", "subtype",
     "by obtain ⟨c, acc, ha, hIn, -⟩ := @S@.cfg0; exact ⟨⟨(c, acc), hIn.cfg, ha⟩⟩"),
    ("hnuWd", "Arm", "subtype",
     "by obtain ⟨c, acc, ha, hIn, -⟩ := @S@.cfg0; exact ⟨⟨(c, acc), hIn.cfg, ha⟩⟩"),
    ("writableW", "Arm", "forall", "⟨⟨0, by decide⟩⟩"),
    ("writableWa", "Arm", "forall", "⟨⟨0, by decide⟩⟩"),
    ("writableWd", "Arm", "forall", "⟨⟨0, by decide⟩⟩"),
    ("reachSp", "Arm", "private", None),
]
NS = "IsaWitness.Release.Export."


def top_split(s, ch):
    """Index of the first `ch` in `s` outside brackets."""
    depth = 0
    for j, c in enumerate(s):
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif c == ch and depth == 0:
            return j
    return -1


def binders(s):
    """[(open, name, type)] of a binder string `(a : T) {b : U} ...`."""
    out, j = [], 0
    while j < len(s):
        if s[j] in "({":
            close = {"(": ")", "{": "}"}[s[j]]
            depth, k = 0, j
            while True:
                depth += s[k] in "({"
                depth -= s[k] in ")}"
                if depth == 0:
                    break
                k += 1
            inner = s[j + 1:k]
            c = top_split(inner, ":")
            for nm in inner[:c].split():
                out.append((s[j], nm, inner[c + 1:].strip()))
            j = k + 1
        else:
            assert s[j].isspace(), ("binder parse", s[j:j + 40])
            j += 1
    return out


def subst(text, names, repl):
    for n, r in zip(names, repl):
        text = re.sub(r"(?<![\w.])%s(?![\w'?!])" % re.escape(n), r, text)
    return text


def parse(t, name):
    """(start of `theorem name`, end of the statement before `:=`, binders, body)."""
    m = re.search(r"^theorem %s\b" % re.escape(name), t, re.M)
    if not m:
        return None
    rest = t[m.end():]
    k = rest.index(":=")
    hdr = rest[:k]
    c = top_split(hdr, ":")
    return m.start(), m.end() + k, binders(hdr[:c]), hdr[c + 1:].strip()


def c6(text):
    """C6 (emit.py's rule): break a line over 100 characters at its last top-level space before
    column 99, the rest indented 4 deeper."""
    out = []
    for l in text.split("\n"):
        while len(l) > 100:
            ind = len(l) - len(l.lstrip())
            cut, depth = -1, 0
            for j, ch in enumerate(l[:99]):
                depth += ch in "([{⟨"
                depth -= ch in ")]}⟩"
                if ch == " " and j > ind and depth <= 0 and l[j + 1:j + 2] != "+":
                    cut = j
            if cut < 0:
                cut = max((j for j in range(ind + 1, 99) if l[j] == " " and l[j + 1] != "+"),
                          default=-1)
            assert cut > ind, ("C6: no break", l)
            out.append(l[:cut])
            l = " " * (ind + 4) + l[cut + 1:]
        out.append(l)
    return "\n".join(out)


def opens(t):
    return "".join(l + "\n" for l in t.split("\n")
                   if l.startswith("open ") and not l.rstrip().endswith(" in"))


def apply(files, S, A):
    """files: module name -> text (the family's S, S+Sys, S+Start, A, and the W module)."""
    owner = {"": S, "Sys": S + "Sys", "Start": S + "Start", "Arm": A}
    shims = {}   # consumer module -> namespace -> [shim text]
    tail = {}    # defining module -> [closed forms], appended after every other declaration
    # gen_vstate's real-VA families (A7): `readByte` is Start's (by VA range), `backed` Sys's,
    # and the flat lemmas' preconditions are inhabited at the data window's `wit0`
    va = re.search(r"^theorem readByte\b", files.get(S + "Start", ""), re.M) is not None
    for name, where, mode, nonempty in KINDS:
        if va:
            where = {"readByte": "Start", "backed": "Sys", "cfgAt_low": "Start"}.get(name, where)
            if name in ("readByte", "normalLeaf", "cfgAt_low"):
                nonempty = "⟨⟨wit0, by decide⟩⟩"
        mod = S if name == "normalLeaf" and S + "Start" not in files else owner[where]
        t = files.get(mod)
        if t is None:
            continue
        p = parse(t, name)
        if p is None:
            continue
        start, stend, bs, body = p
        ns = S if where != "Arm" else A
        le = t.index("\n", start)
        line = c6("private " + t[start:le])
        t = t[:start] + line + t[le:]
        stend += len(line) - (le - start)
        start += len("private ")
        if mode == "private":
            files[mod] = t
            continue
        if mode == "forall":
            m = re.match(r"∀ (\w+) < (\S+),\s*", body, re.S)
            assert m and not bs, (name, body[:60])
            vs, hs, preds = [(m.group(1), "Nat")], ["_h"], [m.group(1) + " < " + m.group(2)]
            body2 = body[m.end():]
        else:
            vs = [(n, ty) for o, n, ty in bs if not n.startswith("h")]
            hs = [n for o, n, ty in bs if n.startswith("h")]
            preds = [ty for o, n, ty in bs if n.startswith("h")]
            body2 = body
            assert hs and len(vs) <= 2, (name, bs)
        vn = [v for v, _ in vs]
        if len(vs) == 1:
            T, qv, pv = vs[0][1], ["q"], ["p.1"]
        else:
            T = " × ".join(ty for _, ty in vs)
            qv, pv = ["q.1", "q.2"], ["p.1.1", "p.1.2"]
        pred = " ∧ ".join("(%s)" % subst(x, vn, qv) if len(preds) > 1 else subst(x, vn, qv)
                          for x in preds)
        sub = "{q : %s // %s}" % (T, pred)
        hp = ["p.2"] if len(hs) == 1 else ["p.2.%d" % (i + 1) for i in range(len(hs))]
        if mode == "forall":
            args = " ".join(pv + hp)
        else:
            amap = dict(zip(vn, pv)); amap.update(zip(hs, hp))
            args = " ".join(amap[n] for _, n, _ in bs)
        # `∀ x ∈ E, L = none` (a membership binder of its own) is stated as the equivalent
        # Boolean `E.all (fun x => L.isNone) = true`
        mall = (re.match(r"∀ (\w+) ∈\s+(.*),\s*(.*) = none$", body2, re.S)
                if mode == "subtype" else None)
        if mall:
            x, E, L = mall.group(1), mall.group(2).strip(), mall.group(3).strip()
            fbody = "(%s).all (fun %s => (%s).isNone) = true" % (subst(E, vn, pv), x, L)
            fproof = ("List.all_eq_true.mpr fun %s h => Option.isNone_iff_eq_none.mpr (@%s %s %s h)"
                      % (x, name, args, x))
        else:
            fbody, fproof = subst(body2, vn, pv), "@%s %s" % (name, args)
        fdecl = ("\n/-- Closed form of `%s` (C17, hypothesis-free); its precondition is "
                 "inhabited:\n`%s_F_nonempty`. -/\n"
                 "theorem %s_F (p : %s) :\n    %s :=\n  %s\n\n"
                 "theorem %s_F_nonempty : Nonempty %s :=\n  %s\n"
                 % (name, name, name, sub, fbody, fproof,
                    name, sub, nonempty.replace("@S@", S)))
        files[mod] = t
        tail.setdefault(mod, []).append(c6(fdecl.lstrip("\n")))
        # the shim: the original signature, by the closed form
        orig = t[start + len("theorem "):stend].rstrip()
        tup = vn[0] if len(vn) == 1 else "(%s)" % ", ".join(vn)
        hpr = hs[0] if len(hs) == 1 else "⟨%s⟩" % ", ".join(hs)
        if mode == "forall":
            proof = "fun %s %s => %s_F ⟨%s, %s⟩" % (vn[0], hs[0], name, vn[0], hs[0])
        elif mall:
            proof = ("fun %s h => Option.isNone_iff_eq_none.mp\n    (List.all_eq_true.mp "
                     "(%s_F ⟨%s, %s⟩) %s h)" % (x, name, tup, hpr, x))
        else:
            proof = "%s_F ⟨%s, %s⟩" % (name, tup, hpr)
        shim = c6("private theorem %s :=\n  %s\n" % (orig, proof))
        for cm, ct in files.items():
            if cm == mod:
                continue
            ct = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", ct, flags=re.S))  # code only
            q = r"(?<![\w.])(%s\.)?%s(?![\w'?!])" % (re.escape(ns), re.escape(name))
            if cm in (S, S + "Sys", S + "Start") and ns == S:
                hit = re.search(q, ct)
            else:
                hit = re.search(r"(?<![\w.])%s\.%s(?![\w'?!])" % (re.escape(ns),
                                                                   re.escape(name)), ct)
            if hit:
                shims.setdefault(cm, {}).setdefault(ns, []).append((shim, opens(t)))
    for mod, decls in tail.items():
        t = files[mod]
        i = t.rstrip("\n").rindex("\nend ") + 1
        files[mod] = (t[:i] + "section ClosedForms\n" + opens(t) + "\n" + "\n".join(decls)
                      + "\nend ClosedForms\n\n" + t[i:])
    for cm, byns in shims.items():
        t = files[cm]
        blk = ""
        for ns, items in byns.items():
            ops = "".join(dict.fromkeys(o for _, o in items))
            blk += ("namespace %s%s\n%s\n" % (NS, ns, ops) + "\n".join(s for s, _ in items)
                    + "\nend %s%s\n\n" % (NS, ns))
        i = re.search(r"^namespace ", t, re.M).start()
        files[cm] = t[:i] + blk + t[i:]
    for cm, t in files.items():
        for i, l in enumerate(t.split("\n"), 1):
            assert len(l) <= 100, ("C6", cm, i, len(l))
    return files


if __name__ == "__main__":
    d, S, A, W = sys.argv[1:5]
    import os
    paths = {S: os.path.join(d, S + ".lean"), S + "Sys": os.path.join(d, S + "Sys.lean"),
             S + "Start": os.path.join(d, S + "Start.lean"), A: os.path.join(d, A + ".lean"),
             "W": W}
    if not os.path.exists(paths[S + "Start"]):
        del paths[S + "Start"], paths[S + "Sys"]
    files = {k: open(v).read() for k, v in paths.items()}
    for k, v in apply(files, S, A).items():
        open(paths[k], "w").write(v)
