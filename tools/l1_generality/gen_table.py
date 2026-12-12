#!/usr/bin/env python3
"""L1 generality audit, row G1: one table of every L1 assumption.

Reads Lean and model sources only (no Lean build). Run from the repository root:

    python3 tools/l1_generality/gen_table.py                 # writes docs/l1-generality/
    python3 tools/l1_generality/gen_table.py --check         # fails if the committed table is stale

Rows come from three places.
  1. Premises: the fields of the root structures in ROOTS, followed into every Prop-valued structure, definition,
     inductive or atom list a field applies, until a leaf statement is reached.
  2. Scope exclusions: the same walk from the exclusion roots (LandScopeQ357S, WordFetch357S), one row per match
     arm or conjunct, plus every Bool/Prop word or encoding predicate a row mentions.
  3. IMPDEF answers: every entry of the model's ImpDefBool / ImpDefInt / ImpDefBits tables, and every stub
     function of 09-impdefs.sail (those rewritten by patch 003 are marked).
Each declaration is expanded once, so every field, conjunct, arm and table entry has exactly one row; the `via`
column lists the rows that refer to it. The judgement columns (breadth, excludes, widen_cost) are joined from
rules.tsv; a leaf row with no rule, or a rule matching no row, is an error.
"""
import argparse, collections, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC_DIR = "IsaWitness"
MODEL_FN = "model/ArmFull/Fn"
CENSUS = "IsaWitness/Std/Arch/Census/ImpDef.lean"
SAIL_IMPDEFS = "model/sources/inputs/sail-inputs/09-impdefs.sail"
PATCH_DIR = "model/sources/patches"
OUT_DIR = "docs/l1-generality"

# (category, fully qualified declaration). Exclusion roots come first so that a predicate shared with a premise
# is filed as an exclusion.
ROOTS = [
    ("exclusion", "IsaWitness.Std.Cycle.Proof.LandScopeQ357S"),
    ("exclusion", "IsaWitness.Std.Cycle.Proof.WordFetch357S"),
    ("premise:Chip", "IsaWitness.Std.Release.ChipPremises"),
    ("premise:OsMaintained", "IsaWitness.Std.Release.OsMaintainedPremises"),
    ("premise:Word", "IsaWitness.Std.Release.WordPremises357S"),
    ("premise:Run", "IsaWitness.Std.Release.RunPremises"),
    ("premise:CfgScope", "IsaWitness.Std.Cycle.Proof.CfgScope"),
]
# Fields that must each appear exactly once (the assignment's list); checked against a second field count.
ROOT_STRUCTS = ["ChipPremises", "OsMaintainedPremises", "WordPremises357S", "WordPremises", "RunPremises"]
# Exclusion predicates the assignment names; each must be a row.
NAMED_EXCLUSIONS = ["LandScopeQ357S", "PmxevReadQ", "ExtraImpQS0", "NotPmuTempxtEnc", "NotDbgTempxtEnc",
                    "NotGicTempxtEnc", "NotPmxevCntrEnc", "NotImpDefEnc"]
# Plumbing that is never an assumption by itself: not followed when a statement mentions it.
NO_FOLLOW = {"featureAt", "haveEL", "Answers", "runVal", "readWordLE", "classifyForm", "fullInventory",
             "ifetchAcc", "isMMIO", "pageBase", "memOf", "accessOf", "applyUpdate", "translate", "cfgAt",
             "mairByte", "debugCountLimit", "integer_subrange"}
# v10 changes AArch64_SysRegRead / AArch64_SysRegWrite (patch 012, MSR Xt restore) and with them the MSR / PMU paths.
V10_TEXT = re.compile(r"SysReg(?!128)|SysRW|SysOp|SysImp|ImpDefSys|SysTagZero|\.sys\b|[Tt]empxt|Pmxev|PMXEV|Pmu|PMU(?!LL)|"
                      r"\bPM(?:C|EV|X|OVS|INTEN|CNTEN|SWINC|SEL|ICNTR|USERENR)[A-Z0-9]*_EL[0-3]|PerfUser|NUM_PMU|"
                      r"enSpmAtom|tdccAtom|pmuSwAtom|\bMSR\b|\bMRS\b|ICC_|regFields357S|read357S|write357S|0xd5[13]00000")
V10_CALLER = re.compile(r"SysRegRead|SysRegWrite|PMU(?!LL)|PMEV|EventCounter|PMCR|PMOVS|PMINTEN|PMCNTEN|PMSWINC")

DECL_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:public|private|protected|noncomputable|partial|unsafe)\s+)*"
                     r"(structure|def|abbrev|inductive|class)\s+([A-Za-z_][\w.']*)")
OPEN, CLOSE = "([{⟨", ")]}⟩"
REF_RE = re.compile(r"\b(?:decisions?|D)[ -]?(\d{2,3}[a-z]?)(?:(?:\s*[,/]\s*|\s+and\s+)(?:D)?(\d{2,3}[a-z]?))*")


def die(msg):
    sys.exit("gen_table.py: " + msg)


def strip_comments(text):
    """Blank out comments, keeping every character offset and newline."""
    out, i, n, depth = list(text), 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth == 0 and text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = j + 1
        elif two == "/-":
            depth += 1; out[i] = out[i + 1] = " "; i += 2
        elif two == "-/" and depth:
            depth -= 1; out[i] = out[i + 1] = " "; i += 2
        elif depth:
            if text[i] != "\n":
                out[i] = " "
            i += 1
        elif two == "--":
            while i < n and text[i] != "\n":
                out[i] = " "; i += 1
        else:
            i += 1
    return "".join(out)


class Decl:
    __slots__ = ("kind", "name", "full", "ns", "path", "line", "text", "doc")


NAME_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:public|private|protected|noncomputable|partial|unsafe)\s+)*"
                     r"(?:structure|def|abbrev|inductive|class)\s+(?:[A-Za-z_][\w']*\.)*([A-Za-z_][\w']*)", re.M)


def index_names(root):
    """Last name component -> files that may declare it (cheap pass over the raw text)."""
    where = collections.defaultdict(set)
    for dirpath, _, files in os.walk(os.path.join(root, SRC_DIR)):
        for fn in files:
            if fn.endswith(".lean"):
                path = os.path.join(dirpath, fn)
                for name in set(NAME_RE.findall(open(path, encoding="utf-8").read())):
                    where[name].add(path)
    return where


def parse_file(root, path):
    """Every structure / def / abbrev / inductive of one file: name, namespace, line, text, doc comment."""
    decls = collections.defaultdict(list)
    if True:
        if True:
            raw = open(path, encoding="utf-8").read()
            lines = strip_comments(raw).split("\n")
            rawlines = raw.split("\n")
            ns, i = [], 0
            while i < len(lines):
                ln = lines[i]
                if ln.startswith("namespace "):
                    ns.append(ln.split()[1])
                elif ln.startswith("end ") and ns and ln.split()[1:] == [ns[-1]]:
                    ns.pop()
                m = DECL_RE.match(ln)
                if not m:
                    i += 1
                    continue
                j = i + 1
                while j < len(lines) and (not lines[j].strip() or lines[j][0] in " \t"):
                    j += 1
                d = Decl()
                d.kind, d.name, d.ns = m.group(1), m.group(2), ".".join(ns)
                d.full = (d.ns + "." if d.ns else "") + d.name
                d.path, d.line = os.path.relpath(path, root), i + 1
                d.text = "\n".join(lines[i:j]).rstrip()
                k = i - 1
                while k >= 0 and not rawlines[k].strip():
                    k -= 1
                doc = []
                if k >= 0 and rawlines[k].rstrip().endswith("-/"):
                    while k >= 0:
                        doc.append(rawlines[k])
                        if rawlines[k].lstrip().startswith("/-"):
                            break
                        k -= 1
                d.doc = " ".join(reversed(doc))
                decls[d.name.split(".")[-1]].append(d)
                i = j
    return decls


def depth_scan(s):
    """Yield (index, char) for characters at bracket depth 0."""
    depth = 0
    for i, ch in enumerate(s):
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        elif depth == 0:
            yield i, ch


def trim(s, a, b):
    while a < b and s[a].isspace():
        a += 1
    while b > a and s[b - 1].isspace():
        b -= 1
    return a, b


def unparen(s, a, b):
    """Strip outer parentheses that enclose the whole span."""
    while True:
        a, b = trim(s, a, b)
        if b - a < 2 or s[a] != "(" or s[b - 1] != ")":
            return a, b
        depth = 0
        for i in range(a, b):
            depth += s[i] in OPEN
            depth -= s[i] in CLOSE
            if depth == 0 and i < b - 1:
                return a, b
        a, b = a + 1, b - 1


BINDER = re.compile(r"(∀|∃|λ|fun\b|let\b|if\b|match\b)")


def split_conj(s, a, b):
    """Spans of the top-level conjuncts of s[a:b]; nested parenthesised conjunctions are flattened.
    A binder at the start of a conjunct scopes to the end, and a top-level implication, disjunction or
    equivalence makes the whole span one statement (they bind more loosely than a conjunction)."""
    a, b = unparen(s, a, b)
    cuts, start, loose = [], a, False
    for i, ch in depth_scan(s[a:b]):
        i += a
        if BINDER.match(s, trim(s, start, b)[0]) and trim(s, start, b)[0] <= i:
            break
        if ch in "→∨↔":
            loose = True
        elif ch == "∧":
            cuts.append((start, i))
            start = i + 1
    cuts.append((start, b))
    if loose or len(cuts) == 1:
        return [trim(s, a, b)]
    out = []
    for x, y in cuts:
        out.extend(split_conj(s, x, y))
    return out


def split_top(s, a, b, sep):
    out, start = [], a
    for i, ch in depth_scan(s[a:b]):
        if ch == sep:
            out.append(trim(s, start, a + i)); start = a + i + 1
    out.append(trim(s, start, b))
    return [x for x in out if x[0] < x[1]]


def one_line(s):
    return re.sub(r"\s+", " ", s).strip()


def refs_of(doc):
    found = []
    for m in re.finditer(r"\b(?:decisions?\s+|D)(\d{2,3}[a-z]?(?:(?:\s*[,/]\s*|\s+and\s+)D?\d{2,3}[a-z]?)*)", doc):
        for n in re.findall(r"\d{2,3}[a-z]?", m.group(1)):
            if "D" + n not in found:
                found.append("D" + n)
    return ",".join(found)


class Table:
    def __init__(self, root):
        self.root = root
        self.where = index_names(root)
        self.parsed, self.decls = set(), collections.defaultdict(list)
        self.base = None
        self.rows, self.by_name = [], {}
        self.expanded = {}            # Decl.full -> row-name prefix
        self.via = collections.defaultdict(list)
        self.checks, self.trivial_arms = [], []

    # ---- name resolution -------------------------------------------------------------------------------
    def named(self, last):
        for path in sorted(self.where.get(last, ())):
            if path not in self.parsed:
                self.parsed.add(path)
                for k, v in parse_file(self.root, path).items():
                    self.decls[k].extend(v)
        return self.decls.get(last, ())

    def resolve(self, ident, frm, soft=False):
        ident = ident.lstrip("@")
        cands = [d for d in self.named(ident.split(".")[-1])
                 if d.full == ident or d.full.endswith("." + ident)]
        if len(cands) <= 1:
            return cands[0] if cands else None
        parts = frm.ns.split(".")
        for k in range(len(parts), -1, -1):          # Lean's own rule: innermost enclosing namespace first
            hit = [d for d in cands if d.full == ".".join(parts[:k] + [ident])]
            if hit:
                return hit[0]
        def score(d):
            a, b, n = d.ns.split("."), frm.ns.split("."), 0
            while n < min(len(a), len(b)) and a[n] == b[n]:
                n += 1
            return n
        best = sorted(cands, key=score, reverse=True)
        if score(best[0]) == score(best[1]):
            if soft:
                return None
            die("ambiguous name %s in %s: %s" % (ident, frm.full, ", ".join(d.full for d in best)))
        return best[0]

    def result_type(self, d):
        head = re.split(r":=|\bwhere\b|\bextends\b|\n\s*\|", d.text, 1)[0]
        m = re.search(r"(?::|→)\s*([A-Za-z][\w. ]*?)\s*$", head)
        return m.group(1).strip() if m else ""

    def followable(self, d):
        if d is None or d.name.split(".")[-1] in NO_FOLLOW:
            return False
        return d.kind in ("structure", "inductive") and self.result_type(d) == "Prop" or \
            d.kind in ("def", "abbrev") and self.result_type(d) in ("Prop", "Bool", "Atom", "Ctx")

    # ---- rows -----------------------------------------------------------------------------------------
    def add(self, cat, kind, name, d, off, stmt, target=None):
        if name in self.by_name:
            die("duplicate row name " + name)
        line = d.line + d.text.count("\n", 0, off)
        row = dict(category=cat, kind=kind, name=name, loc="%s:%d" % (d.path, line), statement=one_line(stmt),
                   refs=refs_of(d.doc), target=target or "", _base=self.base)
        self.rows.append(row)
        self.by_name[name] = row
        return row

    def short(self, d):
        same = [x for x in self.named(d.name.split(".")[-1]) if x.full in self.expanded and x is not d]
        return d.full.replace("IsaWitness.Std.", "") if same else d.name.split(".")[-1]

    def statement(self, cat, name, d, a, b):
        """One statement s[a:b] of declaration d: a bundle row if it applies a followable declaration, else a leaf."""
        s = d.text
        a, b = unparen(s, a, b)
        text = s[a:b]
        tail_at = a
        for i, ch in depth_scan(text):
            if ch in ",→":
                tail_at = a + i + 1
        ta, tb = unparen(s, tail_at, b)
        tail = s[ta:tb]
        targets = []
        if not any(ch in "=≠<>≤≥∈∉∨∧↔¬+&|" for _, ch in depth_scan(tail)):
            toks = re.findall(r"(?<![\w.'])@?[A-Za-z_][\w.']*", "".join(ch for _, ch in depth_scan(tail)))
            for k, tok in enumerate(toks):
                if tok.endswith(".Holds"):
                    tok = tok[:-6]
                t = self.resolve(tok, d, soft=k > 0)
                if self.followable(t) and self.result_type(t) != "Bool" and t not in targets:
                    targets.append(t)
        if targets:
            row = self.add(cat, "bundle", name, d, a, text, "?")
            for t in targets:
                self.expand(cat, t, name)
            row["target"] = ",".join(self.expanded[t.full] for t in targets)
            return
        self.add(cat, "definition" if self.result_type(d) == "Bool" else "leaf", name, d, a, text)
        inline = []
        for tok in dict.fromkeys(re.findall(r"(?<![\w.'])[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*", text)):
            base = tok[:-6] if tok.endswith((".holds", ".Holds")) else tok
            t = self.resolve(base, d, soft=True)
            if not self.followable(t) or t is d:
                continue
            if self.result_type(t) == "Atom":
                inline.append("%s := %s" % (base, one_line(t.text.split(":=", 1)[1])))
            else:
                self.expand(cat, t, name)
        if inline:
            self.by_name[name]["statement"] += "  [" + "; ".join(inline) + "]"

    def expand(self, cat, d, parent):
        """Rows for every field / conjunct / arm / element of d, once."""
        if d.full in self.expanded:
            self.via[self.expanded[d.full]].append(parent)
            return
        base = self.short(d)
        self.expanded[d.full] = base
        self.via[base].append(parent)
        outer, self.base = self.base, base
        try:
            self.expand1(cat, d, base)
        finally:
            self.base = outer

    def expand1(self, cat, d, base):
        s, n0 = d.text, len(self.rows)
        pieces = []                   # (name suffix, a, b)
        if d.kind == "structure":
            m = re.search(r"\bwhere\b", s)
            if not m:
                die("structure without where: " + d.full)
            ext = re.search(r"\bextends\s+([A-Za-z_][\w.']*)", s[:m.start()])
            if ext:
                p = self.resolve(ext.group(1), d)
                self.add(cat, "bundle", base + ".<extends>", d, ext.start(), "extends " + one_line(
                    s[ext.start(1):m.start()]), "?")
                self.expand(cat, p, base + ".<extends>")
                self.by_name[base + ".<extends>"]["target"] = self.expanded[p.full]
            fields = [(f.group(1), f.start(1), f.end()) for f in
                      re.finditer(r"^  ([A-Za-z_][\w']*)\s*:", s[m.end():], re.M)]
            body0 = m.end()
            for k, (fname, fa, fe) in enumerate(fields):
                end = body0 + (fields[k + 1][1] if k + 1 < len(fields) else len(s) - body0)
                pieces.append(("." + fname, body0 + fe, end))
            indent2 = [l for l in s[body0:].split("\n")[1:] if re.match(r"  \S", l)]
            self.checks.append((base, "fields", len(fields), len(indent2)))
            for suf, a, b in pieces:
                self.statement(cat, base + suf, d, a, b)
        elif d.kind == "inductive":
            ctors = list(re.finditer(r"^  \| ([A-Za-z_][\w']*)", s, re.M))
            for k, c in enumerate(ctors):
                end = ctors[k + 1].start() if k + 1 < len(ctors) else len(s)
                args = [(x.group(1), x.end(), None) for x in re.finditer(r"\(([A-Za-z_][\w' ]*?)\s*:", s[c.end():end])
                        if s[c.end():c.end() + x.start()].count("(") == s[c.end():c.end() + x.start()].count(")")]
                for an, aoff, _ in args:
                    a = c.end() + aoff
                    depth, b = 1, a
                    while depth:
                        depth += (s[b] in OPEN) - (s[b] in CLOSE); b += 1
                    ty = s[a:b - 1].strip()
                    if re.fullmatch(r"[\w.']+", ty) and not self.followable(self.resolve(ty, d, soft=True)):
                        self.trivial_arms.append("%s.%s (%s : %s) data binder" % (base, c.group(1), an.strip(), ty))
                        continue
                    self.statement(cat, "%s.%s.%s" % (base, c.group(1), an.strip().replace(" ", "_")), d, a, b - 1)
            self.checks.append((base, "constructors", len(ctors), s.count("\n  | ")))
        else:
            rt = self.result_type(d)
            arms = list(re.finditer(r"^\s*\| ", s, re.M))
            if arms and ":=" not in s[:arms[0].start()]:
                for k, c in enumerate(arms):
                    end = arms[k + 1].start() if k + 1 < len(arms) else len(s)
                    pat, _, body = s[c.end():end].partition("=>")
                    a = c.end() + len(pat) + 2
                    if one_line(body) == "True":
                        self.trivial_arms.append("%s | %s" % (base, one_line(pat)))
                        continue
                    self.pieces(cat, "%s | %s" % (base, one_line(pat)), d, a, end, rt)
                self.checks.append((base, "arms", len(arms), len(re.findall(r"=>", s))))
            else:
                a = s.index(":=") + 2
                self.pieces(cat, base, d, a, len(s), rt)
        if len(self.rows) == n0:
            die("no rows for " + d.full)

    def pieces(self, cat, name, d, a, b, rt):
        s = d.text
        if rt == "Ctx":
            a, b = trim(s, a, b)
            items = split_top(s, a + 1, b - 1, ",")
            for k, (x, y) in enumerate(items):
                self.add(cat, "leaf", "%s[%d]" % (name, k), d, x, "(%s).holds r = true" % s[x:y])
            self.checks.append((name, "list items", len(items), s[a:b].count(",") + 1))
            return
        spans = [trim(s, a, b)] if rt == "Bool" else split_conj(s, a, b)
        strip = lambda t: re.sub(r"[\s()∧]", "", t)
        self.checks.append((name, "conjunct text", strip("".join(s[x:y] for x, y in spans)), strip(s[a:b])))
        for k, (x, y) in enumerate(spans):
            self.statement(cat, name if len(spans) == 1 else "%s #%d" % (name, k + 1), d, x, y)


# ---- IMPDEF answers ------------------------------------------------------------------------------------
def read_source(root, path, ref):
    full = os.path.join(root, path)
    if os.path.exists(full):
        return open(full, encoding="utf-8").read(), "worktree"
    if ref:
        r = subprocess.run(["git", "-C", root, "show", "%s:%s" % (ref, path)], capture_output=True, text=True)
        if r.returncode == 0:
            return r.stdout, ref
    return None, None


def clean_answer(t):
    t = one_line(t)
    while True:
        u = re.sub(r"^\(do\s+(.*)\)$", r"\1", t)
        u = re.sub(r"^do\s+", "", u)
        a, b = unparen(u, 0, len(u))
        u = u[a:b]
        if u == t:
            break
        t = u
    return re.sub(r'ArmFull\.assert .*? "sail-inputs/[^"]*"\s*', "", t)


def clip(t):
    return t if len(t) <= 200 else t[:197] + "..."


def impdef_rows(root, sources_ref):
    lit = r'"((?:[^"\\]|\\.)*)"'
    files = sorted(f for f in os.listdir(os.path.join(root, MODEL_FN)) if f.endswith(".lean"))
    tables, calls = {}, collections.defaultdict(lambda: collections.defaultdict(int))
    defs = {}
    call_re = re.compile(r"\((?:__IMPDEF_boolean|ImpDefBool)\s+%s|\((?:__IMPDEF_integer|ImpDefInt)\s+%s|"
                         r"\(__IMPDEF_bits\s+\d+\s+%s|\(ImpDefBits\s+%s" % (lit, lit, lit, lit))
    for fn in files:
        path = os.path.join(MODEL_FN, fn)
        text = open(os.path.join(root, path), encoding="utf-8").read()
        heads = [(m.start(), m.group(1)) for m in re.finditer(r"^def ([^\s(:]+)", text, re.M)]
        for k, (pos, name) in enumerate(heads):
            end = heads[k + 1][0] if k + 1 < len(heads) else len(text)
            defs[name] = (path, text.count("\n", 0, pos) + 1, pos, end, fn)
            if name in ("ImpDefBool", "ImpDefInt", "ImpDefBits"):
                tables[name] = (path, text, pos, end)
                continue
            if "IMPDEF" not in text[pos:end] and "ImpDef" not in text[pos:end]:
                continue
            for m in call_re.finditer(text, pos, end):
                kind = "bool" if m.group(1) is not None else "int" if m.group(2) is not None else "bits"
                calls[(kind, next(g for g in m.groups() if g is not None))][name] += 1
    census = {}
    ctext = open(os.path.join(root, CENSUS), encoding="utf-8").read()
    for kind, lst in (("bool", "impDefBoolNames"), ("int", "impDefIntNames"), ("bits", "impDefBitsNames")):
        body = ctext.split("def %s " % lst, 1)[1].split("\n\n", 1)[0]
        census[kind] = set(re.findall(lit, body))
    census["bool"] |= set(re.findall(r'ImpDefBool %s' % lit, ctext))
    census["int"] |= set(re.findall(r'ImpDefInt %s' % lit, ctext))
    sail, where = read_source(root, SAIL_IMPDEFS, sources_ref)
    if sail is None:
        die("%s not found in the worktree; pass --sources-ref <git ref that has model/sources>" % SAIL_IMPDEFS)
    rows, seen = [], collections.Counter()
    for tname, kind in (("ImpDefBool", "bool"), ("ImpDefInt", "int"), ("ImpDefBits", "bits")):
        if tname not in tables:
            die("model table %s not found under %s" % (tname, MODEL_FN))
        path, text, pos, end = tables[tname]
        ms = list(re.finditer(r'if \(\(x == %s\) : Bool\)' % lit, text[pos:end]))
        for k, m in enumerate(ms):
            region = text[pos + m.end(): pos + (ms[k + 1].start() if k + 1 < len(ms) else end - pos)]
            ans = clean_answer(region[region.index("then") + 4: region.rindex("else")])
            name = m.group(1)
            seen[(kind, name)] += 1
            who = calls.get((kind, name), {})
            if re.fullmatch(r"pure \(?(true|false)\)?", ans) or re.fullmatch(r"pure \(?-?\d+\)?", ans):
                akind = "constant"
            elif re.fullmatch(r"readReg \S+", ans):
                akind = "register"
            elif re.search(r"\bpure\b", ans) and not re.search(r"readReg|←|\(\)", ans):
                akind = "constant"
            else:
                akind = "computed"
            dup = seen[(kind, name)]
            if dup > 1:                   # an earlier branch of the if-chain answers this name: dead entry
                akind, who = "shadowed", {}
            n = sum(who.values())
            used = "%d call site(s) in %d model function(s)" % (n, len(who)) if n else "no literal call site in the model"
            origin = "upstream 09-impdefs" if '"%s"' % name in sail else "ArmCert addition"
            rows.append(dict(
                category="impdef:" + kind, kind="leaf",
                name='%s "%s"' % (tname, name) + (" (shadowed duplicate %d)" % dup if dup > 1 else ""),
                loc="%s:%d" % (path, text.count("\n", 0, pos + m.start()) + 1),
                statement="%s [%s; %s; census %s; %s]" % (clip(ans), akind, used, "yes" if name in census[kind] else "no", origin),
                refs="", target="", _akind=akind, _callers=" ".join(sorted(who)), _used=n))
    for (kind, name) in sorted(k for k in calls if not seen[k]):
        die("model calls IMPDEF %s %r but the table has no entry" % (kind, name))
    for kind in census:
        for name in sorted(census[kind]):
            if seen[(kind, name)] < 1:
                die("census name %r (%s) has no table entry" % (name, kind))
    # stubs of 09-impdefs.sail
    pass
    patched = {}
    series, _ = read_source(root, PATCH_DIR + "/series", sources_ref)
    for p in [l.strip() for l in series.split("\n") if l.strip() and not l.startswith("#")]:
        ptext, _ = read_source(root, PATCH_DIR + "/" + p, sources_ref)
        if "09-impdefs.sail" in ptext:
            for f in re.findall(r"^\+function (\w+)", ptext, re.M):
                patched[f] = p
    stubs = [m.group(1) for m in re.finditer(r"^function (\w+)", sail, re.M)
             if not re.match(r"ImpDef|__IMPDEF", m.group(1))]
    for f in dict.fromkeys(stubs + list(patched)):
        if f not in defs:
            line = sail.count("\n", 0, re.search(r"^function %s\b" % f, sail, re.M).start()) + 1
            rows.append(dict(category="impdef:stub", kind="leaf", name="stub " + f, loc="%s:%d" % (SAIL_IMPDEFS, line),
                             statement="[no Lean def of this name in the model: inlined or unused]", refs="",
                             target="", _akind="absent", _callers=f, _used=0))
            continue
        path, line, pos, end, fn = defs[f]
        text = open(os.path.join(root, path), encoding="utf-8").read()
        body = clip(clean_answer(text[pos:end].split(":=", 1)[1].split("/--", 1)[0]))
        note = "rewritten by patch %s (profile-driven)" % patched[f] if f in patched else "09-impdefs stub"
        rows.append(dict(category="impdef:stub", kind="leaf", name="stub " + f, loc="%s:%d" % (path, line),
                         statement="%s [%s]" % (body, note), refs="", target="",
                         _akind="patched" if f in patched else "stub", _callers=f, _used=1))
    uncensused = sorted('%s "%s"' % k for k in calls if k[1] not in census[k[0]])
    return rows, where, len(stubs), len(patched), uncensused


# ---- judgement columns ---------------------------------------------------------------------------------
def load_rules(path):
    rules = []
    for n, line in enumerate(open(path, encoding="utf-8"), 1):
        if not line.strip() or line.startswith("#"):
            continue
        cols = line.rstrip("\n").split("\t")
        if cols[0] == "category_re":
            continue
        if len(cols) != 8:
            die("rules.tsv line %d: expected 8 columns, got %d" % (n, len(cols)))
        rules.append(dict(n=n, cat=re.compile(cols[0]), name=re.compile(cols[1]), stmt=re.compile(cols[2]),
                          breadth=cols[3], excludes=cols[4], cost=cols[5], v10=cols[6], note=cols[7], hits=0))
    return rules


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", default=".")
    ap.add_argument("--sources-ref", default="", help="git ref holding model/sources when the worktree has none")
    ap.add_argument("--out", default=OUT_DIR)
    ap.add_argument("--check", action="store_true", help="compare with the committed table instead of writing")
    ap.add_argument("--allow-unannotated", action="store_true", help="write TODO instead of failing")
    args = ap.parse_args()
    root = os.path.abspath(args.root)

    t = Table(root)
    for cat, full in ROOTS:
        ds = [d for d in t.named(full.split(".")[-1]) if d.full == full]
        if len(ds) != 1:
            die("root %s: %d declarations" % (full, len(ds)))
        t.expand(cat, ds[0], "<root>")
    imp, sources_where, nstub, npatched, uncensused = impdef_rows(root, args.sources_ref)
    rows = t.rows + imp

    problems = []
    for name, what, got, want in t.checks:
        if got != want:
            problems.append("%s: %s parsed %r, cross-check %r" % (name, what, got, want))
    names = collections.Counter(r["name"] for r in rows)
    problems += ["row name %s appears %d times" % (n, c) for n, c in names.items() if c != 1]
    for sname in ROOT_STRUCTS:
        if not any(n.startswith(sname + ".") for n in names):
            problems.append("root structure %s has no rows" % sname)
    for ex in NAMED_EXCLUSIONS:
        if not any(re.match(re.escape(ex) + r"($| )", n) for n in names):
            problems.append("named exclusion %s has no row" % ex)

    rules = load_rules(os.path.join(HERE, "rules.tsv"))
    todo = []
    for r in rows:
        r["via"] = ",".join(dict.fromkeys(v for v in t.via.get(r.get("_base"), []) if v != "<root>"))
        if r["kind"] == "bundle":
            r.update(breadth="-", excludes="-", cost="-", v10="-", note="see " + r["target"])
            continue
        if r["kind"] == "definition":
            r.update(breadth="-", excludes="-", cost="-", v10="-", note="Bool definition used by: " + r["via"])
            continue
        auto = bool(V10_TEXT.search(r["name"] + " " + r["statement"])) or bool(V10_CALLER.search(r.get("_callers", "")))
        key = r["statement"]
        for rule in rules:
            if rule["cat"].search(r["category"]) and rule["name"].search(r["name"]) and rule["stmt"].search(key):
                rule["hits"] += 1
                r.update(breadth=rule["breadth"], excludes=rule["excludes"], cost=rule["cost"], note=rule["note"])
                r["v10"] = rule["v10"] or ("yes" if auto else "no")
                break
        else:
            todo.append(r["name"])
            r.update(breadth="TODO", excludes="TODO", cost="TODO", note="", v10="yes" if auto else "no")
        if r["v10"] == "yes":
            r["note"] = (r["note"] + "; " if r["note"] else "") + "RE-CHECK after v10 lands"
    if todo and not args.allow_unannotated:
        problems.append("%d leaf rows match no rule in rules.tsv: %s" % (len(todo), "; ".join(todo[:40])))
    problems += ["rules.tsv line %d matches no row" % r["n"] for r in rules if not r["hits"]]

    cols = ["category", "kind", "name", "loc", "statement", "breadth", "excludes", "cost", "v10", "via", "refs", "note"]
    head = ["category", "kind", "name", "file:line", "statement", "broad|GB10-motivated", "excludes (Arm configurations)",
            "widen cost", "v10-sensitive", "referenced by", "decisions cited", "note"]
    tsv = "\t".join(head) + "\n" + "".join("\t".join(r[c].replace("\t", " ") for c in cols) + "\n" for r in rows)

    cnt = collections.OrderedDict()
    for r in rows:
        c = cnt.setdefault(r["category"], collections.Counter())
        c[r["kind"]] += 1
        if r["kind"] == "leaf":
            c["breadth " + r["breadth"]] += 1
            c["cost " + r["cost"]] += 1
            c["v10 " + r["v10"]] += 1
    KEYS = ("leaf", "bundle", "definition", "breadth broad", "breadth GB10-motivated", "breadth model-fixed",
            "cost S", "cost M", "cost L", "cost n/a", "v10 yes")
    rev = subprocess.run(["git", "-C", root, "rev-parse", "--short=11", "HEAD"], capture_output=True, text=True).stdout.strip()
    out = ["L1 assumption table: counts (generated by tools/l1_generality/gen_table.py; do not edit)", "",
           "model/sources read from: %s" % sources_where, "",
           "category\tleaf rows\tbundle rows\tdefinition rows\tbroad\tGB10-motivated\tmodel-fixed\tcost S\tcost M\tcost L\tcost n/a\tv10-sensitive"]
    for c, k in cnt.items():
        out.append("\t".join([c] + [str(k[x]) for x in KEYS]))
    out.append("\t".join(["TOTAL"] + [str(sum(k[x] for k in cnt.values())) for x in KEYS]))
    out += ["", "Root structure fields (each exactly once):"]
    for sname in ROOT_STRUCTS:
        own = [n for n in names if n.startswith(sname + ".") and n.count(".") == 1]
        out.append("  %s: %d rows" % (sname, len(own)))
    out.append("  CfgScope: %d conjuncts" % sum(1 for n in names if n.startswith("CfgScope")))
    out += ["", "Declarations expanded (each once): %d" % len(t.expanded),
            "  " + ", ".join(sorted(t.expanded.values())), "",
            "Match arms with body True (no assumption, no row): %d" % len(t.trivial_arms)]
    out += ["  " + a for a in t.trivial_arms]
    out += ["", "IMPDEF names the model calls that Census/ImpDef.lean does not list: %d" % len(uncensused)]
    out += ["  " + u for u in uncensused]
    bad = [r["name"] for r in rows if r["kind"] == "leaf" and (
        r["breadth"] not in ("broad", "GB10-motivated", "model-fixed", "TODO") or r["cost"] not in ("S", "M", "L", "n/a", "TODO")
        or r["v10"] not in ("yes", "no"))]
    problems += ["bad judgement value in row " + b for b in bad]
    out += ["", "09-impdefs.sail stub functions: %d (of which rewritten by patches on that file: %d)" % (nstub, npatched),
            "", "Cross-checks run: %d (structure field counts, constructor/arm/list counts, lossless conjunct split);"
            " failures: %d" % (len(t.checks), sum(1 for c in t.checks if c[2] != c[3])),
            "Problems: %d" % len(problems)] + ["  " + p for p in problems]
    counts = "\n".join(out) + "\n"

    outdir = os.path.join(root, args.out)
    targets = {"l1-assumptions.tsv": tsv, "COUNTS.txt": counts}
    if args.check:
        stale = [f for f, body in targets.items()
                 if not os.path.exists(os.path.join(outdir, f)) or open(os.path.join(outdir, f), encoding="utf-8").read() != body]
        print(counts)
        if stale or problems:
            die("stale or failing: %s" % ", ".join(stale + problems[:5]))
        print("up to date (%s)" % rev)
        return
    os.makedirs(outdir, exist_ok=True)
    for f, body in targets.items():
        open(os.path.join(outdir, f), "w", encoding="utf-8").write(body)
    print(counts)
    if problems:
        die("%d problem(s); table written for inspection" % len(problems))


if __name__ == "__main__":
    main()
