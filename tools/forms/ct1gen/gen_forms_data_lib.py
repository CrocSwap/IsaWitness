"""ct-1 (D578/D585): shared emission for the Forms Data generators (gen_forms_data.py, gen_forms_all.py)."""
import re, os, functools, collections

@functools.lru_cache(maxsize=None)
def _lines(p): return open(p).readlines()
SRC = os.path.expanduser("~/fleet/sprint/launch-1/v10cold")
BASE_MODS = ("IsaWitness.Std.Base.",)
PROOFY = re.compile(r"\b(FormSpec|FormEffects|FormWitness|StepTheorem|StepTheoremLawful)\b")
MODEL = [("ArmFull.Functions.", "Model."), ("ArmFull.", "Model."), ("Sail.ConcurrencyInterfaceV1.", "Model."),
         ("Sail.", "Model.")]
AUX = {"casesOn", "recOn", "noConfusion", "noConfusionType", "below", "brecOn", "binductionOn", "ibelow",
       "ctorIdx", "toCtorIdx", "ofNat", "ctorElim", "ctorElimType", "mk"}
INDN = set(); IND = {}; PROPF = set(); TH = {}; LOCAL = set(); LOCAL_FULL = set(); EMITTED = set(); SEEN_SRC = set(); BASE_METHODS = set(); NEEDS_SRP = set()

_NB = None
# the landed Base (rewrite; D643 layout IsaWitness.Base.Interface.*): its source snapshot
NEWBASE = os.environ.get("CT1_NEWBASE", "/tmp/ct1_rw_565ca3f4022/src/IsaWitness/Base/Interface")
NEWBASE_MOD = "IsaWitness.Base.Interface"
def in_new_base(n):
    """An old-Base theorem is copied only if the new Base no longer declares it (by short name)."""
    global _NB
    if _NB is None:
        d = NEWBASE
        _NB = set()
        for f in os.listdir(d):
            if f.endswith(".lean"):
                _NB.update(re.findall(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|instance)\s+([\w.']+)", open(os.path.join(d, f)).read()))
        _NB = {x.rsplit(".", 1)[-1] for x in _NB}
    return n.rsplit(".", 1)[-1] in _NB

def unesc(s): return s.replace("\\n", "\n").replace("\\\\", "\\")
SAILCMP = re.compile(r"\s*(≤b|<b|≥b|>b)\s*")
def model(s):
    s = re.sub(r"«(ArmFull|Sail)\.", "«\\1.", s)
    s = SAILCMP.sub(r" \1 ", s)   # Sail's `x "<b" y` notations print without spaces
    for a, b in MODEL: s = re.sub(r"(?<![\w.])" + re.escape(a), b, s)
    return s
def rel(n): return n[len("IsaWitness.Std."):] if n.startswith("IsaWitness.Std.") else "_root_." + n
def pub(n): return re.sub(r"^_private\.[\w.]*?\.\d+\.", "", n)

def load(ext):
    D, I, S, F = {}, [], [], {}
    for line in open(ext):
        f = line.rstrip("\n").split("\t")
        if f[0] == "D6": D[f[1]] = dict(mod=f[2], a=int(f[3]), b=int(f[4]), lv=f[5], deps=[x for x in f[6].split(",") if x], ty=unesc(f[7]), val=unesc(f[8]))
        elif f[0] == "I6": I.append(dict(name=f[1], mod=f[2], a=int(f[3]), b=int(f[4]), props=[x for x in (f[5] if len(f) > 5 else "").split(",") if x], deps=[x for x in (f[6] if len(f) > 6 else "").split(",") if x]))
        elif f[0] == "S6": S.append((f[1], [unesc(x) for x in f[4:]]))
        elif f[0] == "F6": F[f[1].rsplit(".", 1)[0]] = [unesc(x) for x in f[4:]]
        elif f[0] == "T6" and not (f[2].startswith(BASE_MODS) and in_new_base(f[1])): TH[f[1]] = dict(mod=f[2], a=int(f[3]), b=int(f[4]), deps=[x for x in f[5].split(",") if x])
    for n in list(D) + [x["name"] for x in I] + list(TH):
        if n.startswith("IsaWitness.Std."):
            LOCAL.add(n[len("IsaWitness.Std."):].split(".")[0]); LOCAL_FULL.add(pub(n)[len("IsaWitness.Std."):])
    LOCAL.update({"Prog", "Loc", "Form", "State", "Footprint", "Case", "Atom", "Call", "Exc", "Undef", "Regs" if False else "_"})
    for x in I:
        if base_covered(x["mod"]): continue
        INDN.add(x["name"]); IND[x["name"]] = x; PROPF.update(x["props"])
    return D, I, S, F

def d_ty(D, n): return D[n]["ty"]

NEWDECODE = os.path.join(os.path.dirname(os.path.dirname(NEWBASE)), "ModelIface/Decode/Interface")
def new_home(mod):
    """The landed module that now holds an old-Base module's names, or None (then they are copied)."""
    if not mod.startswith(BASE_MODS): return None
    rest = mod[len("IsaWitness.Std.Base."):].split(".")
    if rest[0] == "Decode" and len(rest) > 1 and os.path.exists(os.path.join(NEWDECODE, rest[1] + ".lean")):
        return f"IsaWitness.ModelIface.Decode.Interface.{rest[1]}"
    if os.path.exists(os.path.join(NEWBASE, rest[0] + ".lean")): return f"{NEWBASE_MOD}.{rest[0]}"
    return None

def base_covered(mod):
    """An old-Base module whose names the landed Base / ModelIface.Decode now declare (imported, not copied)."""
    return new_home(mod) is not None

def select(D, I):
    inds = {x["name"] for x in I}
    skipped = {n for n, d in D.items() if base_covered(d["mod"]) or PROOFY.search(d["ty"])
               or (n.rsplit(".", 1)[0] in inds and n.rsplit(".", 1)[1] in AUX)
               or (re.search(r"\.(inst\w+|_\w+)$", n) and n.rsplit(".", 1)[0] in inds)
               or ".match_" in n or "._sparseCasesOn" in n or "._proof_" in n
               or re.search(r"\.(brecOn|below|binductionOn|ibelow|_f)(\.|$)", n) or "._auto_" in n
               or re.search(r"\b(Lean\.)?(Syntax|Macro|TacticM|MetaM)\b", d_ty(D, n))}
    return {n for n in D if n not in skipped}, skipped

def slice_src(mod, a, b):
    p = os.path.join(SRC, *mod.split(".")) + ".lean"
    return "".join(_lines(p)[a - 1:b])

RECRE = re.compile(r"\bbrecOn\b|WellFounded\.fix|\.below\b")
_SRCCOPY = None
def srccopy():
    """Definitions whose printed value does not elaborate back (found by compiling): copied as source."""
    global _SRCCOPY
    if _SRCCOPY is None:
        p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "SRCCOPY.txt")
        _SRCCOPY = set(open(p).read().split()) if os.path.exists(p) else set()
    return _SRCCOPY

IMPLICIT_WIDTH = re.compile(r"(?<![\w.])(?:ArmFull\.Functions\.|Model\.)?(Zeros|Ones)\b(?!\s*\(n\s*:=)|\+\+\+\s*[01]\b(?!#)|\b[01]\s*\+\+\+")
def is_rec(D, n):
    """Copied as source: recursive bodies, and bodies with aux proofs (their source tactic is the faithful proof)."""
    return n in D and n not in IND and D[n]["a"] > 0 and (D[n].get("src") or rel(pub(n)) in srccopy() or bool(RECRE.search(D[n]["val"])) or "._proof_" in D[n]["val"]
                                                                         or "._auto_" in D[n]["val"] or "._auto_" in D[n]["ty"]
                                                                         or bool(IMPLICIT_WIDTH.search(D[n]["val"]))
                                                                         or "| .(" in D[n]["val"] or ", .(" in D[n]["val"]
                                                                         or bool(re.search(r"\(p := fun \(p :", D[n]["val"]))
                                                                         or bool(re.search(r"(?m)^\s*have \w+ :=", D[n]["val"])))

REEXPORT = os.path.expanduser("~/fleet/rw/modsys-mi/IsaWitness/ModelIface/Core/Interface/Model.lean")
_MODEL_HEADS = None
EXTRA_MODEL_HEADS = {"HighestSetBit"}   # model names bare in copied old-Base source; requested from modsys
NESTED = {}
ENUM_OWNER = {}
# names Forms source uses bare under a model-namespace open that the re-export may not list yet (requested)
ALSO_NEEDED = {"SailReal": {"add", "neg", "sub", "lt", "le", "one", "add_comm", "add_zero", "add_assoc", "add_neg"}}
CORE = {"BitVec", "Int", "Nat", "List", "Option", "Vector", "Bool", "String", "Fin", "Array", "Prod", "Unit",
        "Function", "Decidable", "Eq", "Std"}
def model_heads():
    """Top-level names the re-export namespace offers (Model.<head>...), from its `export NS (names)` lines."""
    global _MODEL_HEADS
    if _MODEL_HEADS is None:
        txt = open(REEXPORT).read(); heads = set()
        for m in re.finditer(r"(?ms)^export\s+([\w.]+)\s*\(([^)]*)\)", txt):
            ns, names = m.group(1), m.group(2).split()
            if ns in ("ArmFull", "ArmFull.Functions", "Sail", "Sail.ConcurrencyInterfaceV1"):
                heads.update(names)
            else:   # nested: export ArmFull.Bank_Int (SEE) -> Bank_Int is itself exported
                heads.add(ns.split(".")[-1])
        _MODEL_HEADS = heads | EXTRA_MODEL_HEADS
        for m in re.finditer(r"(?ms)^export\s+([\w.]+)\s*\(([^)]*)\)", txt):
            ns = m.group(1).split(".")[-1]
            NESTED.setdefault(ns, set()).update(m.group(2).split())
        for ns, xs in NESTED.items():
            for x in xs: ENUM_OWNER.setdefault(x, ns)
    return _MODEL_HEADS

def model_opened(mod, upto):
    """Names made bare by the source file's `open` of a model namespace (e.g. `open Sail.SailReal`)."""
    model_heads()
    p = os.path.join(SRC, *mod.split(".")) + ".lean"; out = {}
    src = _lines(p)[:upto - 1]
    k = len(src)   # `open X in` scopes to one declaration: count only the chain directly above this one
    while k > 0 and (re.match(r"^open\b.*\bin\s*$", src[k - 1]) or re.match(r"^\s*(/--.*-/|@\[.*\])\s*$", src[k - 1])): k -= 1
    for i, ln in enumerate(src):
        if re.search(r"\bin\s*$", ln) and i < k: continue
        ln = re.sub(r"\s+in\s*$", "", ln)
        m = re.match(r"^open\s+(?:scoped\s+)?(.*?)\s*$", ln)
        if not m: continue
        for ns in re.sub(r"\([^)]*\)", " ", m.group(1)).split():
            if ns.split(".")[0] in ("ArmFull", "Sail") and ns not in ("ArmFull", "Sail", "ArmFull.Functions", "Sail.ConcurrencyInterfaceV1"):
                last = ns.split(".")[-1]
                for x in NESTED.get(last, set()) | ALSO_NEEDED.get(last, set()): out[x] = last
    return out

def respell_src(txt, local, extra={}):
    """Copied source wrote model names bare (v10 opened ArmFull/Sail); prefix `Model.` where the head is a
    re-exported model name and not a Forms/Std declaration or a local binder-looking name."""
    heads = model_heads()
    bound = set()
    for m in re.finditer(r"[({⦃\[]([\w' \t]*):(?!=)", txt):
        ws = m.group(1).split()   # `(f x : T)` with f a model name is an ascription of an application
        if len(ws) > 1 and (ws[0] in extra or ws[0] in heads): continue
        bound.update(ws)
    for m in re.finditer(r"\b(?:fun|intro|rintro|∀|∃|λ)[ \t]+([\w' \t]*)", txt): bound.update(m.group(1).split())
    for m in re.finditer(r"\b(?:let|have|obtain|set|generalize)\s+([\w']+)", txt): bound.add(m.group(1))
    for m in re.finditer(r"(?m)^[ \t]+([a-z_][\w']*)[ \t]*:(?!=)", txt): bound.add(m.group(1))   # structure fields
    for m in re.finditer(r"(?m)^[ \t]+([a-z_][\w']*)(?:[ \t]+[\w'_]+)*[ \t]*:=", txt): bound.add(m.group(1))   # `where` fields
    for m in re.finditer(r"(?:\bwith|,)\s+([\w.']+)\s*:=", txt): bound.add(m.group(1).split(".")[0])  # { r with f := }
    for m in re.finditer(r"(?m)^[ \t]*\|[ \t]*([\w']+)", txt): bound.add(m.group(1))       # constructors
    for m in re.finditer(r"\bcase[ \t]+([\w']+)", txt): bound.add(m.group(1))   # `case tag =>`: tags stay bare
    for m in re.finditer(r"\|[ \t]*\.?[\w.']+([\w' \t]*)=>", txt): bound.update(m.group(1).split())
    local = set(local) | bound
    def f(m):
        tok = m.group(0); h = tok.split(".")[0]
        if h in CORE:
            rest = tok.split(".")
            if len(rest) > 1 and rest[1] in NESTED.get(h, ()): return "Model." + tok
            return tok
        if h in extra and h not in local: return f"Model.{extra[h]}." + tok
        if "." not in tok and h not in local and h not in heads and re.match(r"^[A-Z][A-Za-z0-9]*_[A-Za-z0-9_]+$", h):
            owner = ENUM_OWNER.get(h)
            if owner: return f"Model.{owner}.{h}"
        if h in heads and h not in local: return "Model." + tok
        return tok
    return re.sub(r"(?<![\w.'`«])[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*(?![\w»])", f, txt)

MODEL_ROOTS = ("ArmFull", "Sail", "Lean", "Std", "Classical", "BitVec", "Nat", "Int", "List", "Option", "Function")
_NSES = None
def emitted_namespaces():
    global _NSES
    if _NSES is None:
        s = set()
        for n in (EMITTED or LOCAL_FULL):
            parts = n.split(".")
            for k in range(1, len(parts)): s.add(".".join(parts[:k]))
        _NSES = s
    return _NSES

def prune_opens(op, body):
    """Keep selective-open names the body uses; drop selective opens left empty."""
    out = []
    for o in op:
        m = re.match(r"^([\w.]+) \(([^)]*)\)$", o)
        if not m: out.append(o); continue
        used = [x for x in m.group(2).split() if re.search(rf"(?<![\w.']){re.escape(x)}(?![\w'])", body)]
        if used: out.append(f"{m.group(1)} ({' '.join(used)})")
    return out

def variables_for(mod, upto):
    p = os.path.join(SRC, *mod.split(".")) + ".lean"
    return [ln.rstrip() for ln in _lines(p)[:upto - 1] if re.match(r"^variable\b", ln)]

OPENED = set()
_OPENS_CACHE = {}
def opens_for(mod, upto):
    if (mod, upto) in _OPENS_CACHE:
        r = _OPENS_CACHE[(mod, upto)]; OPENED.update(o.split()[0] for o in r); return list(r)
    r = _opens_for(mod, upto); _OPENS_CACHE[(mod, upto)] = r; return list(r)
_MODEL_NS = None
def model_open(ns):
    """A model sub-namespace open (`open FPType`, `open Sail.SailReal`) as its re-export, `Model.FPType`,
    when the re-export has names under it; model roots themselves (ArmFull, ArmFull.Functions, Sail) are
    already reached through `Model.`."""
    global _MODEL_NS
    if _MODEL_NS is None:
        p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "all_model_names6.txt")
        _MODEL_NS = set()
        if os.path.exists(p):
            for l in open(p):
                parts = l.strip().split(".")
                for j in range(2, len(parts)): _MODEL_NS.add(".".join(parts[:j]))
    rest = ns
    for pre, _ in MODEL:
        if ns.startswith(pre): rest = ns[len(pre):]; break
    if ns in ("ArmFull", "Sail", "ArmFull.Functions", "Sail.ConcurrencyInterfaceV1") or not rest: return None
    cand = "Model." + rest
    return cand if cand in _MODEL_NS and cand != "Model" else None

def _opens_for(mod, upto):
    """The `open` lines in scope at `upto` in the declaration's source file, replayed relative to the
    private namespace (IsaWitness.Std.X -> X). Opens are resolved like Lean does: relative to the enclosing
    namespaces first, and they end with their `namespace ... end`. Model roots and namespaces with nothing
    emitted are dropped. An `open X in` counts only for the declaration directly below it."""
    p = os.path.join(SRC, *mod.split(".")) + ".lean"
    src = _lines(p)[:upto - 1]
    k = len(src)
    while k > 0 and (re.match(r"^open\b.*\bin\s*$", src[k - 1]) or re.match(r"^\s*(/--.*-/|@\[.*\])\s*$", src[k - 1])): k -= 1
    strip = lambda s: "" if s == "IsaWitness.Std" else (s[len("IsaWitness.Std."):] if s.startswith("IsaWitness.Std.") else s)
    stack, out = [], []   # stack: (namespace parts, len(out) when it opened)
    def resolve(ns):
        cur = [x for parts, _ in stack for x in parts]
        for j in range(len(cur), -1, -1):
            cand = strip(".".join(cur[:j] + [ns]))
            if cand and cand.split(".")[0] not in MODEL_ROOTS and cand in emitted_namespaces(): return cand
        return None
    for i, ln in enumerate(src):
        mns = re.match(r"^namespace\s+(\S+)", ln)
        if mns: stack.append((mns.group(1).split("."), len(out))); continue
        mend = re.match(r"^end\b\s*(\S*)", ln)
        if mend and stack:
            nm = mend.group(1)
            if not nm or nm.split(".") == stack[-1][0]:
                del out[stack[-1][1]:]; stack.pop()
            continue
        if re.search(r"\bin\s*$", ln) and i < k: continue
        ln = re.sub(r"\s+in\s*$", "", ln)
        m = re.match(r"^open\s+(?:scoped\s+)?(.*?)\s*$", ln)
        if not m: continue
        sel = re.match(r"^([\w.]+)\s*(\([^)]*\)|hiding\b.*|renaming\b.*)$", m.group(1).strip())
        if sel:   # selective open: keep its shape (a full open would make names ambiguous)
            ns = resolve(sel.group(1))
            if ns:
                if sel.group(2).startswith("("):
                    keepn = [x for x in sel.group(2)[1:-1].split() if f"{ns}.{x}" in (EMITTED or LOCAL_FULL)]
                    if keepn: out.append(f"{ns} ({' '.join(keepn)})")
                else:
                    out.append(ns)
            continue
        body = re.sub(r"\([^)]*\)|\bhiding\b.*|\brenaming\b.*", " ", m.group(1))
        for ns in body.split():
            r = resolve(ns) or model_open(ns)
            if r and r not in out: out.append(r)
    OPENED.update(o.split()[0] for o in out)
    return list(dict.fromkeys(out))

_NSIDX = None
def ns_locals(ns, opened=()):
    """Short names Lean resolves locally inside namespace ns (its own and its ancestors' declarations, and
    those of opened namespaces): these must not be respelled as model names."""
    global _NSIDX
    if _NSIDX is None:
        _NSIDX = collections.defaultdict(set)
        for x in (EMITTED or LOCAL_FULL):
            p, _, s = x.rpartition("."); _NSIDX[p].add(s)
    out, parts = set(), ns.split(".") if ns else []
    for j in range(len(parts) + 1): out |= _NSIDX.get(".".join(parts[:j]), set())
    for o in opened: out |= _NSIDX.get(o.split()[0], set())
    return out

def src_text(D, n):
    """Recursive definitions and cited theorems: elaborated bodies do not round-trip, so the source text is
    copied (wrapped in the declaration's namespace, model names respelled)."""
    d = D[n] if n in D else TH[n]; txt = slice_src(d["mod"], d["a"], d["b"])
    if re.match(r"\s*deriving\b", txt): return ""   # a derived instance: its inductive's copy carries the clause
    if n in TH and n not in D and not re.match(r"\s*(?:/--(?:(?!-/).|\n)*-/\s*)?(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma)\b", txt):
        src = _lines(os.path.join(SRC, *d["mod"].split(".")) + ".lean")
        a = d["a"] - 1
        while a > 0 and not re.match(r"(structure|class|inductive)\b", src[a]): a -= 1
        b = d["b"]
        while b < len(src) and src[b].strip() and not re.match(r"\S", src[b]) : b += 1
        key = (d["mod"], a)
        if key in SEEN_SRC or n.rsplit(".", 1)[0] in IND: return ""
        SEEN_SRC.add(key)
        txt = "".join(src[a:b])
        stn = re.search(r"(?:structure|class|inductive)\s+([\w.«»]+)", txt).group(1)
        n = n.rsplit(".", 1)[0]   # the structure's own name
        ns = pub(n)[: -len(stn) - 1] if pub(n).endswith("." + stn) else pub(n).rsplit(".", 1)[0]
        ns = "" if ns == "IsaWitness.Std" else (ns[len("IsaWitness.Std."):] if ns.startswith("IsaWitness.Std.") else ns)
        body = respell_src(model(txt), LOCAL).rstrip()
        return f"namespace {ns}\n{body}\nend {ns}\n" if ns else body + "\n"
    m = re.search(r"\b(?:def|abbrev|theorem|lemma)\s+([\w.«»]+)", txt)
    written = m.group(1) if m else n.rsplit(".", 1)[-1]
    ns = pub(n)[: -len(written) - 1] if pub(n).endswith("." + written) else pub(n).rsplit(".", 1)[0]
    ns = "" if ns == "IsaWitness.Std" else (ns[len("IsaWitness.Std."):] if ns.startswith("IsaWitness.Std.") else ns)
    txt = re.sub(r"(?m)^(private |protected )", "", txt)
    short = written.rsplit(".", 1)[-1]
    txt = base_methods(txt)
    ex = model_opened(d["mod"], d["a"])
    txt = respell_src(model(txt), LOCAL | ns_locals(ns, opens_for(d["mod"], d["a"])), ex)
    txt = local_std(txt)
    txt = disambiguate(txt, d.get("deps", ()), short, ns)
    txt = sailrealpow(txt, n in NEEDS_SRP)
    op = prune_opens(opens_for(d["mod"], d["a"]), txt)
    pre = "".join(f"open {o} in\n" for o in op) if any("(" in o for o in op) else (f"open {' '.join(op)} in\n" if op else "")
    for v in dict.fromkeys(respell_src(model(v), LOCAL, ex) for v in variables_for(d["mod"], d["a"])): pre += v + " in\n"
    if pre: txt = re.sub(r"(?m)^(?=(?:/--(?:(?!-/).|\n)*?-/\s*)?(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\b)", pre, txt, count=1)
    if not ns or ns.startswith("_root_") or not pub(n).startswith("IsaWitness.Std."):   # root-level v10 name
        return txt.rstrip() + "\n"
    return f"namespace {ns}\n{txt.rstrip()}\nend {ns}\n"

TACTIC_SRC = {   # custom tactics used by copied proofs: (v10 file, first line)
    "simd_reads": ("IsaWitness.Std.Model.SimdAccess", "elab \"simd_reads \""),
    "sys_mem": ("IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe", "macro \"sys_mem\""),
}
TACTIC_HOME = {}   # tactic -> module that declares it
def tactic_text(tac, module):
    mod, head = TACTIC_SRC[tac]
    src = _lines(os.path.join(SRC, *mod.split(".")) + ".lean")
    a = next(i for i, l in enumerate(src) if l.startswith(head))
    if a > 0 and src[a - 1].startswith("open "): a -= 1
    b = a + 1
    while b < len(src) and src[b].strip(): b += 1
    ns = ""
    for l in src[:a]:
        m = re.match(r"^namespace\s+(\S+)", l)
        if m: ns = m.group(1)
    ns = "" if ns == "IsaWitness.Std" else ns[len("IsaWitness.Std."):] if ns.startswith("IsaWitness.Std.") else ns
    body = respell_src(model("".join(src[a:b])), LOCAL).rstrip()
    body = "set_option hygiene false in\n" + body   # names resolve at the use site (defined after the tactic)
    TACTIC_HOME[tac] = module
    return f"namespace {ns}\n{body}\nend {ns}\n" if ns else body + "\n"

def tactics_needed(text):
    return [t for t in TACTIC_SRC if re.search(rf"(?<![\w]){re.escape(t)}(?![\w])", text)]

_SRCIDX = None
def src_index():
    """short name -> [(module, start, end)] for v10 Std theorems/lemmas/defs (simp sets name lemmas a proof
    term may not use, so the probe does not report them)."""
    global _SRCIDX
    if _SRCIDX is None:
        _SRCIDX = {}
        root = os.path.join(SRC, "IsaWitness", "Std")
        for d, _, fs in os.walk(root):
            for f in fs:
                if not f.endswith(".lean"): continue
                p = os.path.join(d, f); mod = os.path.relpath(p, SRC)[:-5].replace("/", ".")
                ls = _lines(p)
                for i, l in enumerate(ls):
                    m = re.match(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([\w.']+)", l)
                    if not m: continue
                    j = i + 1
                    while j < len(ls) and ls[j].strip() and (ls[j][0] in " \t" or ls[j].startswith("  ")): j += 1
                    _SRCIDX.setdefault(m.group(1).rsplit(".", 1)[-1], []).append((mod, i + 1, j))
    return _SRCIDX

def simp_names(txt):
    out = set()
    for m in re.finditer(r"(?:simp(?:_all)?(?: only)?|rw|dsimp|simp_rw|unfold)\s*\[([^\]]*)\]", txt):
        for x in m.group(1).split(","):
            x = x.strip().lstrip("← ").strip()
            if re.fullmatch(r"[\w.']+", x): out.add(x.rsplit(".", 1)[-1])
    return out

def ind_text(n):
    x = IND[n]; txt = slice_src(x["mod"], x["a"], x["b"])
    for p in ([] if KEEP_PROPS else x["props"]):
        txt = re.sub(rf"(?m)^([ \t]+)(?:/--(?:(?!-/)[^\n]|\n(?!\S))*-/\n\1)?{re.escape(p)}[ \t]*:.*\n(?:\1[ \t]+.*\n)*", "", txt)
    m = re.search(r"\b(?:structure|inductive|class)\s+([\w.«»]+)", txt)
    written = m.group(1) if m else n.rsplit(".", 1)[-1]
    ns = pub(n)[: -len(written) - 1] if pub(n).endswith("." + written) else pub(n).rsplit(".", 1)[0]
    ns = "" if ns == "IsaWitness.Std" else (ns[len("IsaWitness.Std."):] if ns.startswith("IsaWitness.Std.") else ns)
    ex = model_opened(x["mod"], x["a"])
    body = respell_src(model(txt), LOCAL, ex).rstrip()
    vs = [respell_src(model(v), LOCAL, ex) for v in variables_for(x["mod"], x["a"])]
    if vs:   # section variables the declaration uses (`variable ... in` applies them to this one only)
        used = [v for v in vs if any(re.search(rf"(?<![\w.]){re.escape(b)}(?![\w])", body)
                                     for b in re.findall(r"[({\[]\s*([\w' ]+?)\s*:", v) for b in b.split())]
        pre = "".join(v + " in\n" for v in dict.fromkeys(used))
    else:
        pre = ""
    op = prune_opens(opens_for(x["mod"], x["a"]), body)
    if op: pre = ("".join(f"open {o} in\n" for o in op) if any("(" in o for o in op) else f"open {' '.join(op)} in\n") + pre
    if pre:
        body = re.sub(r"(?m)^(?=(?:/--(?:(?!-/).|\n)*-/\n)?(?:structure|inductive|class)\b)", lambda m: pre, body, count=1)
    return f"namespace {ns}\n{body}\nend {ns}\n" if ns else body + "\n"

KEEP_PROPS = True   # D585 data/proof split deferred: private modules keep structures faithful
def strip_props(v):
    if KEEP_PROPS: return v
    for p in PROPF:
        v = re.sub(rf",\s*(?<![\w.]){re.escape(p)} := [^,}}()]+(?=[,}}])", "", v)
        v = re.sub(rf"(\{{\s*){re.escape(p)} := [^,}}()]+,\s*", r"\1", v)
    return v

PROOF_TAC = "(by first|omega|decide|simp_all|grind)"
PROOF_RE = re.compile(r"(?<![\w.])[\w.«»']+\._proof_\d+(?:\s+(?:[\w.'«»]+|\([^()]*\)))*")
def proofs(v):
    """Aux proof constants (`f._proof_N args`) do not survive the move; the private module re-proves each by
    a closing tactic against the (elaborated) expected type."""
    return PROOF_RE.sub(PROOF_TAC, v)

_SHORT_IDX = None
def disambiguate(txt, deps, own, ns=""):
    """A short name in copied source that several emitted declarations share (e.g. LdstKit.ldstReads and
    LdstKit.AtomicReads.ldstReads, both opened) is spelled out as the one the probe recorded as a dependency:
    v10 saw only one of them, the Forms tree sees both."""
    global _SHORT_IDX
    ALL = EMITTED | LOCAL_FULL
    if _SHORT_IDX is None or _SHORT_IDX[0] != len(ALL):
        idx = collections.defaultdict(set)
        for e in ALL: idx[e.rsplit(".", 1)[-1]].add(e)
        _SHORT_IDX = (len(ALL), idx)
    idx = _SHORT_IDX[1]
    bound = set()   # local variables: binder groups, fun/intro/cases names
    for g in re.findall(r"[({⦃\[]\s*([\w' ]+?)\s*:(?!=)", txt): bound.update(g.split())
    for g in re.findall(r"\b(?:fun|intro|rintro|obtain|with|at)\s+([\w' _]+?)\s*(?:=>|:=|$|\n|⟩)", txt): bound.update(g.split())
    bound.update(re.findall(r"\b(?:have|let|obtain|set|show)\s+([\w']+)", txt))
    for dep in deps:
        rel = dep[len("IsaWitness.Std."):] if dep.startswith("IsaWitness.Std.") else dep
        s = rel.rsplit(".", 1)[-1]
        if s == own or rel not in ALL or len(idx.get(s, ())) < 2 or "." not in rel: continue
        parts = ns.split(".") if ns else []   # a name in the enclosing namespaces wins in Lean, as in v10
        if parts and ".".join(parts + [s]) in ALL: continue   # own-namespace name (often an alias of the dep)
        # not a binder (`s :`), a structure-instance field (`s :=` at line start) or a named argument
        if s in bound: continue
        txt = re.sub(rf"(?<![\w.'«]){re.escape(s)}(?![\w'.»])(?!\s*:(?!=))",
                     lambda m: m.group(0) if (m.start() > 0 and txt[m.start() - 1] == "(" and re.match(r"\s*:=", txt[m.end():]))
                     else rel, txt)
        txt = re.sub(rf"(?m)^([ \t]*){re.escape(rel)}([ \t]*(?:[\w'_]+[ \t]*)*:=)", rf"\1{s}\2", txt)
    return txt

def base_methods(txt):
    """`x.f` / `(e).f` with f a Forms-emitted method on a Base type (Prog.thenProg): dot notation resolves into
    the Base type's namespace, so call it as `(Prog.f x)` with the receiver's parentheses balanced."""
    for bns, bshort in BASE_METHODS:
        pat = re.compile(rf"\.{re.escape(bshort)}\b")
        out, pos = [], 0
        for m in pat.finditer(txt):
            i = m.start()
            if i <= pos - 1: continue
            if i > 0 and txt[i - 1] == ")":
                depth, j = 0, i - 1
                while j >= pos:
                    if txt[j] == ")": depth += 1
                    elif txt[j] == "(":
                        depth -= 1
                        if depth == 0: break
                    j -= 1
                if j < pos or depth != 0: continue
                recv = txt[j:i]
            else:
                mm = re.search(r"(?<![\w.'])[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*$", txt[pos:i])
                if not mm: continue
                j = pos + mm.start(); recv = txt[j:i]
                if recv == bns or recv.endswith("." + bns) or recv[:1].isupper() and "." not in recv: continue   # `Prog.f`: already qualified
            out.append(txt[pos:j]); out.append(f"({bns}.{bshort} {recv})"); pos = m.end()
        txt = "".join(out) + txt[pos:]
    return txt

SRP = "IsaWitness.ModelIface.ModelFacts.SailRealPow"
def sailrealpow(txt, needs=False):
    """C9: Sail's npow_eq_spec / realNpowSpec unfolding go through modsys's [F] SailRealPow (Facts class field and
    rfl equations); the declaration takes the Facts instance as a variable."""
    if not needs and not re.search(r"(?<![\w.'])(?:Model\.SailReal\.|Sail\.SailReal\.)?npow_eq_spec\b|(?<![\w.'])realNpowSpec\b", txt): return txt
    txt = re.sub(r"(?<![\w.'])(?:Model\.SailReal\.|Sail\.SailReal\.)?npow_eq_spec\b", "IsaWitness.Forms.Impl.npow_spec", txt)   # modsys 59e5ad50139 (C7): Forms-private copy
    def _rnp(m):   # in a rw list unfold the successor step only (rw fails on an absent pattern); simp takes both
        before = txt[:m.start()]; k = before.rfind("[")
        if k >= 0 and re.search(r"\b(?:rw|rewrite|rwa|erw)\s*$", before[:k]): return f"{SRP}.realNpowSpec_succ"
        return f"{SRP}.realNpowSpec_zero, {SRP}.realNpowSpec_succ"
    txt = re.sub(r"(?<![\w.'])(?:Model\.|Sail\.)?realNpowSpec(?=\s*[,\]])", _rnp, txt)
    if False:   # modsys b6d164b40ce: npow_eq_spec is a closed [F] theorem, no Facts instance
        txt = re.sub(r"(?m)^(?=(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\b)",
                     f"variable [{SRP}.Facts] in\n", txt, count=1)
    return txt

def local_std(t):
    """Printed terms name Std declarations in full (IsaWitness.Std.X); the ones Forms copies live at
    IsaWitness.Forms.Impl.X, so drop the prefix for those (Base names keep it)."""
    loc = EMITTED | LOCAL_FULL
    return re.sub(r"(?<![\w.])IsaWitness\.Std\.([\w.'«»]+)", lambda m: m.group(1) if m.group(1) in loc else m.group(0), t)

def def_text(D, n):
    d = D[n]; lv = d["lv"].strip("[]").replace(" ", "")
    us = f".{{{lv}}}" if lv else ""
    kw = "def"
    if d.get("a"):   # the probe does not record reducibility: keep the source's `abbrev` / `@[reducible]`
        cur = slice_src(d["mod"], d["a"], d["a"]); prev = slice_src(d["mod"], d["a"] - 1, d["a"] - 1) if d["a"] > 1 else ""
        attr = cur + (prev if re.fullmatch(r"\s*@\[[^\]]*\]\s*", prev) else "")
        if re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?abbrev\b", cur): kw = "abbrev"
        elif re.search(r"@\[[^\]]*\breducible\b", attr): kw = "@[reducible] def"
    t = f"{kw} {rel(pub(n))}{us} :\n    {model(d['ty'])} :=\n  {proofs(model(strip_props(d['val']))).replace(chr(10), chr(10) + '  ')}\n"
    return base_methods(local_std(t)), lv

def est_lines(D, I, n):
    if n in TH and n not in D: t = TH[n]; return t["b"] - t["a"] + 3
    if n in IND: x = IND[n]; return x["b"] - x["a"] + 3
    d = D[n]; return d["ty"].count("\n") + d["val"].count("\n") + 4

def _arg_end(t, i, base=0):
    """End index of one application argument starting at t[i] (after spaces), or -1. A newline continues
    only into a line indented deeper than `base` (the indentation of the line holding the head)."""
    n = len(t)
    while i < n:   # spaces, and newlines into a deeper-indented continuation line
        if t[i] in " \t": i += 1
        elif t[i] == "\n" and i + 1 < n and t[i + 1] in " \t":
            j = i + 1
            while j < n and t[j] in " \t": j += 1
            if j < n and t[j] in "|·": return -1
            if j - (i + 1) <= base: return -1
            i = j
        else: break
    if i >= n or t[i] in "\n)]},:|=" or t.startswith("<|", i) or t.startswith(":=", i): return -1
    if t[i] in "([{⟨":
        close = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}; depth = 0
        for j in range(i, n):
            if t[j] in "([{⟨": depth += 1
            elif t[j] in ")]}⟩":
                depth -= 1
                if depth == 0: return j + 1
        return -1
    m = re.match(r"[\w.'«»_]+", t[i:])
    if m and m.group(0) in _KW: return -1   # a tactic/term keyword starts the next step, not an argument
    return i + m.end() if m else -1

_KW = {"have", "show", "exact", "refine", "intro", "intros", "simp", "rw", "by", "fun", "let", "calc", "at", "with",
       "from", "using", "obtain", "cases", "rcases", "unfold", "split", "apply", "omega", "decide", "constructor",
       "ext", "then", "else", "if", "match", "do", "return", "where", "in", "end", "theorem", "def", "lemma",
       "namespace", "open", "instance", "abbrev", "structure", "inductive", "rfl", "trivial", "subst", "induction"}

def _drop_unused_implicit(t, names):
    for nm in names:
        if len(re.findall(rf"(?<![\w.']){re.escape(nm)}(?![\w'])", t)) != 1: continue
        t2 = re.sub(rf"\{{([^{{}}:]*?)(?<![\w']){re.escape(nm)}(?![\w'])([^{{}}:]*)\}}",
                    lambda m: "{" + " ".join((m.group(1) + " " + m.group(2)).split()) + "}", t, count=1)
        t = re.sub(r"\{\s*\}\s?", "", t2)
    return t

def drop_setregs_proof(t):
    """D623(e)/D656: Prog.setRegs is data-only (g fp k). Drop the frames-proof argument of every 4-argument
    application `setRegs g fp proof k` (also patterns `.setRegs _ _ _ k`); 3-argument uses are left alone."""
    out, pos, dropped = [], 0, set()
    for m in re.finditer(r"(?<![\w'])(?:Prog\.)?\.?setRegs\b(?!\s*\{)", t):
        if m.start() < pos: continue
        i = m.end(); ends = []
        ls = t.rfind("\n", 0, m.start()) + 1; base = len(t[ls:m.start()]) - len(t[ls:m.start()].lstrip(" \t"))
        for _ in range(4):
            e = _arg_end(t, i, base)
            if e < 0: break
            ends.append((i, e)); i = e
        if len(ends) == 4 or (len(ends) == 3 and re.match(r"\s*<\|", t[ends[2][1]:])):
            s3, e3 = ends[2]
            a3 = t[s3:e3].strip()
            if re.fullmatch(r"[a-z][\w']*", a3): dropped.add(a3)
            out.append(t[pos:s3]); pos = e3
    out.append(t[pos:])
    return _drop_unused_implicit("".join(out), dropped)

def _in_by(pre):
    st = []
    for i, ch in enumerate(pre):
        if ch == "(": st.append(pre.startswith("(by ", i))
        elif ch == ")" and st: st.pop()
    return any(st)

def wrap(text, width=100):
    out = []
    for ln in text.split("\n"):
        while len(ln) > width:
            ind = len(ln) - len(ln.lstrip()) + 4
            cut = ln.rfind(" ", ind, width)
            c2 = cut   # prefer a cut outside `{ ... }` (structure-instance fields must stay aligned)
            while c2 > ind and ln[:c2].count("{") > ln[:c2].count("}"): c2 = ln.rfind(" ", ind, c2)
            if c2 > ind: cut = c2
            else:   # inside `{ ... }`: cut after a field's comma, so the next field starts the line
                cc = ln.rfind(", ", ind, width)
                if cc > ind: cut = cc + 1
            c3 = cut   # prefer a cut outside a term-level `(by ...)` (its tactic block is layout-sensitive)
            while c3 > ind and _in_by(ln[:c3]): c3 = ln.rfind(" ", ind, c3)
            if c3 > ind: cut = c3
            while cut > ind and (re.search(r"(?:^|\s)(at|with|using|then|else|if|fun|by|from|in|only|·|\||<;>|:=|=>)$|;$", ln[:cut])
                                 or re.match(r"(:=|=>|\)|\]|\}|,)", ln[cut + 1:])
                                 or re.search(r"(?:^|\s)\|\s(?:(?!=>).)*$", ln[:cut])):   # inside `| pat .. =>`
                cut = ln.rfind(" ", ind, cut)
            if cut <= ind: break
            nind = ind
            if ln[:cut].count("{") > ln[:cut].count("}") and ln[:cut].rstrip().endswith(","):   # next field aligns
                depth, j = 0, cut - 1
                while j >= 0:
                    if ln[j] == "}": depth += 1
                    elif ln[j] == "{":
                        if depth == 0: break
                        depth -= 1
                    j -= 1
                mf = re.match(r"\{\s*(?:[^{}]*?\swith\s+)?", ln[j:cut])
                if j >= 0 and mf: nind = j + mf.end()
            elif ln[:cut].count("{") > ln[:cut].count("}"):   # mid-field: deeper than the field column
                depth, j = 0, cut - 1
                while j >= 0:
                    if ln[j] == "}": depth += 1
                    elif ln[j] == "{":
                        if depth == 0: break
                        depth -= 1
                    j -= 1
                mf = re.match(r"\{\s*(?:[^{}]*?\swith\s+)?", ln[j:cut])
                if j >= 0 and mf: nind = max(ind, j + mf.end() + 2)
            elif re.match(r"\s*[\w']+\s*:=", ln) and ln[:cut].count("}") <= ln[:cut].count("{") and "{" not in ln[:cut] \
                    and re.search(r",\s*$", ln[:cut]):
                nind = ind - 4   # a field line of a multi-line `{ .. }`: the next field keeps the column
            bars = [m.start() for m in re.finditer(r"(?:^|\s)\|\s", ln[:cut])]
            if bars and "=>" in ln[bars[-1]:cut]:   # inside a match alternative's tactic: leave the line long (C6)
                break
            out.append(ln[:cut]); ln = " " * nind + ln[cut + 1:]
        out.append(ln)
    return "\n".join(out)

_KINDS = None
def precise_kinds(form):
    """D706: raiseKinds exactly as burn-5's rk_walk dump (KINDS.tsv: form TAB comma-separated RaiseKind
    constructors); the same walk then checks them. A form missing from the dump fails generation."""
    global _KINDS
    if _KINDS is None:
        _KINDS = {}
        for ln in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "KINDS.tsv")):
            f, _, ks = ln.rstrip("\n").partition("\t")
            if f and f != "form": _KINDS[f] = [k for k in ks.split(",") if k]
    k = form[len("IsaWitness.Std."):] if form.startswith("IsaWitness.Std.") else form
    if k not in _KINDS: raise SystemExit(f"D706: no rk_walk kinds for {form}")
    return _KINDS[k]

def data_text(a, e, form):
    a = [" ".join(x.split()) if isinstance(x, str) else x for x in a]
    _, Fl, enc, _, _, _, cs, _, _, rd, _, law = a[:12]
    _, _, wr, _, ca, _, ch, _, ra, _, rk, _, iv, _ = e[:14]
    ks = precise_kinds(form)
    rk = "[" + ", ".join(f"RaiseKind.{k}" for k in ks) + "]"
    if not ks: ra = "false"   # no raising head reached: raises_ok is then NoRaise (burn-5's 11 + the 95)
    return (f"  Fields := {model(Fl)}\n  encode := {model(enc)}\n  cases := {model(cs)}\n  reads := {model(rd)}\n"
            f"  lawful := {law}\n  writes := {model(wr)}\n  calls := {model(ca)}\n  choices := {model(ch)}\n"
            f"  raises := {ra}\n  raiseKinds := {model(rk)}\n  invisible := {model(iv)}\n")

BASE_ALWAYS = ["FormValid", "Features", "Readiness", "Regime", "EndOfDecode", "MemCall", "Run"]
def base_imports(D, names, text=""):
    """Landed Base modules (all small) plus the ModelIface.Decode modules the text uses."""
    out = {f"{NEWBASE_MOD}.{s}" for s in BASE_ALWAYS if os.path.exists(os.path.join(NEWBASE, s + ".lean"))}
    for n in names:
        for d in (D[n]["deps"] if n in D else IND.get(n, {}).get("deps", [])):
            h = new_home(D.get(d, {}).get("mod", "") or IND.get(d, {}).get("mod", ""))
            if h: out.add(h)
    if SRP in text: out.add("IsaWitness.ModelIface.Core.Interface.ModelFacts.SailRealPow")
    if re.search(r"\bBitMasks\.", text) and os.path.exists(os.path.join(NEWDECODE, "BitMasks.lean")):
        out.add("IsaWitness.ModelIface.Decode.Interface.BitMasks")
    return sorted(out)

def emit(D, I, F, names, forms, module, imports):
    lines = ["module", "public import IsaWitness.ModelIface.Core.Interface.Model"]
    if os.path.exists(os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(NEWBASE)))),
                                   "IsaWitness/ModelIface/Core/Interface/Model/Add2.olean")):
        lines.append("public import IsaWitness.ModelIface.Core.Interface.Model.Add2")   # names added after land 1
    BASEIMP_POS = len(lines)
    lines += [f"public import {m}" for m in imports]
    lines += ["", f"/-! Forms Data (private, D585), generated by tools/forms/gen_forms_all.py. -/", "",
              "@[expose] public noncomputable section", "open IsaWitness.Std IsaWitness.ModelIface",
              "set_option autoImplicit false", "set_option linter.unusedVariables false", "",
              "namespace IsaWitness.Forms.Impl", ""]
    upos, univ = len(lines), set()
    for n in names:
        if n in IND: lines.append(ind_text(n))
        elif is_rec(D, n) or (n in TH and n not in D):
            t = src_text(D, n)
            for tac in tactics_needed(t):
                if tac not in TACTIC_HOME:
                    lines.append(tactic_text(tac, module))
                    if "public meta import Lean.Elab.Tactic" not in lines: lines.insert(1, "public meta import Lean.Elab.Tactic")
                elif TACTIC_HOME[tac] != module and f"public import {TACTIC_HOME[tac]}" not in lines:
                    lines.insert(3, f"public import {TACTIC_HOME[tac]}")
            lines.append(t)
        else:
            t, lv = def_text(D, n); lines.append(t)
            if lv: univ.update(lv.split(","))
    if univ: lines.insert(upos, "universe " + " ".join(sorted(univ)) + "\n")
    for s, a in forms:
        form = s.rsplit(".", 1)[0]; e = F.get(form)
        if not e or len(a) < 12: continue
        body = data_text(a, e, form)
        lines.append(f"def {rel(form)}.data : FormData {model(a[0])} where\n" + body)
    if any("IsaWitness.Forms.Impl.npow_spec" in l for l in lines):
        i = lines.index("namespace IsaWitness.Forms.Impl")
        lines.insert(i + 1, "\n/-- Sail's `npow_eq_spec`, cited as a term (C9; C7 keeps it out of [F], modsys 59e5ad50139). -/\n"
                     "private theorem npow_spec {R : Type} [Sail.SailReal R] (x : R) (n : Nat) :\n"
                     "    Sail.SailReal.npow x n = Sail.realNpowSpec Sail.SailReal.mul Sail.SailReal.one x n :=\n"
                     "  Sail.SailReal.npow_eq_spec x n\n")
    lines.append("end IsaWitness.Forms.Impl\n")
    body = "\n".join(lines)
    bi = [m for m in base_imports(D, list(names), body) if f"public import {m}" not in lines]
    for m in reversed(bi): lines.insert(1, f"public import {m}")
    if any(m.startswith("IsaWitness.ModelIface.Decode.") for m in bi):
        k = lines.index("open IsaWitness.Std IsaWitness.ModelIface")
        lines[k] = "open IsaWitness.Std IsaWitness.ModelIface IsaWitness.ModelIface.Decode"
    if OPENED:   # register opened namespaces up front (a namespace exists once a block names it)
        lines.insert(upos, "".join(f"namespace {x}\nend {x}\n" for x in sorted(OPENED)))
        OPENED.clear()
    return wrap(drop_setregs_proof("\n".join(lines)))
