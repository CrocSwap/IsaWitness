#!/usr/bin/env python3
"""Generate ModelIface.Core [F] ModelFacts (D617): one Prop-valued class per Core.P defining module, whose
fields restate verbatim the Core.P theorems that Arch and Step cite, plus the [X] instances.

Inputs (tree only, so C11 can regenerate):
  tools/modeliface_model/modelfacts.tsv  name<TAB>defining_module (v10 IsaWitness.Std.* path)
  IsaWitness/ModelIface/Core/P/**        the theorem sources (Core.P.X = v10 IsaWitness.Std.X)
Outputs ($RW_GEN_OUT or the tree):
  IsaWitness/ModelIface/Core/Interface/ModelFacts/<X>.lean   class ModelFacts.<X> : Prop
  IsaWitness/ModelIface/Core/Export/ModelFacts.lean          instance per class, from Core.P
  tools/modeliface_model/modelfacts-fields.tsv               v10 name -> class, field (for consumer shims)
Each field keeps the theorem's file context: its namespace, the file's `open`s, and the section variables
its statement mentions (as Lean includes them). Field name = v10 short name with '.' -> '_'.
Usage: gen_modelfacts.py <repo>
"""
import os, re, sys
from pathlib import Path

repo = Path(sys.argv[1])
OUT = Path(os.environ.get("RW_GEN_OUT") or repo)
# D695 parameters (runtime-arch, for ArchFacts D693/D694). Defaults reproduce the ModelFacts output byte for byte.
E = os.environ.get
SRC_REL = E("MF_SRC", "IsaWitness/ModelIface/Core/P")                    # theorem sources (private tree)
SRC_MOD = SRC_REL.replace("/", ".") + "."
V10_PFX = E("MF_V10_PREFIX", "IsaWitness.Std.")                            # v10 defining-module prefix of rel
# MF_SRC_MAP="v10prefix=relprefix;...": extra v10 prefixes whose modules live under MF_SRC at relprefix
# (consumer LeakFacts: "IsaWitness.Std.Cycle.Proof.=Pilot."). MF_V10_PREFIX maps to "" as before.
SRC_MAP = [(V10_PFX, "")] + [tuple(x.split("=", 1)) for x in E("MF_SRC_MAP", "").split(";") if "=" in x]


def to_rel(mod):
    """The rel (path under MF_SRC, dotted) of a v10 defining module, or None if no prefix matches."""
    for pf, rp in sorted(SRC_MAP, key=lambda x: -len(x[0])):
        if mod.startswith(pf):
            return rp + mod[len(pf):]
    return None


def to_v10(rel):
    """Inverse of to_rel (the longest relprefix wins)."""
    for pf, rp in sorted(SRC_MAP, key=lambda x: -len(x[1])):
        if rel.startswith(rp):
            return pf + rel[len(rp):]
    return V10_PFX + rel
IFACE = E("MF_IFACE", "IsaWitness/ModelIface/Core/Interface/ModelFacts")   # [F] class modules
IFACE_MOD = IFACE.replace("/", ".")


def interface_path(mod):
    """D3100 moved the Core ModelFacts files. Preserve class names and import order."""
    if mod.startswith("IsaWitness.ModelIface.Core.Interface.ModelFacts."):
        return mod.replace(".Internal.", ".")
    return mod


CLS_PFX = E("MF_CLASS_PREFIX", "IsaWitness.ModelIface.ModelFacts.")
DEFS_REL = E("MF_DEFS", "IsaWitness/ModelIface/Core/Interface/ModelDefs")  # [F] defs mirror (<rel>.lean)
DEFS_MOD = DEFS_REL.replace("/", ".")
EXPORT = E("MF_EXPORT", "IsaWitness/ModelIface/Core/Export/ModelFacts.lean")
EXPORT_MOD = EXPORT[:-5].replace("/", ".")
TOOLIN = E("MF_TOOLIN", "tools/modeliface_model")                          # tools-map.tsv, umbrella-extra.tsv
LIST = E("MF_LIST", TOOLIN + "/modelfacts.tsv")
TOOLOUT = E("MF_TOOLOUT", "tools/modeliface_model")
STEM = E("MF_STEM", "modelfacts")
GEN = E("MF_GEN_NAME", "gen_modelfacts.py")
EXTRA_NS = [d for d in E("MF_NS_DIRS", "").split(",") if d]
# D664 pattern (FrameFacts L): the class takes the consumers' umbrella instance as a parameter instead of every field
# binding it; e.g. MF_CLASS_PARAM="[hMF : IsaWitness.ModelIface.ModelFacts.ForArch]". Empty: today's output.
CLASS_PARAM = E("MF_CLASS_PARAM", "")
PARAM_NAME = re.match(r"^\s*[\[({]\s*([\w']+)\s*:", CLASS_PARAM).group(1) if CLASS_PARAM else None
# Imports dropped from [F] class modules (regex on module names), e.g. tooling [T] the sources import.
IMPORT_DROP = re.compile(E("MF_IMPORT_DROP")) if E("MF_IMPORT_DROP") else None
PARAM_POS = {}                                                             # class -> {field: index of the param}                # more [F] dirs for namespace lookup
P = repo / SRC_REL
TOK = re.compile(r"[^\W\d][\w'!?]*")


def strip_comments(s):
    s = re.sub(r"/-.*?-/", lambda m: re.sub(r"[^\n]", " ", m.group(0)), s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)


def split_header(text):
    """text starts right after the theorem name. Return the header up to the top-level ':=' / 'where' / '|'."""
    depth, i = 0, 0
    while i < len(text):
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0:
            if text.startswith(":=", i):
                return text[:i]
            if (re.match(r"\n\s*\|", text[i:]) and not re.search(r"\b(match|fun)\b", text[:i])) \
                    or re.match(r"\swhere\b", text[i:]):
                return text[:i]
        i += 1
    raise ValueError("no ':=' after theorem header")


def binders_of(var_text):
    """`{a b : T} (C : X)` -> [(name, open, close, type)] in order."""
    out, i = [], 0
    pairs = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}
    while i < len(var_text):
        c = var_text[i]
        if c in pairs:
            depth, j = 1, i + 1
            while depth:
                if var_text[j] in pairs:
                    depth += 1
                elif var_text[j] in pairs.values():
                    depth -= 1
                j += 1
            inner = var_text[i + 1:j - 1]
            if ":" in inner and c != "[":
                names, ty = inner.split(":", 1)
                for n in names.split():
                    out.append((n, c, pairs[c], ty.strip()))
            else:                                   # instance binder, possibly anonymous
                nm = inner.split(":", 1)[0].strip() if ":" in inner else ""
                out.append((nm, c, pairs[c], inner.split(":", 1)[1].strip() if ":" in inner else inner.strip()))
            i = j
        else:
            i += 1
    return out


FRAME_CMD = re.compile(r"^(source_success_projection_frame|source_projection_frame)\s+(\S+)\s*:\s*\n?"
                       r"\s*\(fun\s+(.*?)\s*=>\s*(.*?)\)\s*using\s+(\S+)[ \t]*$", re.M | re.S)


def desugar_frame_commands(src):
    """Core.Tools frame commands declare theorems (ProjectionFrame: `∀ binders, SuccessFrame.Preserves
    proj body`, or ObservationFrame for the all-results form); restate each as a theorem line."""
    def rep(m):
        kind = "SuccessFrame" if m.group(1).startswith("source_success") else "ObservationFrame"
        body = " ".join(m.group(4).split())
        return (f"theorem {m.group(2)} {' '.join(m.group(3).split())} :\n"
                f"    IsaWitness.Std.Kit.Core.{kind}.Preserves {m.group(5)} ({body}) := by\n  exact frame")
    return FRAME_CMD.sub(rep, src)


def parse_module(path):
    """Theorems of a file: short name -> (namespace, header, used variables)."""
    src = strip_comments(path.read_text())
    ns, opens, variables, thms = [], [], [], {}
    forced, pending, local_opens, scopes = set(), set(), [], []
    universes = sorted(set(re.findall(r"^\s*universe\s+([^\n]*?)(?:\s+in)?\s*$", src, re.M)))
    auto_false = bool(re.search(r"set_option autoImplicit false", src))
    lines = desugar_frame_commands(src).split("\n")
    k = 0
    while k < len(lines):
        line = lines[k]
        m = re.match(r"^namespace\s+(\S+)", line)
        if m:                                       # variables/opens are scoped to namespace/section
            scopes.append(("ns", len(variables), len(opens)))
            ns.append(m.group(1)); k += 1; continue
        m = re.match(r"^(?:noncomputable\s+)?section\b(\s+\S+)?\s*$", line)
        if m:
            scopes.append(("sec", len(variables), len(opens))); k += 1; continue
        m = re.match(r"^end\b(\s+\S+)?\s*$", line)
        if m and scopes:
            kind, nv, no = scopes.pop()
            del variables[nv:]; del opens[no:]
            if kind == "ns" and ns:
                ns.pop()
            k += 1; continue
        m = re.match(r"^\s*open\s+(.*?)\s+in\s*$", line)
        if m:                                       # `open X in` scopes over the next declaration only
            local_opens.append(m.group(1).strip()); k += 1; continue
        m = re.match(r"^(\s*)open\s+(.*)$", line)
        if m and not line.rstrip().endswith(" in"):
            text = m.group(2).strip()
            while k + 1 < len(lines) and re.match(r"^\s{2,}\S", lines[k + 1]) and not text.endswith(")"):
                k += 1; text += " " + lines[k].strip()
            opens.append(text); k += 1; continue
        m = re.match(r"^\s*include\s+(.*?)(\s+in)?\s*$", line)
        if m:
            (pending if m.group(2) else forced).update(m.group(1).split()); k += 1; continue
        m = re.match(r"^\s*variable\s+(.*)$", line)
        if m:
            text = m.group(1)
            while k + 1 < len(lines) and lines[k + 1].startswith("    "):
                k += 1; text += " " + lines[k].strip()
            variables += binders_of(text); k += 1; continue
        if re.match(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(def|abbrev|lemma|instance)\b",
                    line):
            pending.clear()
        m = re.match(r"^(?:@\[[^\]]*\]\s*)*(?:(?:public|protected|nonrec)\s+)*theorem\s+(\S+)", line)
        if m:
            name = m.group(1).replace("«", "").replace("»", "")   # ModelGen.«run_X» is ModelGen.run_X
            rest = line[m.end():] + "\n" + "\n".join(lines[k + 1:k + 200])
            raw = split_header(rest)
            hdr = (raw, m.end())
            used = set(TOK.findall(raw)) | forced | pending
            # A section variable the theorem rebinds in its own leading binders is not free in the
            # statement, so Lean does not include it (MpamEL0 `effEL_cases (r : Regs)` under `variable (r)`).
            used -= leading_binder_names(raw) - forced - pending
            pending.clear()
            inc, changed = [], True
            names = {v[0] for v in variables}
            while changed:                          # close over variables mentioned in included types
                changed = False
                for v in variables:
                    if v not in inc and (v[0] in used or (v[1] == "[" and set(TOK.findall(v[3])) & names
                                                          and set(TOK.findall(v[3])) & names <= used)):
                        inc.append(v); used |= set(TOK.findall(v[3])); changed = True
            inc = [v for v in variables if v in inc]
            thms[name] = (".".join(ns), hdr, inc, list(opens) + local_opens, universes, auto_false)
            local_opens = []
        k += 1
    return thms


def leading_binder_names(raw):
    """Names bound by the bracketed binders before a theorem's main colon."""
    out, i, pairs = set(), 0, {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}
    while True:
        while i < len(raw) and raw[i].isspace():
            i += 1
        if i >= len(raw) or raw[i] not in pairs:
            return out
        op, depth, j = raw[i], 0, i
        while j < len(raw):
            if raw[j] in pairs: depth += 1
            elif raw[j] in pairs.values(): depth -= 1
            if depth == 0: break
            j += 1
        grp = raw[i + 1:j]
        if op != "[" and ":" in grp:
            out |= set(TOK.findall(grp.split(":", 1)[0]))
        i = j + 1


def field_lines(fname, hdr, inc):
    """The field, keeping the statement's original line layout (do/match/structure instances are
    layout-sensitive): binders on the first line(s), the type re-indented relative to its own lines."""
    raw, col0 = hdr
    pre = " ".join(f"{o}{n + ' : ' if n else ''}{t}{c}" for n, o, c, t in inc)
    depth, i = 0, 0
    while i < len(raw):
        if raw[i] in "([{⦃⟨":
            depth += 1
        elif raw[i] in ")]}⦄⟩":
            depth -= 1
        elif depth == 0 and raw[i] == ":" and not raw.startswith(":=", i):
            break
        i += 1
    binders = " ".join(raw[:i].split())
    allb = " ".join(x for x in (pre, binders) if x)
    tlines, pos = [], i + 1
    first = True
    for n, ln in enumerate(raw[pos:].split("\n")):
        if n == 0:
            line_start = raw.rfind("\n", 0, pos) + 1
            col = (col0 if line_start == 0 else 0) + (pos - line_start)
            txt = ln.lstrip(); col += len(ln) - len(txt)
        else:
            txt = ln.lstrip(); col = len(ln) - len(txt)
        if txt.strip():
            tlines.append((col, txt.rstrip()))
    base = min(c for c, _ in tlines)
    out = wrap(f"{fname} : ∀ {allb}," if allb else f"{fname} :", "  ")
    # The first type line starts at the field indent even when the source put it after long binders
    # (a column beyond its continuation lines); continuations then keep their relative layout, two
    # deeper than the field. Output must not depend on where the source wrapped (C6 rewraps).
    moved = len(tlines) > 1 and tlines[0][0] > min(c for c, _ in tlines[1:])
    base_c = min(c for c, _ in tlines[1:]) if moved else base
    for k, (c, t) in enumerate(tlines):
        ind = " " * (6 if k == 0 else (8 + c - base_c if moved else 6 + c - base))
        out += [ind + t] if len(ind + t) <= 100 else wrap(t, ind)
    return out


def fit100(lines):
    """C6: no generated line over 100 columns. Breaks a field/binder line at the last space before
    column 100 (continuation 4 deeper than the field, 6 for a 2-indented field), a `class X : Prop
    where` header before `Prop`, an umbrella field `f : T` before T, and doc text anywhere."""
    out = []
    for line in lines:
        while len(line) > 100:
            ind = len(line) - len(line.lstrip())
            m = re.match(r"^(class \S+ :) (Prop where)$", line)
            if m:
                out.append(m.group(1)); line = "    " + m.group(2); continue
            m = re.match(r"^(  \w+ :) (\S+)$", line)
            if m:
                out.append(m.group(1)); line = "      " + m.group(2); continue
            cut = line.rfind(" ", ind + 8, 100)
            if cut < 0:
                break
            out.append(line[:cut]); line = " " * (6 if ind == 2 else 2 if ind == 0 and line.startswith("attribute ") else ind if ind == 0 else ind + 4) + line[cut + 1:]
        out.append(line)
    return out


def wrap(text, indent):
    """Break a long field line at spaces (outside nothing smart: continuation lines get deeper indent)."""
    out, cur = [], indent
    for w in text.split(" "):
        if len(cur) + len(w) + 1 > 100 and cur.strip():
            out.append(cur.rstrip()); cur = indent + "    "
        cur += w + " "
    out.append(cur.rstrip())
    return out


F_NS = set()
_ns_dirs = [repo / "IsaWitness/ModelIface/Core/Interface", repo / "IsaWitness/Base"] + [repo / d for d in EXTRA_NS]
if os.environ.get("MF_TOOLS_SRC"):
    _ns_dirs.append(Path(os.environ["MF_TOOLS_SRC"]))   # Core.Tools ([T]) namespaces may be opened too
for d in _ns_dirs:
    for f in d.rglob("*.lean") if d.is_dir() else []:
        if (repo / IFACE) in f.parents:             # never our own output: a rerun must not read it
            continue
        t = strip_comments(f.read_text())
        stack = []
        for line in t.split("\n"):
            m = re.match(r"^namespace\s+(\S+)", line)
            if m:
                stack.append(m.group(1)); full = ".".join(stack); parts = full.split(".")
                F_NS.update(".".join(parts[:i]) for i in range(1, len(parts) + 1)); continue
            m = re.match(r"^end\s+(\S+)", line)
            if m and stack:
                stack.pop(); continue
            m = re.match(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*"
                         r"(?:def|abbrev|structure|class|inductive)\s+([\w.]+)", line)
            if m and "." in m.group(1):
                full = ".".join(stack + m.group(1).split(".")[:-1]); parts = full.split(".")
                F_NS.update(".".join(parts[:i]) for i in range(1, len(parts) + 1))
rows = [l.split("\t") for l in (repo / LIST).read_text().splitlines()[1:]
        if l.strip()]
# D826 (C2f additive): frozen snapshots <STEM>-frozen-<k>.tsv pin prior batches so adding rows to
# <STEM>.tsv emits NEW classes (.Add<k>.Facts / For<who>.Add<k>) appended after the frozen text
# instead of inserting fields inside frozen [F] declarations.
_frozen_files = sorted(
    (repo / TOOLIN).glob(f"{STEM}-frozen-*.tsv"),
    key=lambda p: int(m.group(1)) if (m := re.search(r"-frozen-(\d+)\.tsv$", p.name)) else 0,
)
LIVE_BATCH = len(_frozen_files)
frozen_batch, frozen_citer_batch = {}, {}
for _bi, _fp in enumerate(_frozen_files):
    for _ln in _fp.read_text().splitlines()[1:]:
        if not _ln.strip():
            continue
        _r = _ln.split("\t")
        if to_rel(_r[1]) is not None:
            frozen_batch.setdefault((_r[0], _r[1]), _bi)
            _cs = {c.strip() for c in re.split(r"[,+ ]", _r[2]) if c.strip()} if len(_r) > 2 else set()
            for _c in _cs:
                frozen_citer_batch.setdefault((_r[0], _r[1], _c), _bi)

want, citers, UNIV = {}, {}, {}
for r in rows:
    if to_rel(r[1]) is not None:
        if r[0] not in want.setdefault(r[1], []):
            want[r[1]].append(r[0])
        _cs = {c.strip() for c in re.split(r"[,+ ]", r[2]) if c.strip()} if len(r) > 2 else set()
        citers.setdefault(r[0], set()).update(_cs)
fields_tsv, classes, missing = ["v10_name\tclass\tfield"], [], []
class_batch, class_mod = {}, {}
# DEV-ONLY (D623): Core.P modules whose defs are held out of ModelDefs; a class whose import closure reaches
# one cannot be [F] yet, so it is listed in modelfacts-pending.tsv instead of generated.
PENDING = {l.strip() for l in os.environ.get("MF_PENDING", "").split(",") if l.strip()}
pending_rows = ["class\tblocked_by\tfields"]
_held = {}


def held_defs(r):
    """Short names of the defs declared in Core.P module r (and r.Defs): held out of ModelDefs (D623)."""
    if r not in _held:
        out = set()
        for f in (P / (r.replace(".", "/") + ".lean"), P / (r.replace(".", "/") + "/Defs.lean")):
            if f.is_file():
                out |= {m.split(".")[-1] for m in re.findall(
                    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*"
                    r"(?:def|abbrev|structure|inductive|class)\s+([\w.']+)", f.read_text(), re.M)}
        _held[r] = out
    return _held[r]
# D651: facts proved in Core.Tools helpers ([T], model tooling) are cited from Tools by ModelIface
# consumers directly, not through a ModelFacts class (tools/modeliface_model/tools-map.tsv).
TOOLS_RELS, in_tools = {}, []
_tm = repo / TOOLIN / "tools-map.tsv"
if _tm.is_file():
    for _ln in _tm.read_text().splitlines()[1:]:
        _old, _new = _ln.split("\t")
        if ".Core.P." in _old:
            TOOLS_RELS[_old.split(".Core.P.", 1)[1]] = _new
# Single theorems the D665 tactic split moved from Core.P into Core.Tools.Helpers with their macros
# (tactic_split.py SPLIT_EXTRA, e.g. jpG): env MF_TOOLS_NAMES="<v10 name>=<Tools module>,...".
TOOLS_NAMES = dict(x.split("=", 1) for x in os.environ.get("MF_TOOLS_NAMES", "").split(",") if "=" in x)
for mod in sorted(want):
    n_cls, n_fld = len(classes), len(fields_tsv)
    rel = to_rel(mod)
    src = P / (rel.replace(".", "/") + ".lean")
    if not src.is_file() and rel in TOOLS_RELS:
        in_tools += [(n, TOOLS_RELS[rel]) for n in want[mod]]; continue
    if not src.is_file():
        missing += [(n, "no source " + str(src.relative_to(repo))) for n in want[mod]]; continue
    thms = parse_module(src)
    for _pp in sorted(src.with_suffix("").glob("Part*.lean")):   # D705 splits: theorems moved to Part<i>
        for _k, _v in parse_module(_pp).items():
            thms.setdefault(_k, _v)
    cls = CLS_PFX + rel + ".Facts"   # not the bare short name: it would shadow
    body, by_batch = [], {}
    for full in sorted(want[mod]):
        hit = [(s, t) for s, t in thms.items() if (t[0] + "." + s if t[0] else s) == full]
        if not hit and full in TOOLS_NAMES:
            in_tools.append((full, TOOLS_NAMES[full])); continue
        if not hit:
            missing.append((full, "not a theorem in " + str(src.relative_to(repo)))); continue
        s, (nsx, hdr, inc, opens, univs, auto_false) = hit[0]
        b = frozen_batch.get((full, mod), LIVE_BATCH)
        by_batch.setdefault(b, {}).setdefault(
            (nsx, tuple(opens), tuple(univs), auto_false), []
        ).append((s.replace(".", "_"), (hdr, inc), full))
    if not by_batch:
        continue
    has_b0 = 0 in by_batch
    for b in sorted(by_batch):
        by_ns = by_batch[b]
        cls_b = cls if (b == 0 or not has_b0) else f"{CLS_PFX}{rel}.Add{b}.Facts"
        ctxs = sorted(by_ns)
        for idx, (nsx, opens, univs, auto_false) in enumerate(ctxs):
            key = (nsx, opens, univs, auto_false)
            toks = set()
            for _, (hdr, inc), _ in by_ns[key]:
                toks |= set(TOK.findall(hdr[0])) | {t for v in inc for t in TOK.findall(v[3])}
            cname = cls_b if len(ctxs) == 1 else f"{cls_b}.Part{idx}"
            classes.append((cname, rel, [(f, full) for f, _, full in by_ns[key]]))
            class_batch[cname] = b
            class_mod[cname] = mod
            if nsx:
                body.append(f"namespace {nsx}")
            for o in opens:
                m2 = re.match(r"^(\S+)\s*\(([^)]*)\)\s*$", o)
                if m2:                                  # selective open: keep only names the fields use
                    keep = [x for x in m2.group(2).split() if x in toks]
                    if keep:
                        body.append(f"open {m2.group(1)} ({' '.join(keep)})")
                    continue
                if "(" in o or "hiding" in o or "renaming" in o:
                    body.append(f"open {o}"); continue
                pre = nsx.split(".") if nsx else []
                nss = [x for x in o.split() if x.split(".")[0] in ("Sail", "ArmFull") or x in F_NS
                       or any(".".join(pre[:i] + [x]) in F_NS for i in range(1, len(pre) + 1))]
                for i in range(0, len(nss), 3):
                    body.append("open " + " ".join(nss[i:i + 3]))
            for u in univs:
                body.append(f"universe {u}")
            body.append(f"set_option autoImplicit {'false' if auto_false else 'true'} in")
            body.append(f"/-- Facts restated from `{SRC_MOD.split('ModelIface.', 1)[-1]}{rel}` (verbatim statements). -/")
            body.append(f"class _root_.{cname} {CLASS_PARAM} : Prop where" if CLASS_PARAM else
                        f"class _root_.{cname} : Prop where")
            fl, nu = [], [0]
            def fresh(m):                               # a Prop class field cannot have `Sort _`: name it
                nu[0] += 1
                return f"{m.group(1)} u_mf{nu[0]}"
            for f, (hdr, inc), full in by_ns[key]:
                if PARAM_NAME:                          # the class parameter, not a field binder
                    pos = [i for i, v in enumerate(inc) if v[0] == PARAM_NAME]
                    PARAM_POS.setdefault(cname, {})[f] = (pos[0] if pos else None, [v for v in inc[:pos[0]]] if pos else [])
                    inc = [v for v in inc if v[0] != PARAM_NAME]
                fl += [re.sub(r"\b(Sort|Type) _", fresh, x) for x in field_lines(f, hdr, inc)]
                fields_tsv.append(f"{full}\t{cname}\t{f}")
            UNIV[cname] = nu[0]
            if nu[0]:
                body.insert(len(body) - 2, "universe " + " ".join(f"u_mf{i}" for i in range(1, nu[0] + 1)))
            body += fl
            if nsx:
                body.append(f"end {nsx}")
            body.append("")
    def defs_of(r):
        return (repo / f"{DEFS_REL}/{r.replace('.', '/')}.lean").is_file()
    imports, seen, todo = ["IsaWitness.ModelIface.Core.Interface.S1"], set(), [rel]
    while todo:                                 # [F] closure of the source's imports, through Core.P
        r = todo.pop()
        if r in seen:
            continue
        seen.add(r)
        if defs_of(r):
            imports.append(f"{DEFS_MOD}.{r}")
        f2 = P / (r.replace(".", "/") + ".lean")
        if not f2.is_file():
            continue
        for m in re.findall(r"^(?:public )?(?:meta )?import\s+(\S+)", f2.read_text(), re.M):
            if m.startswith(SRC_MOD):
                todo.append(m[len(SRC_MOD):])
            elif not m.startswith(("Lean", "Init")):
                imports.append(m)
    ftoks = set(TOK.findall(" ".join(body)))
    hit = sorted(r for r in seen & PENDING if ftoks & held_defs(r))
    if hit:
        for cname, _, fs in classes[n_cls:]:
            pending_rows.append(f"{cname}\t{','.join(hit)}\t{len(fs)}")
        del classes[n_cls:]; del fields_tsv[n_fld:]
        continue
    imports = [m for m in imports if not any(m.endswith("ModelDefs." + r) for r in PENDING)]
    if IMPORT_DROP:
        imports = [m for m in imports if not IMPORT_DROP.search(m)]
    head = ["module"] + [f"public import {m}" for m in dict.fromkeys(imports)] + [
        "@[expose] public section", "/-!", f"# {IFACE_MOD}.{rel}", "",
        f"[F], D617; GENERATED by `tools/modeliface_model/{GEN}`. Do not edit.", "-/",
        ""]
    out = OUT / (interface_path(f"{IFACE_MOD}.{rel}").replace(".", "/") + ".lean")
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text("\n".join(fit100(head + body)))


def export_import(mod):
    keyword = "import" if "Internal" in mod.split(".") else "public import"
    return f"{keyword} {interface_path(mod)}"


exp = ["module"] + sorted({export_import(SRC_MOD + rel) for _, rel, _ in classes}) + \
    [export_import(m) for m in sorted({f"{IFACE_MOD}.{rel}" for _, rel, _ in classes})] + [
    "public section", "/-!", f"# {EXPORT_MOD}", "",
    f"[X], D617; GENERATED by `tools/modeliface_model/{GEN}`. Release uses these instances to",
    "discharge the `ModelFacts.*` hypotheses of Arch and Step.", "-/", ""]
for cname, rel, fs in classes:
    n = UNIV.get(cname, 0)
    if n:
        us = [f"u_mf{i}" for i in range(1, n + 1)]
        exp += ["universe " + " ".join(us) + " in",   # scoped: several classes may be polymorphic
                f"instance{' ' + CLASS_PARAM if CLASS_PARAM else ''} : {cname}.{{{','.join(us)}}} where"]
    else:
        exp.append(f"instance {CLASS_PARAM} : {cname} where" if CLASS_PARAM else f"instance : {cname} where")
    for f, full in fs:
        pp = PARAM_POS.get(cname, {}).get(f)
        if pp and pp[0] is not None:                # the theorem binds the class parameter itself: pass it
            pre = pp[1]                             # included variables before it, re-abstracted
            lam = " ".join(f"{o}{n}{c}" if o in "{[" else n for n, o, c, t in pre)
            args = " ".join(n for n, o, c, t in pre)
            body_ = f"@{full} {args} {PARAM_NAME}".replace("  ", " ")
            exp += wrap(f"{f} := fun {lam} => {body_}" if pre else f"{f} := {body_}", "  ")
        else:
            exp += wrap(f"{f} := @{full}", "  ")
    exp.append("")
# Consumer umbrellas (runtime-arch): one class per citing sibling, one instance-implicit field per fact class;
# its projections are instances, so `variable [ModelFacts.ForArch]` makes every cited fact class available.
# D826: partition umbrella classes by batch so frozen For<who> stays byte-identical and additive batches
# append `class For<who>.Add<b>`.
umbrellas = {}
umbrellas_b = {}
for cname, rel, fs in classes:
    mod_c = class_mod[cname]
    cb0 = class_batch[cname]
    for who in sorted({c for _, full in fs for c in citers.get(full, set())}):
        umbrellas.setdefault(who, []).append((cname, rel))
        c_min = min(frozen_citer_batch.get((full, mod_c, who), LIVE_BATCH)
                    for _, full in fs if who in citers.get(full, set()))
        ub = max(cb0, c_min)
        umbrellas_b.setdefault(who, {}).setdefault(ub, []).append((cname, rel))
# Extra generated classes for an umbrella, beyond its citers (runtime-arch 11:05Z: classes whose fields
# Arch-used Core.Tools.Helpers tactics quote). Env MF_UMB_ADD="Arch:Model.Closure.CS,Model.Closure.RL".
for _spec in [x for x in os.environ.get("MF_UMB_ADD", "").split(";") if x.strip()]:
    _who, _rels = _spec.split(":", 1)
    for _rel in [r.strip() for r in _rels.split(",") if r.strip()]:
        _hit = [(c, r) for c, r, _ in classes if r == _rel and class_batch[c] == 0]
        if not _hit:
            _hit = [(c, r) for c, r, _ in classes if r == _rel]
        if not _hit:
            sys.exit(f"MF_UMB_ADD: no generated class for {_rel}")
        if _hit[0] not in umbrellas.setdefault(_who, []):
            umbrellas[_who].append(_hit[0])
            umbrellas_b.setdefault(_who, {}).setdefault(0, []).append(_hit[0])
def ufields(cname):
    """Umbrella fields for one fact class: (field name, class term). A universe-polymorphic class (a
    `Sort _` fact such as `jpG`) cannot sit in a Prop field unapplied, so it is bundled at levels 0 and 1."""
    base = cname[len(CLS_PFX):].removesuffix(".Facts").replace(".", "_")
    n = UNIV.get(cname, 0)
    if not n:
        return [(base, cname)]
    return [(f"{base}_u{L}", f"{cname}.{{{','.join([str(L)] * n)}}}") for L in (0, 1)]


# Hand-listed extra umbrella fields (D661): Prop classes declared beside data-only builders in ModelDefs,
# whose instances Core.P proves. tools/modeliface_model/umbrella-extra.tsv:
# umbrella <TAB> field <TAB> class <TAB> [F] module declaring it <TAB> Core.P module with the instance.
EXTRA = {}
_ue = repo / TOOLIN / "umbrella-extra.tsv"
if _ue.is_file():
    for _ln in _ue.read_text().splitlines():
        if _ln.strip() and not _ln.startswith("#"):
            _w, _f, _c, _m, _p = _ln.split("\t")
            EXTRA.setdefault(_w, []).append((_f, _c, _m, _p))
for who, ubatches in sorted(umbrellas_b.items()):
    uname = f"{CLS_PFX}For{who}"
    has_u0 = 0 in ubatches
    imps_ordered = []
    for ub in sorted(ubatches):
        u_imps = {f"public import {IFACE_MOD}.{rel}" for _, rel in ubatches[ub]}
        if ub == 0:
            u_imps |= {f"public import {m}" for _, _, m, _ in EXTRA.get(who, [])}
        for imp in sorted(u_imps):
            imp = "public import " + interface_path(imp.removeprefix("public import "))
            if imp not in imps_ordered:
                imps_ordered.append(imp)
    lines = ["module"] + imps_ordered + [
        "@[expose] public section", "/-!", f"# {uname} ([F], D617; GENERATED by {GEN})", "",
        f"Every ModelFacts class that {who} cites, bundled: `variable [{uname}]` brings them all into scope.",
        "-/"]
    exp[1:1] = [f"public import {IFACE_MOD}.For{who}"] + sorted(
        {f"import {pm}" for _, _, _, pm in EXTRA.get(who, [])})
    for ub in sorted(ubatches):
        cls_u = ubatches[ub]
        uname_b = uname if (ub == 0 or not has_u0) else f"{uname}.Add{ub}"
        fs = [x for cname, _ in cls_u for x in ufields(cname)]
        if ub == 0:
            fs += [(f, c) for f, c, _, _ in EXTRA.get(who, [])]
        lines += ["", f"class {uname_b} {CLASS_PARAM} : Prop where" if CLASS_PARAM else f"class {uname_b} : Prop where"]
        lines += [f"  {f} : {t}" for f, t in fs] + [""]
        lines += [f"attribute [instance] {uname_b}.{f}" for f, _ in fs]
        exp.append(f"instance {CLASS_PARAM} : {uname_b} where" if CLASS_PARAM else f"instance : {uname_b} where")
        exp += [f"  {f} := inferInstance" for f, _ in fs] + [""]
    o2 = OUT / IFACE / f"For{who}.lean"
    o2.parent.mkdir(parents=True, exist_ok=True)
    o2.write_text("\n".join(fit100(lines)) + "\n")
print("umbrellas", {w: len(c) for w, c in umbrellas.items()})
(OUT / EXPORT).parent.mkdir(parents=True, exist_ok=True)
(OUT / EXPORT).write_text("\n".join(fit100(exp)))
(OUT / TOOLOUT).mkdir(parents=True, exist_ok=True)
(OUT / TOOLOUT / f"{STEM}-fields.tsv").write_text("\n".join(fields_tsv) + "\n")
(OUT / TOOLOUT / f"{STEM}-pending.tsv").write_text("\n".join(pending_rows) + "\n")
print("pending (D623)", len(pending_rows) - 1)
# The declaring module of each in-tools fact: a helper may have been split (e.g. LocAlg.Copy),
# so look the short name up in the Tools sources (MF_TOOLS_SRC) when they are at hand.
_tsrc = Path(os.environ.get("MF_TOOLS_SRC", str(repo / "IsaWitness/ModelIface/Core/Tools")))
if _tsrc.is_dir():
    _decl = {}
    for _f in sorted(_tsrc.rglob("*.lean")):
        _mod = ".".join(_f.relative_to(_tsrc.parents[3]).with_suffix("").parts)
        for _m in re.finditer(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?theorem\s+(\S+)",
                              _f.read_text(), re.M):
            _decl.setdefault((_mod.rsplit(".", 1)[0], _m.group(1)), _mod)
            _decl.setdefault(("*", _m.group(1)), _mod)
    def _where(n, m):
        short = n.rsplit(".", 1)[1]
        for (base, nm), mod in _decl.items():
            if nm == short and (mod == m or mod.startswith(m + ".")):
                return mod
        return m
    in_tools = [(n, _where(n, m)) for n, m in in_tools]
(OUT / TOOLOUT / f"{STEM}-in-tools.tsv").write_text(
    "fact\ttools module\n" + "".join(f"{n}\t{m}\n" for n, m in sorted(in_tools)))
# Import map for consumer ports (consumer, D694): each v10 IsaWitness.Std.<rel> module that Core.P or
# the Tools map knows -> the rewrite modules that replace it: its ModelFacts class module, its
# ModelDefs def closure (<rel>, <rel>.Defs), and the Core.Tools modules holding its tools facts.
_src_of = {n: mod for mod, ns_ in want.items() for n in ns_}
_cls_rel = {rel for _, rel, _ in classes}
_mdroot = repo / DEFS_REL
_rels = {".".join(f.relative_to(P).with_suffix("").parts) for f in P.rglob("*.lean")} | set(TOOLS_RELS)
_imap = ["v10_module\treplacements"]
for rel in sorted(_rels):
    reps = []
    if rel in _cls_rel:
        reps.append(interface_path(f"{IFACE_MOD}.{rel}"))
    for r in (rel, rel + ".Defs"):
        if (_mdroot / (r.replace(".", "/") + ".lean")).is_file():
            reps.append(f"{DEFS_MOD}.{r}")
    if rel in TOOLS_RELS:
        reps.append(TOOLS_RELS[rel])
    reps += [m for n, m in in_tools if _src_of.get(n) == to_v10(rel)]
    if not reps:   # a v10 umbrella module that only re-exports its parts (e.g. Model.ModelGenRun)
        reps = sorted(interface_path(m) for m in (f"{IFACE_MOD}.{r}" for r in _cls_rel
                                  if r.startswith(rel + ".") and r.count(".") == rel.count(".") + 1))
    if reps:
        _imap.append(f"{to_v10(rel)}\t{','.join(dict.fromkeys(reps))}")
# v10 Kit.Tools.* / Kit.Pilot.* moved wholesale to Core.Tools (tools-map rows Core.Interface.Tools.*).
if _tm.is_file():
    for _ln in _tm.read_text().splitlines()[1:]:
        _old, _new = _ln.split("\t")
        if ".Core.Interface.Tools." in _old:
            _rest = _old.split(".Core.Interface.Tools.", 1)[1]
            _v10 = "IsaWitness.Std.Kit." + (_rest if _rest.startswith("Pilot.") else "Tools." + _rest)
            _imap.append(f"{_v10}\t{_new}")
_imap = _imap[:1] + sorted(dict.fromkeys(_imap[1:]))
(OUT / TOOLOUT / f"{STEM}-importmap.tsv").write_text("\n".join(_imap) + "\n")
(OUT / TOOLOUT / f"{STEM}-classes.txt").write_text(
    "".join(f"{c}\n" for c, _, _ in sorted(classes)))
print(f"classes {len(classes)} fields {len(fields_tsv) - 1} missing {len(missing)} in-tools {len(in_tools)}"
      f" importmap {len(_imap) - 1}")
for n, why in missing[:40]:
    print("  missing", n, "--", why)
