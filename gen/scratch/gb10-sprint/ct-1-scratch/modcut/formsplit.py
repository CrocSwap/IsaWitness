"""H6 split for Forms modules (ct-1, MODULE CUT 2026-12-11).

X.lean (mixed) -> X/Defs.lean (public definitions without proof content) + X.lean (proofs + proof-carrying
definitions), X.lean gains `public import X.Defs`, so every consumer keeps compiling.

A top-level definition moves to Defs iff (fixpoint):
  - it is not private;
  - its body has no tactic block (`by`), and no reference to a theorem name (local or from any Forms module),
    to a private name of X, or to a definition of X that stays.
Structural commands (namespace/end/section/open/set_option/variable/universe) are copied into both files.
Commands (#print, #isaw_lint, #check, attribute, example, ...) stay in X.

Usage: formsplit.py STDLIB_ROOT [--write] [--only file1,file2,...] [--report]
"""
import os
import re
import sys
import collections

ROOT = sys.argv[1]
WRITE = "--write" in sys.argv
ONLY = None
FORCE = set(sys.argv[sys.argv.index("--force") + 1].split(",")) if "--force" in sys.argv else set()
if "--only" in sys.argv:
    ONLY = set(sys.argv[sys.argv.index("--only") + 1].split(","))
FORMS = os.path.join(ROOT, sys.argv[sys.argv.index("--dir") + 1] if "--dir" in sys.argv else "IsaWitness/Std/Forms")

DEF_KW = r"(?:def|abbrev|structure|inductive|instance|opaque|class)"
THM_KW = r"(?:theorem|lemma)"
MODS = r"(?:(?:private|protected|public|noncomputable|partial|unsafe|nonrec)\s+)*"
ATTR = r"(?:@\[[^\]]*\]\s*)*"
DECL_RE = re.compile(r"^" + ATTR + MODS + r"(" + DEF_KW + "|" + THM_KW + r")\b\s*([^\s:({\[]*)")
STRUCT_RE = re.compile(r"^(namespace|end|section|public section|@\[expose\] public section|open|set_option|variable|universe|noncomputable section)\b")
CMD_RE = re.compile(r"^(#|attribute\b|example\b|mutual\b|macro\b|syntax\b|elab\b|macro_rules\b|local\b|scoped\b|deriving\b|initialize\b)")
IDENT_RE = re.compile(r"[A-Za-z_À-῿℀-⅏«][A-Za-z0-9_'!?À-῿℀-⅏».]*")


def is_start(line):
    """A top-level command starts at column 0."""
    if not line or line[0] in " \t":
        return False
    return bool(DECL_RE.match(line) or STRUCT_RE.match(line) or CMD_RE.match(line) or line.startswith(("/--", "/-!", "@["))
                or re.match(r"^(open|set_option|omit|include) .* in\s*$", line))


def chunks(lines, start):
    """Split lines[start:] into top-level items: (kind, name, text_lines)."""
    items = []
    i = start
    n = len(lines)
    pending = []  # doc comment / attribute lines attached to the next decl
    while i < n:
        line = lines[i]
        if not line.strip():
            if pending:
                pending.append(line)
            else:
                items.append(("blank", None, [line]))
            i += 1
            continue
        if line.startswith("/-!"):
            j = i
            while "-/" not in lines[j]:
                j += 1
            items.append(("moddoc", None, lines[i:j + 1]))
            i = j + 1
            continue
        if line.startswith("/--"):
            j = i
            while "-/" not in lines[j]:
                j += 1
            pending.extend(lines[i:j + 1])
            i = j + 1
            continue
        if re.match(r"^(open|set_option|omit|include) .* in\s*$", line):
            pending.append(line)
            i += 1
            continue
        if STRUCT_RE.match(line) and not re.match(r"^(open|set_option) .* in\s*$", line):
            items.append(("struct", None, pending + [line]))
            pending = []
            i += 1
            continue
        m = DECL_RE.match(line)
        if m or line.startswith("@["):
            # gather the decl text until the next top-level start
            j = i + 1
            while j < n and not is_start(lines[j]):
                j += 1
            # trailing blank lines belong to the separator
            k = j
            while k > i + 1 and not lines[k - 1].strip():
                k -= 1
            text = pending + lines[i:k]
            pending = []
            full = " ".join(text)
            mm = DECL_RE.search(" ".join(lines[i:k]))
            if not mm:
                items.append(("cmd", None, text))
            else:
                kind = "thm" if re.match(THM_KW, mm.group(1)) else "def"
                name = mm.group(2)
                private = bool(re.search(r"(^|\s)private\s", " ".join(l for l in lines[i:k] if l.strip())[:200]))
                items.append((kind + ("_priv" if private else ""), name, text))
            for b in lines[k:j]:
                items.append(("blank", None, [b]))
            i = j
            continue
        if STRUCT_RE.match(line):
            items.append(("struct", None, pending + [line]))
            pending = []
            i += 1
            continue
        # other command (possibly multi-line)
        j = i + 1
        while j < n and not is_start(lines[j]):
            j += 1
        items.append(("cmd", None, pending + lines[i:j]))
        pending = []
        i = j
    if pending:
        items.append(("cmd", None, pending))
    return items


def body_of(text):
    s = "\n".join(text)
    # strip doc comment
    s = re.sub(r"/--.*?-/", "", s, flags=re.S)
    s = re.sub(r"--[^\n]*", "", s)
    return s


def mod_of(path):
    return path[len(ROOT) + 1:-5].replace("/", ".")


def header_end(lines):
    """Index after `module` + imports (the import block)."""
    i = 0
    last = -1
    for idx, l in enumerate(lines):
        if re.match(r"^\s*(public\s+)?(meta\s+)?import\s", l) or l.strip() == "module":
            last = idx
        elif l.strip() and not l.startswith(("/-", " ", "Copyright", "-/")) and last >= 0:
            break
    return last + 1


# ---- global theorem-name index over Forms (last components) ----
files = []
for d, _, fs in os.walk(FORMS):
    for f in fs:
        if f.endswith(".lean") and not f == "Defs.lean":
            files.append(os.path.join(d, f))
files.sort()
MOD_THMS = {}
MOD_IMPORTS = {}
PARSED = {}
for p in files:
    lines = open(p).read().split("\n")
    he = header_end(lines)
    its = chunks(lines, he)
    PARSED[p] = (lines, he, its)
    m = mod_of(p)
    MOD_THMS[m] = {nm.split(".")[-1] for k, nm, _ in its if k.startswith("thm") and nm}
    MOD_IMPORTS[m] = [re.sub(r"^\s*(public\s+)?(meta\s+)?import\s+(all\s+)?", "", l).strip()
                      for l in lines[:he] if re.match(r"^\s*(public\s+)?(meta\s+)?import\s", l)]


def thm_scope(m):
    seen = set()
    st = [m]
    out = set()
    while st:
        x = st.pop()
        if x in seen or x not in MOD_THMS:
            continue
        seen.add(x)
        out |= MOD_THMS[x]
        st.extend(MOD_IMPORTS.get(x, []))
    return out


BINDER_RES = [re.compile(r"[({\[⦃]\s*([^:(){}\[\]⦃⦄]+?)\s*:"), re.compile(r"(?:fun|λ|∀|∃)\s+([^,=>:]+?)\s*(?:=>|,|:)"),
              re.compile(r"\blet\s+([A-Za-z_][A-Za-z0-9_']*)"), re.compile(r"\|\s*[^=]*?=>")]


def bound_names(b):
    out = set()
    for rx in BINDER_RES[:3]:
        for g in rx.findall(b):
            out |= set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", g))
    for arm in BINDER_RES[3].findall(b):
        out |= set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", arm))
    return out


MOD_PATH = {mod_of(p): p for p in files}
SPLITSET = None
if "--splitset" in sys.argv:
    SPLITSET = set(open(sys.argv[sys.argv.index("--splitset") + 1]).read().split())
PLAN = {}


def imported_stays(m):
    """Short names of definitions that stay in proof modules X imports (transitively, Forms only)."""
    seen = set()
    st = list(MOD_IMPORTS.get(m, []))
    out = set()
    while st:
        x = st.pop()
        if x in seen or x not in MOD_PATH:
            continue
        seen.add(x)
        its, move, _ = plan(MOD_PATH[x])
        out |= {nm.split(".")[-1] for i, (k, nm, _) in enumerate(its) if k.startswith("def") and nm and i not in move}
        st.extend(MOD_IMPORTS.get(x, []))
    return out


def kind_of(m):
    its, move, _ = plan(MOD_PATH[m])
    nd = sum(1 for k, nm, _ in its if k.startswith("def"))
    nt = sum(1 for k, nm, _ in its if k.startswith("thm"))
    if nd and nt:
        return "split" if (move and (SPLITSET is None or m in SPLITSET)) else "mixed"
    return "defonly" if nd else ("proof" if nt else "other")


def defs_imports(y):
    """What a Defs module imports in place of Forms module y."""
    if y not in MOD_PATH:
        return [y]
    k = kind_of(y)
    if k == "split":
        return [y + ".Defs"]
    if k in ("defonly", "other"):
        return [y]
    if (y + ".Defs") not in MOD_IMPORTS.get(y, []):
        return [y]  # unsplit mixed/proof module: import it as is (flagged by the layout scan)
    out = []
    for z in MOD_IMPORTS.get(y, []):
        for w in defs_imports(z):
            if w not in out:
                out.append(w)
    return out


def plan(p):
    if p in PLAN:
        return PLAN[p]
    PLAN[p] = (PARSED[p][2], set(), {})  # cycle guard
    r = plan0(p)
    PLAN[p] = r
    return r


def plan0(p):
    lines, he, its = PARSED[p]
    local_defs = collections.defaultdict(set)
    for idx, (k, nm, _) in enumerate(its):
        if k.startswith("def") and nm:
            local_defs[nm.split(".")[-1]].add(idx)
    privates = {nm.split(".")[-1] for k, nm, _ in its if k.endswith("_priv") and nm}
    THM_NAMES = thm_scope(mod_of(p))
    ISTAY = imported_stays(mod_of(p))
    move = set()
    for idx, (k, nm, t) in enumerate(its):
        if k == "def" and nm:
            move.add(idx)
    changed = True
    reasons = {}
    while changed:
        changed = False
        for idx in sorted(move):
            k, nm, t = its[idx]
            b = body_of(t)
            # body after the name
            why = None
            if nm.split(".")[-1] in FORCE:
                continue  # --force: reviewed by hand (e.g. constructor names read as theorem refs)
            if re.search(r"(^|[\s(⟨,:=])by(\s|$)", b):
                why = "tactic"
            else:
                bnd = bound_names(b)
                own = nm.split(".")[-1]
                for tok in IDENT_RE.findall(b):
                    comps = [c for c in tok.split(".") if c]
                    if comps and comps[0] in bnd:
                        comps = comps[1:]  # `x.field`: x is a bound variable
                    # every component counts: `E.total.forCarrier`, `fullExec.prog`, `PacHint.body`
                    qualified = len(comps) >= 2
                    for last in comps:
                        if last == own and not qualified:
                            continue  # self-recursion
                        if last in THM_NAMES:
                            why = "thm:" + last
                        elif last in privates:
                            why = "priv:" + last
                        elif last in ISTAY and (qualified or last not in local_defs):
                            why = "istay:" + last
                        elif last in local_defs and any(j not in move and j != idx for j in local_defs[last]):
                            why = "def:" + last
                        if why:
                            break
                    if why:
                        break
            if why:
                move.discard(idx)
                reasons[nm] = why
                changed = True
    return its, move, reasons


def render(p, its, move):
    lines, he, _ = PARSED[p]
    m = mod_of(p)
    imports = lines[:he]
    defs_out = []
    x_out = []
    # names a Defs module cannot see: theorems anywhere in scope, and definitions that stay in proof modules
    unseen = set(thm_scope(m)) | imported_stays(m) | {
        nm.split(".")[-1] for i, (k, nm, _) in enumerate(its) if k.startswith(("def", "thm")) and nm and i not in move}

    def defs_struct(line):
        mo = re.match(r"^(open\s+\S+\s*)\(([^)]*)\)\s*$", line)
        if not mo:
            return line
        keep = [n for n in mo.group(2).split() if n.split(".")[-1] not in unseen]
        return (mo.group(1) + "(" + " ".join(keep) + ")") if keep else None

    for idx, (k, nm, t) in enumerate(its):
        if k in ("struct", "blank", "moddoc"):
            x_out.extend(t)
            if k == "moddoc" and not any(x.startswith("/-!") for x in defs_out):
                defs_out.extend(["/-! Definitions of `" + m + "` (H6 split, generated by formsplit.py). -/"])
            elif k != "moddoc":
                for line in t:
                    r = defs_struct(line)
                    if r is not None:
                        defs_out.append(r)
        elif idx in move:
            defs_out.extend(t)
        else:
            x_out.extend(t)
    # imports: Defs gets X's imports (re-pointed later); X gets `public import X.Defs` after its imports
    dimports = []
    for l in imports:
        mm = re.match(r"^(\s*(?:public\s+)?(?:meta\s+)?import\s+)(all\s+)?([\w.«»]+)\s*$", l)
        if not mm:
            dimports.append(l)
            continue
        for w in defs_imports(mm.group(3)):
            line = mm.group(1) + (mm.group(2) or "") + w
            if line not in dimports:
                dimports.append(line)
    defs_text = "\n".join(dimports + [""] + defs_out)
    # `import all`: X's proofs unfold the moved bodies exactly as before (non-exposed bodies included)
    x_imports = imports + ["public import " + m + ".Defs", "import all " + m + ".Defs"]
    x_text = "\n".join(x_imports + lines[he:he] + x_out)
    defs_text = re.sub(r"\n{3,}", "\n\n", defs_text).rstrip() + "\n"
    x_text = re.sub(r"\n{3,}", "\n\n", x_text).rstrip() + "\n"
    return defs_text, x_text


stats = collections.Counter()
why_counts = collections.Counter()
for p in files:
    rel = p[len(ROOT) + 1:]
    if ONLY and rel not in ONLY and mod_of(p) not in ONLY:
        continue
    its, move, reasons = plan(p)
    ndef = sum(1 for k, nm, _ in its if k.startswith("def"))
    nthm = sum(1 for k, nm, _ in its if k.startswith("thm"))
    for v in reasons.values():
        why_counts[v.split(":")[0]] += 1
    if ndef and nthm:
        stats["mixed"] += 1
        if move:
            stats["mixed_split"] += 1
        else:
            stats["mixed_nomove"] += 1
            if "--nomove" in sys.argv:
                print("NOMOVE", mod_of(p), sorted(set(reasons.values()))[:4])
    stats["defs_total"] += ndef
    stats["defs_move"] += len(move)
    if WRITE and ndef and nthm and move and (SPLITSET is None or mod_of(p) in SPLITSET):
        defs_text, x_text = render(p, its, move)
        os.makedirs(p[:-5], exist_ok=True)
        open(os.path.join(p[:-5], "Defs.lean"), "w").write(defs_text)
        open(p, "w").write(x_text)
        stats["written"] += 1
    if "--report" in sys.argv and ONLY:
        print(rel, "defs", ndef, "thms", nthm, "move", sorted(its[i][1] for i in move), "stay", reasons)
if "--closure" in sys.argv:
    # modules whose Defs some split module's Defs would import, but that are not in SPLITSET
    need = set()
    base = SPLITSET if SPLITSET is not None else set(MOD_PATH)
    for m in sorted(base):
        if m not in MOD_PATH or kind_of(m) != "split":
            continue
        for y in MOD_IMPORTS.get(m, []):
            if y in MOD_PATH and y not in base:
                its, move, _ = plan(MOD_PATH[y])
                nd = sum(1 for k, nm, _ in its if k.startswith("def")); nt = sum(1 for k, nm, _ in its if k.startswith("thm"))
                if nd and nt and move:
                    need.add(y)
    print("CLOSURE", len(need))
    for y in sorted(need):
        print("NEED", y)
print(dict(stats))
print("stay reasons", dict(why_counts))
