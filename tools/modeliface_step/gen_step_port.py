#!/usr/bin/env python3
"""Generate IsaWitness/ModelIface/Step from the v10 sources (D612/D621/D693/D694). PORT SCRIPT (D713): its output lands as ordinary source, with no GENERATORS row; after the land the Step files are edited directly and this script retires.

Inputs (all checked in under tools/modeliface_step/):
  PORTMAP.tsv      v10_module, step_module, owner, method, v10_R6s, note   (IsaWitness/ModelIface/Step/PORTMAP.tsv)
  importmap*.tsv   v10_module, replacement modules (comma separated; '-' = drop the import); one file per source:
                   importmap-modelfacts.tsv (modsys gen_modelfacts.py output, copied verbatim), importmap-base.tsv
                   (lane-c), importmap-arch.tsv (runtime-arch), importmap-step.tsv (Step's own rows). A v10 module
                   in several files gets the union (e.g. Base defs from lane-c + its fact class from modsys).
  *-fields.tsv     v10_name, class, field: the generated field tables, verbatim (modelfacts-fields.tsv from
                   modsys, archfacts-fields.tsv from runtime-arch); one shim_fact per row
  classes.tsv      class, module[, argument]: the umbrella fact classes StepFacts holds
  archfacts-classes.txt  runtime-arch's generated class list, verbatim; each class's module follows the rule
                   ArchFacts.<X>.Facts[.PartN] -> Arch.Interface.ArchFacts.<X>, and it takes [ForArch] (passed
                   explicitly as the StepFacts field ModelFacts_ForArch)
  interface.tsv    v10_module, step_interface_module, decls: declarations MOVED to a Step [F] interface module
                   (D706: Forms-free defs that Forms private may import). cut_decls.py generates the interface
                   module; here they are removed from the ported module, which imports the interface module.
  omit.tsv         step_module, line: theorems that cite no fact (recorded, see --record)
Source: the v10 tree given by --v10 (read-only).

Per ported module (owner l6-2 by default; --owner to select):
  - imports: port modules -> Step names (modifiers kept); others via importmap.tsv; every module also imports
    Step.Shims; an import with no mapping is an error (listed, nothing written, exit 1) unless --report.
  - after the imports: `variable [StepFacts]`. Lean adds an instance variable to EVERY theorem, so each theorem
    listed in omit.tsv gets `omit [StepFacts] in` (above its doc comment / attributes): statements of fact-free
    theorems stay exactly v10's; a theorem citing a shim takes StepFacts (Step.Export supplies it). Defs never do.
  - body otherwise unchanged.
omit.tsv is recorded: compile the generated modules, then `--record LOG..` turns Lean's "automatically included
section variable(s) unused in theorem" warnings (file:line) into rows; regenerate and repeat until no warning is
left (omitting a lemma can make its users fact-free). As with
#replay_table; the requirement is only that the landed files compile warning-free (D713: no regen check).
Generated besides: Step/Shims.lean (class StepFacts holding the umbrella classes; one `shim_fact` per shims.tsv row).
Deterministic: modules in PORTMAP order, files written only when content changes.
"""
import argparse, json, os, re, sys

IMPORT = re.compile(r"^(public\s+)?(meta\s+)?import\s+(all\s+)?([\w.«»]+)\s*(--.*)?$")
SHIMS = "IsaWitness.ModelIface.Step.Shims"
FACTS = "IsaWitness.ModelIface.Step.StepFacts"
UNUSED = re.compile(r"^(.*\.lean):(\d+):\d+: warning: automatically included section variable\(s\) unused in theorem")

def decl_start(lines, i):
    """Index of the first line of the declaration whose keyword line is lines[i]: walk back over an attached
    doc comment and attribute lines."""
    j = i
    while j > 0:
        prev = lines[j - 1].strip()
        if prev.startswith("@[") or prev.startswith("attribute"):
            j -= 1
        elif prev.endswith("-/"):
            k = j - 1
            while k >= 0 and "/--" not in lines[k] and "/-!" not in lines[k] and not lines[k].lstrip().startswith("/-"):
                k -= 1
            if k < 0 or "/--" not in lines[k]:
                break                     # a plain comment, not attached
            j = k
        else:
            break
    return j

def apply_omits(text, rows):
    lines = text.split("\n")
    # rows were recorded before port_module added the noncomputable section line under the header (+1)
    shift = -1 if "noncomputable section" in lines[:40] else 0
    for ln in sorted({int(l) for l in rows}, reverse=True):
        j = decl_start(lines, ln - 1 + shift)
        ind = lines[j][: len(lines[j]) - len(lines[j].lstrip())]
        lines.insert(j, f"{ind}omit [{FACTS}] in")
    return "\n".join(lines)

def tsv(path, skip_header=True):
    rows = [l.rstrip("\n").split("\t") for l in open(path) if l.strip() and not l.startswith("#")]
    return rows[1:] if skip_header else rows

def mod_path(root, m):
    return os.path.join(root, *m.split(".")) + ".lean"

DECL_START = re.compile(r"^\s*(@\[[^\]]*\]\s*)*((private|protected|noncomputable|partial|unsafe)\s+)*"
                        r"(theorem|lemma|def|abbrev|instance|structure|inductive|class)\b")
PRIVATE = re.compile(r"^(\s*(?:@\[[^\]]*\]\s*)*)private\s+")


AUX = re.compile(r"^(match_\d+|_sparseCasesOn_\d+|eq_\d+|eq_def|proof_\d+|_unfold|induct|else_eq|_cstage\d*)$")
DECL_NAME = re.compile(r"\b(?:theorem|lemma|def|abbrev|instance|structure|inductive|class)\s+([^\s:({\[]+)")


def promote(text, names):
    """C1 (no import all): in a module that some v10 module imported with `import all`, make public exactly the
    private declarations those importers reference (c1-promote.tsv, from v10 oleans: rf/PrivRefs.lean), and expose
    its public sections, so plain `import` sees what `import all` saw. Visibility only: names, statements and proofs
    are unchanged; every line keeps its number (omit.tsv rows stay valid)."""
    roots = set()
    for n in names:                                   # aux constants (matchers, eq lemmas) promote with their root
        parts = n.split(".")
        k = next((i for i, x in enumerate(parts) if AUX.match(x)), len(parts))
        for j in range(1, k + 1): roots.add(".".join(parts[:j]))     # structure fields promote their structure
    out = []
    for ln in text.split("\n"):
        if DECL_START.match(ln) and PRIVATE.match(ln):
            m = DECL_NAME.search(ln)
            if m and any(r == m.group(1) or r.endswith("." + m.group(1)) for r in roots):
                ln = PRIVATE.sub(r"\1", ln)
        if ln.strip() == "public section": ln = ln.replace("public section", "@[expose] public section")
        out.append(ln)
    return "\n".join(out)


def wrap_app(text, width=100):
    """C6 for what wrap_proofs/wrap_long leave: break a long line at its last top-level space (outside (), [], {},
    ⟨⟩, strings and comments) past indentation+8 and within the width; continuation 4 further right (an
    application's further arguments). Lines with a comment or string literal are left alone."""
    out = []
    for ln in text.split("\n"):
        while len(ln) > width and "--" not in ln and '"' not in ln and "/-" not in ln:
            ind = len(ln) - len(ln.lstrip())
            d, cut = 0, -1
            for i, ch in enumerate(ln[:width + 1]):
                if ch in "([{⟨": d += 1
                elif ch in ")]}⟩": d -= 1
                elif ch == " " and d == 0 and i > ind + 8 and ln[i - 1] not in "(" and not ln[i + 1:].startswith((":=", "=>", "|")):
                    cut = i
            if cut < 0 or cut >= len(ln) - 1: break
            out.append(ln[:cut]); ln = " " * (ind + 4) + ln[cut + 1:]
        out.append(ln)
    return "\n".join(out)


def wrap_lists(text, width=100):
    """C6: break a long line after the last ', ' inside a [...] list (simp/rw lemma lists, list literals) within the
    width; continuation aligned one past the list's '['. Lines with a comment or string literal are left alone."""
    out = []
    for ln0 in text.split("\n"):
        ln, piece = ln0, []
        while len(ln) > width and "--" not in ln and '"' not in ln and "/-" not in ln:
            stack, cut, col = [], -1, -1
            for i, ch in enumerate(ln[:width]):
                if ch in "([{⟨": stack.append((ch, i))
                elif ch in ")]}⟩" and stack: stack.pop()
                elif ch == "," and stack and stack[-1][0] == "[" and ln[i + 1:i + 2] == " ":
                    cut, col = i, stack[-1][1] + 1
            if cut < 0 or col + 20 > width: break
            piece.append(ln[:cut + 1]); ln = " " * col + ln[cut + 2:]
        out.extend(piece + [ln] if len(ln) <= width else [ln0])   # all or nothing
    return "\n".join(out)


def wrap_deep(text, width=100):
    """C6 last resort: break at the last space inside parentheses/brackets (where Lean ignores line breaks) within the
    width; continuation indented 4 past the line. Skipped for lines with a tactic block (`by`), comment or string.
    All or nothing: a line is changed only if every piece fits."""
    out = []
    for ln0 in text.split("\n"):
        ln, piece = ln0, []
        if len(ln) > width and not re.search(r"\bby\b|--|\"|/-|tactic\||\b(exact|refine|apply|first|rw|simp\w*|"
                                             r"intro|cases|induction|unfold|dsimp|omega|decide|constructor|ev_\w+)\b|"
                                             r"<;>|;|·|\|", ln):
            ind = len(ln) - len(ln.lstrip())
            while len(ln) > width:
                d, cut = 0, -1
                for i, ch in enumerate(ln[:width]):
                    if ch in "([{⟨": d += 1
                    elif ch in ")]}⟩": d -= 1
                    elif ch == " " and d >= 1 and i > ind + 12 and ln[i - 1] not in "([{⟨" and ln[i + 1:i + 2] != ".":
                        cut = i
                if cut < 0: break
                piece.append(ln[:cut]); ln = " " * (ind + 4) + ln[cut + 1:]
        out.extend(piece + [ln] if piece and len(ln) <= width else [ln0])
    return "\n".join(out)


_EDITS = None
def post_edit(mod, text):
    """Boss-approved statement/proof adaptations (post-edits.json, e.g. D777), exact and in order."""
    global _EDITS
    if _EDITS is None:
        f = os.path.join(os.path.dirname(os.path.abspath(__file__)), "post-edits.json")
        _EDITS = json.load(open(f)) if os.path.exists(f) else {}
    for old, new in _EDITS.get(mod, []):
        if text.count(old) != 1: raise SystemExit(f"post-edit for {mod} matches {text.count(old)} times: {old[:60]!r}")
        text = text.replace(old, new)
    return text


def wrap_comments(text, width=100):
    """C6 for comment text: a long line inside a block/doc comment (or opening one) breaks at its last space within
    the width, continuation at the comment's indentation; a long whole-line `--` comment continues with `--`.
    Comment text only: code is never touched."""
    out, depth = [], 0
    for ln in text.split("\n"):
        starts_in = depth > 0
        opens = ln.lstrip().startswith(("/-", "/--", "/-!"))
        depth += ln.count("/-") - ln.count("-/")
        if len(ln) > width and (starts_in or (opens and '"' not in ln)):
            ind = len(ln) - len(ln.lstrip()); pad = " " * (ind + (4 if opens else 0))
            while len(ln) > width:
                cut = ln.rfind(" ", len(pad) + 10, width + 1)
                if cut < 0: break
                out.append(ln[:cut]); ln = pad + ln[cut + 1:]
            out.append(ln); continue
        if len(ln) > width and ln.lstrip().startswith("--") and depth == 0:
            ind = len(ln) - len(ln.lstrip()); pad = " " * ind + "-- "
            while len(ln) > width:
                cut = ln.rfind(" ", len(pad) + 10, width + 1)
                if cut < 0: break
                out.append(ln[:cut]); ln = pad + ln[cut + 1:]
        out.append(ln)
    return "\n".join(out)


def wrap_proofs(text):
    """C6 over v10 hand proofs: surge-program-a's wrap (gen_ka_replay.wrap_proofs), line count may change, so it
    runs after apply_omits."""
    import gen_ka_replay as K
    return "\n".join(l for line in text.split("\n")
                     for l in ([line] if (";" in line or "{" in line) else K.wrap_line(line)))   # ; inside parens: keep


def wrap_long(text, width=100):
    """C6: break an over-long declaration line (theorem/def/... header or a binder line) at its last ' (' that
    fits and lies outside any {...} / [...] / (...); continuation indented 4 more. Other lines are left alone."""
    out = []
    for ln in text.split("\n"):
        while len(ln) > width and (DECL_START.match(ln) or ln.lstrip().startswith(("(", "{", "["))):
            ind = len(ln) - len(ln.lstrip())
            cut, d = -1, 0
            for i, ch in enumerate(ln[:width]):
                if ch in "({[": 
                    if ch == "(" and d == 0 and i > ind and ln[i - 1] == " ": cut = i - 1
                    d += 1
                elif ch in ")}]": d -= 1
            if cut <= ind: break
            out.append(ln[:cut]); ln = " " * (ind + 4) + ln[cut + 1:]
        out.append(ln)
    return "\n".join(out)


_PUB = {}
def pub_closure(v10, mod):
    """v10 modules reachable from mod through `public import` (what importing mod made visible in v10)."""
    if mod in _PUB: return _PUB[mod]
    _PUB[mod] = set()
    seen, st = set(), [mod]
    while st:
        m = st.pop()
        p = mod_path(v10, m)
        if not os.path.exists(p): continue
        for l in open(p):
            x = IMPORT.match(l.rstrip("\n"))
            if x and x.group(1) and x.group(4) not in seen:
                seen.add(x.group(4)); st.append(x.group(4))
    _PUB[mod] = seen
    return seen


V10_ROOT = None


# signed Base drift vs v10 (rewrite FormSchema): Prog.setRegs lost its frames argument (g fp frames k -> g fp k)
_T = r"([\w'.]+|_)"   # a binder name or simple argument
DRIFT = [(re.compile(r"@setRegs %s %s %s(?= )" % (_T, _T, _T)), r"@setRegs \1 \2"),   # implicit {g fp fr k} -> {g fp k}
         (re.compile(r"\bsetRegs %s %s %s %s( %s)?(?=\s*(,|=>|\)|$))" % (_T, _T, _T, _T, _T)),
          lambda m: "setRegs %s %s %s%s" % (m.group(1), m.group(2), m.group(4), m.group(5) or ""))]


def drift(text):
    for rx, rep in DRIFT: text = rx.sub(rep, text)
    return text


def port_module(src, step_of, imap, unmapped, me, facts=True):
    out, body, in_header, depth = [], [], True, 0
    for line in src.split("\n"):
        m = IMPORT.match(line) if in_header and depth == 0 else None
        in_comment = depth > 0 or line.lstrip().startswith(("/-", "--"))
        depth += line.count("/-") - line.count("-/")
        if in_header and (in_comment or line.strip() == "module" or not line.strip() or m):
            if m:
                pub, meta, al, tgt = m.groups()[:4]
                if tgt in step_of:              # C1: no import all; its targets are promoted (promote())
                    out.append(f"{pub or ''}{meta or ''}import {step_of[tgt]}")
                elif tgt in imap:
                    for r in imap[tgt]:
                        out.append(f"public {meta or ''}import {r}")
                if V10_ROOT and tgt not in step_of:   # v10 re-exports: what tgt made visible, mapped (non-Step)
                    for t2 in sorted(pub_closure(V10_ROOT, tgt)):
                        if t2 in imap and t2 not in step_of:
                            for r in imap[t2]:
                                if ".Core.Tools." not in r or facts: out.append(f"public import {r}")
                elif tgt.split(".")[0] in ("Lean", "Init", "Std", "ArmFull", "Sail") or tgt.startswith("IsaWitness.ModelIface.Step."):
                    out.append(f"{pub or ''}{meta or ''}import {tgt}")          # C1: never import all
                else:
                    unmapped.setdefault(tgt, []).append(me)
            else:
                out.append(line)
            continue
        if in_header:
            in_header = False
            if facts:                       # Shims import right after the last import (a module doc may follow)
                k = max((i for i, l in enumerate(out) if IMPORT.match(l)), default=len(out) - 1)
                out.insert(k + 1, f"public import {SHIMS}")
                out.append(f"variable [{FACTS}]")
            out.append("noncomputable section")   # rewrite Base/Arch defs are noncomputable (v10's were not)
        body.append(line)
    # header comment block lines that open a doc comment are kept above; body verbatim
    seen, ded = set(), []
    for l in out:                       # drop duplicate import lines (several v10 imports -> one replacement)
        if l.lstrip().startswith(("public import", "import", "public meta import", "meta import")):
            if l in seen: continue
            seen.add(l)
        ded.append(l)
    # ev_known (Core) applies a leaf lemma positionally; Step leaves carry a leading [StepFacts] instance, so Step
    # uses ev_known_i (surge-program-a's Step.Kit.EvKnownI: synthesizes leading instance binders)
    if facts and any(re.search(r"\bev_known\b(?!_)", l) for l in body):
        body = [re.sub(r"\bev_known\b(?!_)", "ev_known_i", l) for l in body]
        k = max(i for i, l in enumerate(ded) if IMPORT.match(l))
        ded.insert(k + 1, "public import IsaWitness.ModelIface.Step.Kit.EvKnownI")
    if facts and not any("public section" in l for l in body):
        # v10 importers reached this module's decls through `import all`; C1 turns that into `import`, so the decls
        # must be exported (no `private` decl changes: promote handles those)
        ded.append("@[expose] public section")
        # a public section hides `private` decls from public signatures: in such a module (no public section in
        # v10, so its importers saw everything via import all) every decl becomes public
        body = [PRIVATE.sub(r"\1", l) if DECL_START.match(l) and PRIVATE.match(l) else l for l in body]
    return "\n".join(ded + [drift(l) for l in body])

def brk(head, tail, ind="  "):
    """C6: 'head tail' on one line if it fits in 100, else tail on its own line at indentation ind."""
    return f"{head} {tail}" if len(head) + 1 + len(tail) <= 100 else f"{head}\n{ind}{tail}"


def shims_module(classes, shims):
    lines = ["module", ""]
    imps = ["IsaWitness.ModelIface.Core.Tools.ShimFact"] + sorted({m for _, m, _ in classes})
    lines += [brk("public import", m) for m in imps]
    lines += ["", "/-! Ported by tools/modeliface_step/gen_step_port.py (port output, D713). -/", "public section",
              "namespace IsaWitness.ModelIface.Step", ""]
    # fields + instance attributes (as ModelFacts.ForStep does), so overlapping parent field names cannot clash
    fld = lambda c: c.replace("IsaWitness.ModelIface.", "").replace(".", "_")
    def field(c, a):
        t = f"@{c} {a}" if a else c
        one = brk(f"  {fld(c)} :", t, "    ")
        return one if max(map(len, one.split("\n"))) <= 100 else f"  {fld(c)} :\n    @{c}\n      {a}"
    lines += ["class StepFacts : Prop where"] + [field(c, a) for c, _, a in classes]
    lines += [brk("attribute [instance]", f"StepFacts.{fld(c)}") for c, _, _ in classes]
    lines += ["", "end IsaWitness.ModelIface.Step", ""]
    lines += [brk(f"shim_fact {v} :=", f) for v, f in sorted(shims)]
    return "\n".join(lines) + "\n"


def write(path, text, dry):
    if os.path.exists(path) and open(path).read() == text:
        return False
    if not dry:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        open(path, "w").write(text)
    return True

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=".")
    ap.add_argument("--v10", required=True)
    ap.add_argument("--owner", default="l6-2")
    ap.add_argument("--only", help="file with v10 module names to port (subset)")
    ap.add_argument("--report", action="store_true", help="list unmapped imports, write nothing")
    ap.add_argument("--allow-unmapped", action="store_true", help="probe mode: drop unmapped imports and write anyway")
    ap.add_argument("--record", nargs="+", metavar="LOG",
                    help="Lean logs of the modules generated WITHOUT omits: add their unused-StepFacts rows to omit.tsv")
    a = ap.parse_args()
    global V10_ROOT
    V10_ROOT = a.v10
    cfg = os.path.join(a.repo, "tools/modeliface_step")
    pm = tsv(os.path.join(a.repo, "IsaWitness/ModelIface/Step/PORTMAP.tsv"))
    step_of = {r[0]: r[1] for r in pm if r[1] != "-"}
    imap = {}
    for f in sorted(x for x in os.listdir(cfg) if x.startswith("importmap") and x.endswith(".tsv")):
        for r in tsv(os.path.join(cfg, f)):
            got = [] if r[1].strip() == "-" else [x.strip() for x in r[1].split(",") if x.strip()]
            imap[r[0]] = imap.get(r[0], []) + [x for x in got if x not in imap.get(r[0], [])]
    only = set(open(a.only).read().split()) if a.only else None
    omit_path = os.path.join(cfg, "omit.tsv")
    omits = {}
    for r in (tsv(omit_path) if os.path.exists(omit_path) else []):
        omits.setdefault(r[0], []).append(r[1])
    if a.record:
        root = os.path.abspath(a.repo) + os.sep
        new = set()
        for log in a.record:
            for l in open(log):
                m = UNUSED.match(l)
                if m:
                    f = os.path.abspath(m.group(1))
                    mod = f[len(root):-len(".lean")].replace(os.sep, ".") if f.startswith(root) else None
                    if mod is None: sys.exit(f"--record: {f} is not under --repo")
                    new.add((mod, int(m.group(2))))
        # logs may come from a run WITH earlier omits (fixpoint: omitting a lemma can make its users fact-free);
        # map each warning line back to the pre-omit text by discounting the omit lines inserted above it
        for mod, ln in sorted(new):
            gen = open(mod_path(a.repo, mod)).read().split("\n")
            above = sum(1 for l in gen[: ln - 1] if l.strip() == f"omit [{FACTS}] in")
            omits.setdefault(mod, []).append(str(ln - above))
        rows = sorted((m, int(l)) for m in omits for l in omits[m])
        open(omit_path, "w").write("step_module\tline\n" + "".join(f"{m}\t{l}\n" for m, l in rows))
        print(f"recorded {len(new)} omit rows ({len(rows)} total)", file=sys.stderr)
        sys.exit(0)
    todo = [r for r in pm if r[2] == a.owner and (only is None or r[0] in only)]
    moved = {}
    ip = os.path.join(cfg, "interface.tsv")
    for r in (tsv(ip) if os.path.exists(ip) else []):
        moved[r[0]] = (r[1], [x.strip() for x in r[2].split(",") if x.strip()])
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import_all = set()                    # every Step-scope module some Step-scope v10 module imports with `import all`
    for r in pm:
        if r[1] == "-": continue
        for l in open(mod_path(a.v10, r[0])):
            m = IMPORT.match(l.rstrip("\n"))
            if m and m.group(3) and m.group(4) in step_of: import_all.add(m.group(4))
    promo = {}                            # v10 module -> private names its import-all users reference
    pp = os.path.join(cfg, "c1-promote.tsv")
    for r in (tsv(pp) if os.path.exists(pp) else []):
        if len(r) < 4 or r[3] != "keep-private": promo.setdefault(r[0], []).append(r[1])
    unmapped, outs = {}, []
    for r in todo:
        src = open(mod_path(a.v10, r[0])).read()
        if r[0] in moved:                 # declarations moved to a Step [F] interface module (D706)
            import cut_decls as C
            src, gone = C.remove_decls(src, moved[r[0]][1])
            src = C.add_import(src, moved[r[0]][0], v10_form=True)
        txt = port_module(src, step_of, imap, unmapped, r[0])
        if r[0] in import_all: txt = promote(txt, promo.get(r[0], []))
        outs.append((mod_path(a.repo, r[1]), post_edit(r[1], wrap_comments(wrap_deep(wrap_lists(wrap_app(wrap_long(wrap_proofs(
            apply_omits(txt, omits.get(r[1], [])))))))))))
    if unmapped or a.report:
        for t in sorted(unmapped, key=lambda t: -len(unmapped[t])):
            print(f"{t}\t{len(unmapped[t])}")
        print(f"unmapped imports: {len(unmapped)} (over {len(todo)} modules)", file=sys.stderr)
        if a.report or not a.allow_unmapped: sys.exit(1 if unmapped else 0)
    classes = [(r[0], r[1], r[2] if len(r) > 2 else "") for r in tsv(os.path.join(cfg, "classes.tsv"), skip_header=False)]
    ac = os.path.join(cfg, "archfacts-classes.txt")          # runtime-arch's generated list, verbatim
    if os.path.exists(ac):
        for c in (l.strip() for l in open(ac) if l.strip()):
            rel = re.sub(r"\.Facts(\.Part\d+)?$", "", c.replace("IsaWitness.ModelIface.Arch.ArchFacts.", ""))
            classes.append((c, f"IsaWitness.ModelIface.Arch.Interface.ArchFacts.{rel}", "ModelFacts_ForArch"))
    shims = []
    for f in sorted(x for x in os.listdir(cfg) if x.endswith("-fields.tsv")):   # generated field tables, verbatim
        shims += [(r[0], f"{r[1]}.{r[2]}") for r in tsv(os.path.join(cfg, f))]
    n = sum(write(p, t, False) for p, t in outs)
    n += write(mod_path(a.repo, SHIMS), shims_module(classes, shims), False)
    print(f"ported {len(outs)} modules, {n} files changed", file=sys.stderr)

if __name__ == "__main__":
    main()
