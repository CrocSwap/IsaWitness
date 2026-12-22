#!/usr/bin/env python3
"""Generate IsaWitness/ModelIface/Interface/Model.lean (D592): the re-export namespace that [F] text outside
ModelIface opens instead of `open Sail ArmFull ArmFull.Functions ...`.

It exports, from each opened model namespace, exactly the declarations whose short names the signed texts
use. Model declaration names are read from the pinned model sources (namespace-tracked, textual), so
the output depends only on the tree. Usage: gen_model.py <repo>. Inputs: the statement files in
docs/statements/SIGNED-REFSET.tsv, docs/statements/pinned/ and tools/modeliface_model/names.txt;
writes $RW_GEN_OUT/IsaWitness/ModelIface/Core/Interface/Model.lean if set, else into <repo>.
"""
import os, re, subprocess, sys
from pathlib import Path

# opened model namespace -> re-export namespace (longest source wins for nested names)
TARGETS = [("Sail", "IsaWitness.ModelIface.Model"),
           ("Sail.ConcurrencyInterfaceV1", "IsaWitness.ModelIface.Model"),
           ("ArmFull", "IsaWitness.ModelIface.Model"),
           ("ArmFull.Functions", "IsaWitness.ModelIface.Model"),
           ("ArmFull.Register", "IsaWitness.ModelIface.Model.Register")]
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|partial|unsafe)\s+)*"
                  r"(def|abbrev|theorem|structure|inductive|class|opaque|axiom|instance)\s+"
                  r"(?!:)([A-Za-z_«][^\s:({\[]*)")
ID = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")
CTOR = re.compile(r"^\s*\|\s*([A-Za-z_][A-Za-z0-9_']*)")
FIELD = re.compile(r"^\s+([A-Za-z_][A-Za-z0-9_'!?]*)\s*:")


def model_names(repo):
    """Declarations, constructors and structure fields of the model, fully qualified (textual)."""
    names = set()
    files = sorted((repo / "model").glob("ArmFull/**/*.lean")) + [repo / "model/ArmFull.lean"]
    files += sorted((repo / "vendor/lean-sail").glob("Sail/**/*.lean")) + [repo / "vendor/lean-sail/Sail.lean"]
    for f in files:
        ns, typ = [], None
        src = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), f.read_text(errors="replace"),
                     flags=re.S)
        for line in src.split("\n"):
            m = re.match(r"^namespace\s+(\S+)", line)
            if m:
                ns.append(m.group(1)); typ = None; continue
            m = re.match(r"^end\s+(\S+)\s*$", line)
            if m and ns and ns[-1] == m.group(1):
                ns.pop(); typ = None; continue
            m = DECL.match(line)
            if m:
                n = m.group(2)
                q = n[7:] if n.startswith("_root_.") else ".".join(ns + [n])
                names.add(q)
                typ = q if m.group(1) in ("structure", "inductive", "class") else None
                if m.group(1) == "inductive":
                    names.update(q + "." + a for a in ("ctorIdx", "casesOn", "rec", "recOn"))
                    rest = line.split(" where", 1)[1] if " where" in line else ""
                    names.update(q + "." + c for c in re.findall(r"\|\s*([A-Za-z_][A-Za-z0-9_']*)", rest))
                elif m.group(1) in ("structure", "class"):
                    names.add(q + ".mk")
                continue
            if typ and line.strip() and not line[0].isspace():
                typ = None
            if typ:
                m = CTOR.match(line) or (FIELD.match(line) if not line.lstrip().startswith("|") else None)
                if m and m.group(1) not in ("where", "deriving", "extends", "mk"):
                    names.add(typ + "." + m.group(1))
    return names


def tokens_of(text):
    s = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    s = re.sub(r"--(?! open)[^\n]*", " ", s)
    toks = set()
    for t in ID.findall(s):                    # every dotted prefix: GIC_BASE.toNat -> GIC_BASE too
        parts = t.split(".")
        toks.update(".".join(parts[:i]) for i in range(1, len(parts) + 1))
    return toks


def wanted(names, toks):
    w = set()
    for t in toks:
        if t.split(".")[0] in ("Sail", "ArmFull") and t in names:
            w.add(t)
        for src, _ in TARGETS:
            if src + "." + t in names:
                w.add(src + "." + t)
    return w


TOO_LONG = []


def render(w, module="IsaWitness.ModelIface.Core.Interface.Model", add=None):
    groups = {}
    for n in w:
        src = max((s for s, _ in TARGETS if n.startswith(s + ".")), key=len, default=None)
        if src is None:
            continue
        parts = n[len(src) + 1:].split(".")
        last = parts[-1]
        if last.startswith("«") or re.match(r"^inst[A-Z]", last):
            continue
        if len(last) > 97:                       # C6 (R3.12): alone on its own line, indent 2
            TOO_LONG.append(n)
        dst = dict(TARGETS)[src] + "".join("." + p for p in parts[:-1])
        groups.setdefault(dst, {}).setdefault(".".join([src] + parts[:-1]), set()).add(last)
    if add is not None:                          # an add-only module (C2f: landed ones are frozen)
        lines = ["module", "public import IsaWitness.ModelIface.Core.Interface.Roots", "public section", "/-!",
                 f"# {module}",
                 "",
                 "[F], D592/D606; GENERATED by `tools/modeliface_model/gen_model.py`.",
                 "",
                 f"Model names added to the re-export namespace after land {add - 1}: the landed",
                 "`Core.Interface.Model` modules are frozen (C2f), so names that the signed texts and the",
                 "owners' drafts need later are exported here. Import it beside `Core.Interface.Model`.",
                 "-/", ""]
    else:
        lines = None
    lines = lines or ["module", "public import IsaWitness.ModelIface.Core.Interface.Roots", "public section", "/-!",
             "# IsaWitness.ModelIface.Core.Interface.Model",
             "",
             "[F], D592/D606; GENERATED by `tools/modeliface_model/gen_model.py`.",
             "",
             "The re-export namespace for [F] text outside ModelIface: such a module writes",
             "`open IsaWitness.ModelIface.Model` where v10 wrote `open Sail ArmFull ArmFull.Functions`",
             "(NAMEMAP open-ns rows). Exported: the model names used by the signed texts and by the owners'",
             "[F] drafts (`names.txt`, harvested by `harvest.py`); nested names under matching namespaces.",
             "-/", ""]
    for dst in sorted(groups):
        lines.append(f"namespace {dst}")
        for src in sorted(groups[dst]):
            items = sorted(groups[dst][src])
            cur = f"export {src} ("
            if add is None:
                for idx, k in enumerate(items):
                    suf = ")" if idx == len(items) - 1 else ""
                    sep = "" if cur.endswith("(") or cur == "  " else " "
                    if len(cur) + len(sep) + len(k) + len(suf) > 100:
                        lines.append(cur.rstrip())
                        cur = "  " + k
                    else:
                        cur += sep + k
                lines.append(cur + ")")
            else:
                for k in items:
                    if len(k) > 97:
                        if cur.strip():
                            lines.append(cur.rstrip())
                        lines.append("  " + k)
                        cur = "  "
                        continue
                    if len(cur) + len(k) + 2 > 100:
                        lines.append(cur.rstrip())
                        cur = "  "
                    cur += k + " "
                lines.append(cur.rstrip() + ")")
        lines += [f"end {dst}", ""]
    sc = scoped_instances(REPO) if add is None else []
    if sc:
        lines += ["/-! The model's `scoped instance`s of namespace `ArmFull` (real-number syntax, AbstractReal.lean)",
                  "were active wherever v10 wrote `open ArmFull`; here they are scoped to the two namespaces a",
                  "consumer opens instead (C9: no model roots opened). -/"]
        for ns in ("IsaWitness.ModelIface", "IsaWitness.ModelIface.Model"):
            lines.append(f"namespace {ns}")
            for n in sc:
                lines.append(f"attribute [scoped instance] {n}")
            lines += [f"end {ns}", ""]
    return "\n".join(lines)


def scoped_instances(repo):
    """Names of the anonymous `scoped instance : C R` declarations in model/ArmFull/*.lean (Lean names
    them `ArmFull.inst<C>_armFull`)."""
    out = []
    for f in sorted((repo / "model/ArmFull").glob("*.lean")):
        t = re.sub(r"/-.*?-/", "", f.read_text(errors="replace"), flags=re.S)
        for m in re.finditer(r"(?m)^scoped instance\s*:\s*([A-Z]\w*)\b", t):
            out.append(f"ArmFull.inst{m.group(1)}_armFull")
    return out


def signed_texts(repo):
    """The signed statement texts (column 1 of docs/statements/SIGNED-REFSET.tsv, C10/C11) plus
    the pinned definitions under docs/statements/pinned/ that they cite. Helpers, probes and
    other .lean.txt files stored beside them do not feed the re-export."""
    rows = (repo / "docs/statements/SIGNED-REFSET.tsv").read_text().split("\n")
    signed = {repo / r.split("\t")[0] for r in rows if r.strip() and not r.startswith("#")}
    pinned = set((repo / "docs/statements/pinned").rglob("*.lean.txt"))   # defs the texts cite
    return sorted(signed | pinned)


if __name__ == "__main__":
    repo = REPO = Path(sys.argv[1])
    texts, namesfile = repo / "docs/statements", repo / "tools/modeliface_model/names.txt"
    out = Path(os.environ.get("RW_GEN_OUT") or repo) / "IsaWitness/ModelIface/Core/Interface/Model.lean"
    # Admission regenerates these exports before Lake prepares the runtime.
    subprocess.run([repo / "scripts/fetch-lean-sail"], check=True)
    names = model_names(repo)
    toks = set()
    for f in signed_texts(repo):
        toks |= tokens_of(f.read_text(errors="replace"))
    w = wanted(names, toks)
    manual = repo / "tools/modeliface_model/names-manual.txt"   # hand-kept: owners' requests harvest can't see
    extra = [l.strip() for f in (namesfile, manual) if f.is_file()
             for l in f.read_text().split("\n") if l.strip() and not l.startswith("#")]
    w |= {n for n in extra if n in names}
    for pre in (n[:-1] for n in extra if n.endswith(".*")):   # `X.*`: every direct member of X
        w |= {n for n in names if n.startswith(pre) and "." not in n[len(pre):]}
    out.parent.mkdir(parents=True, exist_ok=True)
    # C2f: a landed Model module never changes. model-frozen-<k>.txt lists the names module k exports
    # (k = 1: Core.Interface.Model, k >= 2: Core.Interface.Model.Add<k>); names not yet frozen go to
    # the next add-only module.
    frozen, k = [], 1
    while (repo / f"tools/modeliface_model/model-frozen-{k}.txt").is_file():
        fz = {l.strip() for l in (repo / f"tools/modeliface_model/model-frozen-{k}.txt").read_text().split("\n")
              if l.strip() and not l.startswith("#")}
        frozen.append(fz); k += 1
    if not frozen:
        out.write_text(render(w))
    else:
        done = set()
        for i, fz in enumerate(frozen, start=1):
            mod = "IsaWitness.ModelIface.Core.Interface.Model" + ("" if i == 1 else f".Add{i}")
            o = out.parent / (mod.split(".")[-1] + ".lean") if i == 1 else out.parent / "Model" / f"Add{i}.lean"
            o.parent.mkdir(parents=True, exist_ok=True)
            o.write_text(render(fz, mod, None if i == 1 else i)); done |= fz
        pf = repo / "tools/modeliface_model/model-pruned-1.txt"
        pruned_set = ({l.strip() for l in pf.read_text().split("\n") if l.strip() and not l.startswith("#")}
                      if pf.is_file() else set())
        rest = w - done - pruned_set
        if rest:
            mod = f"IsaWitness.ModelIface.Core.Interface.Model.Add{k}"
            o = out.parent / "Model" / f"Add{k}.lean"
            o.parent.mkdir(parents=True, exist_ok=True)
            o.write_text(render(rest, mod, k))
            print(f"new names -> Model.Add{k}:", len(rest))
    print("long names on their own line (C6 R3.12):", len(TOO_LONG))
    print("exported", len(w), "model names", len(names), "missing from model", [n for n in extra if n not in names and not n.endswith(".*")][:5])
