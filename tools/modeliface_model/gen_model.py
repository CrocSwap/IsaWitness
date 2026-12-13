#!/usr/bin/env python3
"""Generate IsaWitness/ModelIface/Interface/Model.lean (D592): the re-export namespace that [F] text outside
ModelIface opens instead of `open Sail ArmFull ArmFull.Functions ...`.

It exports, from each opened model namespace, exactly the declarations whose short names the signed texts
use. Model declaration names are read from the committed model sources (namespace-tracked, textual), so
the output depends only on the tree. Usage: gen_model.py <repo>. Inputs: docs/statements/**/*.lean.txt and tools/modeliface_model/names.txt;
writes $RW_GEN_OUT/IsaWitness/ModelIface/Core/Interface/Model.lean if set, else into <repo>.
"""
import os, re, sys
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
FIELD = re.compile(r"^\s+([A-Za-z_][A-Za-z0-9_']*)\s*:")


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


def render(w):
    groups = {}
    for n in w:
        src = max((s for s, _ in TARGETS if n.startswith(s + ".")), key=len, default=None)
        if src is None:
            continue
        parts = n[len(src) + 1:].split(".")
        last = parts[-1]
        if last.startswith("«") or re.match(r"^inst[A-Z]", last):
            continue
        if len(last) > 97:                       # cannot appear on a <= 100-column line (C6) anywhere
            TOO_LONG.append(n)
            continue
        dst = dict(TARGETS)[src] + "".join("." + p for p in parts[:-1])
        groups.setdefault(dst, {}).setdefault(".".join([src] + parts[:-1]), set()).add(last)
    lines = ["module", "public import IsaWitness.ModelIface.Core.Interface.Roots", "public section", "/-!",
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
            cur = f"export {src} ("
            for k in sorted(groups[dst][src]):
                if len(cur) + len(k) + 2 > 100:
                    lines.append(cur.rstrip())
                    cur = "  "
                cur += k + " "
            lines.append(cur.rstrip() + ")")
        lines += [f"end {dst}", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    repo = Path(sys.argv[1])
    texts, namesfile = repo / "docs/statements", repo / "tools/modeliface_model/names.txt"
    out = Path(os.environ.get("RW_GEN_OUT") or repo) / "IsaWitness/ModelIface/Core/Interface/Model.lean"
    names = model_names(repo)
    toks = set()
    for f in sorted(p for p in texts.rglob("*.lean.txt") if "historical" not in p.parts):
        toks |= tokens_of(f.read_text(errors="replace"))
    w = wanted(names, toks)
    extra = [l.strip() for l in namesfile.read_text().split("\n") if l.strip() and not l.startswith("#")]
    w |= {n for n in extra if n in names}
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(render(w))
    print("too long for C6 (not exported):", TOO_LONG)
    print("exported", len(w), "model names", len(names), "missing from model", [n for n in extra if n not in names][:5])
