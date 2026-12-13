#!/usr/bin/env python3
"""Split a ModelIface.Decode module into its foundational part and its private proofs (D614; C7).

Interface/<X>.lean gets the module prelude (imports, opens, options, namespace) and every top-level command that
is not a theorem/lemma proved by more than `rfl`: definitions, structures, inductives, `rfl` theorems. <X>.lean
keeps the prelude, imports Interface/<X>, and holds the remaining theorems. A declaration's doc comment and
attributes travel with it. Imports of other split modules are redirected: the interface part imports interface
parts only (C2: foundational imports only foundational); the private part keeps its imports.
Usage: fsplit.py <decode dir> <module path relative to it, without .lean>... (rewrites in place)"""
import re, sys
from pathlib import Path

NS = "IsaWitness.ModelIface.Decode"
BASE_IMPORTS = ["public import ArmFull", "public import IsaWitness.ModelIface.Core.Interface.Vocab"]
CMD = re.compile(r"^(?:/--|(?:@\[[^\]]*\]\s*)*(?:private |protected |public |noncomputable |partial |unsafe )*"
                 r"(?:theorem|lemma|def|abbrev|structure|inductive|instance|class|example|opaque|axiom)\b)")
THM = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:private |protected |public )*(?:theorem|lemma|example)\b")
END = re.compile(r"^(?:end\b|#print|namespace\b|open\b|set_option\b|section\b|variable\b)")


DECLKW = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:private |protected |public |noncomputable |partial |unsafe )*"
                    r"(?:theorem|lemma|def|abbrev|structure|inductive|instance|class|example|opaque|axiom)\b")


def blocks(lines):
    """Prelude lines, list of command blocks, trailer lines. A block is a column-0 command with any doc comment
    and attribute lines right above it, up to the next column-0 command."""
    i = 0
    while i < len(lines) and not CMD.match(lines[i]):
        i += 1
    prelude, cmds, cur, trailer = lines[:i], [], [], []
    has_decl = False
    for line in lines[i:]:
        col0 = line[:1] not in ("", " ", "\t")
        if col0 and CMD.match(line):
            if cur and not has_decl:
                cur.append(line)          # declaration below its own doc comment / attribute
            else:
                if cur: cmds.append(cur)
                cur = [line]
            has_decl = has_decl if (cur and len(cur) > 1 and not has_decl and DECLKW.match(line)) else bool(DECLKW.match(line))
            if DECLKW.match(line): has_decl = True
        elif col0 and END.match(line):
            if cur: cmds.append(cur); cur = []; has_decl = False
            trailer.append(line)
        else:
            if cur: cur.append(line)
            else: trailer.append(line)
    if cur: cmds.append(cur)
    return prelude, cmds, trailer


def is_proof(block):
    head = next((l for l in block if THM.match(l)), None)
    if head is None:
        return False
    body = " ".join(block)
    depth, cut = 0, -1
    for i, c in enumerate(body):  # the first := outside brackets ends the statement
        if c in "([{⟨": depth += 1
        elif c in ")]}⟩": depth -= 1
        elif depth == 0 and body.startswith(":=", i):
            cut = i; break
    proof = body[cut + 2:].strip() if cut >= 0 else ""
    return proof not in ("rfl", "by rfl", "by\n  rfl") and not re.fullmatch(r"by\s+rfl", proof)


def split(root, rel, split_set):
    path = root / (rel + ".lean")
    lines = path.read_text().split("\n")
    prelude, cmds, trailer = blocks(lines)
    iface = [c for c in cmds if not is_proof(c)]
    proofs = [c for c in cmds if is_proof(c)]
    imod = f"{NS}.Interface.{rel.replace('/', '.')}"
    def iface_imports(dep, seen):
        """Foundational replacement for an import of private module `dep`: its Interface part if it has one,
        else (recursively) the foundational replacements of its own imports."""
        if dep in seen: return []
        seen.add(dep)
        has = split_set.get(dep)
        if has is None:                   # not split in this run: look at the tree
            has = (root / "Interface" / (dep + ".lean")).exists()
            if not has and not (root / (dep + ".lean")).exists():
                return []
        if has:
            return [f"{NS}.Interface.{dep.replace('/', '.')}"]
        out = []
        for d in re.findall(r"^(?:public )?import (\S+)$", (root / (dep + ".lean")).read_text(), re.M):
            if d.startswith(NS + ".Interface."): out.append(d)
            elif d.startswith(NS + "."): out += iface_imports(d[len(NS) + 1:].replace(".", "/"), seen)
            else: out.append(d)
        return out
    def redirect(pre, to_iface):
        out = []
        for l in pre:
            m = re.match(r"^((?:public )?import )(\S+)$", l)
            if m and to_iface and m.group(2).startswith(NS + ".") and not m.group(2).startswith(NS + ".Interface."):
                dep = m.group(2)[len(NS) + 1:].replace(".", "/")
                for d in iface_imports(dep, set()):
                    line = f"{m.group(1)}{d}"
                    if line not in out: out.append(line)
                continue
            out.append(l)
        return out
    ipre = redirect(prelude, True)
    k = next(i for i, l in enumerate(ipre) if l.startswith("module"))
    for base in BASE_IMPORTS[::-1]:      # the model and Core's vocabulary, which dropped imports may have carried
        if base not in ipre: ipre.insert(k + 1, base)
    ppre = list(prelude)
    flat = lambda cs: [l for c in cs for l in c]
    ipath = root / "Interface" / (rel + ".lean")
    if not iface:                       # nothing foundational: the module stays private, unchanged
        return 0, len(proofs), None
    if not proofs:                      # nothing private: the whole module becomes foundational
        ipath.parent.mkdir(parents=True, exist_ok=True)
        ipath.write_text("\n".join(ipre + flat(iface) + trailer).rstrip("\n") + "\n")
        path.unlink()
        return len(iface), 0, rel
    k = next(i for i, l in enumerate(ppre) if l.startswith("module"))
    ppre.insert(k + 1, f"public import {imod}")
    ipath.parent.mkdir(parents=True, exist_ok=True)
    ipath.write_text("\n".join(ipre + flat(iface) + trailer).rstrip("\n") + "\n")
    path.write_text("\n".join(ppre + flat(proofs) + trailer).rstrip("\n") + "\n")
    return len(iface), len(proofs), None


def redirect_moved(root, moved):
    """Imports of a module that moved wholly to Interface/ now name the Interface module."""
    for f in root.rglob("*.lean"):
        t = f.read_text(); n = t
        for rel in moved:
            old = f"{NS}.{rel.replace('/', '.')}"
            n = re.sub(rf"^((?:public )?import ){re.escape(old)}$", rf"\g<1>{NS}.Interface.{rel.replace('/', '.')}", n, flags=re.M)
        if n != t: f.write_text(n)


if __name__ == "__main__":
    root = Path(sys.argv[1]); rels = sys.argv[2:]
    moved = []
    split_set = {}                       # rel -> has a foundational part
    for rel in rels:
        _, cmds, _ = blocks((root / (rel + ".lean")).read_text().split("\n"))
        split_set[rel] = any(not is_proof(c) for c in cmds)
    for rel in rels:
        i, p, m = split(root, rel, split_set)
        if m: moved.append(m)
        print(f"{rel}: {i} to Interface, {p} proofs kept" + (" (moved whole)" if m else ""))
    redirect_moved(root, moved)
