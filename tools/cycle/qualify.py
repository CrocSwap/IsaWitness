"""Qualify model names in generated [F] text (D591, modsys: no `open` of Sail/ArmFull outside ModelIface).
For each module: drop Sail/ArmFull namespaces from `open` lines; rewrite every identifier token that resolved
through those opens to its fully qualified name; emit the rename pairs (for docs/statements/NAMEMAP.tsv).
Usage: qualify.py MODELNAMES.txt FILE.lean... (in place); prints renames to stdout."""
import re, sys
allnames = set(open(sys.argv[1]).read().split())
names = {n for n in allnames if n.split(".")[0] in ("Sail", "ArmFull")}
local = {n for n in allnames if n.startswith("IsaWitness.")}
# declarations defined by the generated modules themselves (namespace from the enclosing `namespace` line)
for fn in sys.argv[2:]:
    ns = ""
    for l in open(fn):
        m = re.match(r"^namespace (\S+)", l)
        if m: ns = m.group(1)
        m = re.match(r"^(?:@\[[^\]]*\] )?(?:public |private )?(?:noncomputable )?(?:def|structure|abbrev|inductive|class) (\S+)", l)
        if m and ns: local.add(ns + "." + m.group(1))
OPENS = ["Sail", "Sail.ConcurrencyInterfaceV1", "ArmFull", "ArmFull.Functions"]
MODEL_NS = ("Sail", "ArmFull")
ID = re.compile(r"(?<![\w.'`«])((?:[A-Za-z_][\w']*|«[^»]*»)(?:\.(?:[A-Za-z_][\w']*|«[^»]*»))*)")
BIND = re.compile(r"(?:[(\[{⦃]|∀|∃|fun|λ|let|have|obtain|⟨)\s*((?:[A-Za-z_][\w']*\s+)*[A-Za-z_][\w']*)\s*[:,=⟩↦]|\|\s*\.?\w+((?:\s+[a-z_][\w']*)+)\s*=>")
renames = {}
CUR = [""]
def chain(ns):
    p = ns.split(".") if ns else []
    return [".".join(p[:i]) for i in range(len(p), 0, -1)]
def islocal(tok, opened_local):
    for ns in chain(CUR[0]) + opened_local:
        if f"{ns}.{tok}" in local: return True
    return tok in local
def resolve(tok, opened, opened_local=()):
    if tok.split(".")[0] in MODEL_NS: return None          # already qualified
    parts0 = tok.split(".")
    for k in range(len(parts0), 0, -1):                     # a non-model resolution of any prefix wins
        if islocal(".".join(parts0[:k]), list(opened_local)): return None
    for ns in opened:
        if f"{ns}.{tok}" in names: return f"{ns}.{tok}"
    # dotted access on a model name: qualify the longest model prefix (e.g. Register.SEE.get)
    parts = tok.split(".")
    for k in range(len(parts) - 1, 0, -1):
        head = ".".join(parts[:k])
        for ns in opened:
            if f"{ns}.{head}" in names: return f"{ns}.{head}." + ".".join(parts[k:])
    return None
for fn in sys.argv[2:]:
    src = open(fn).read(); out = []; opened = []; opened_local = []
    # declarations are separated by blank lines; bound names collected per block
    for block in re.split(r"(\n\n)", src):
        lines = []
        for l in block.split("\n"):
            mn = re.match(r"^namespace (\S+)", l)
            if mn: CUR[0] = mn.group(1); opened_local[:] = []
            m = re.match(r"^open (.*)$", l)
            if m and "(" not in m.group(1) and "hiding" not in m.group(1):
                ns = m.group(1).split()
                opened = [n for n in OPENS if n in ns] + [n for n in opened if n not in ns]
                keep = [n for n in ns if n.split(".")[0] not in MODEL_NS]
                opened_local.extend(keep)
                if keep: lines.append("open " + " ".join(keep))
                continue
            lines.append(l)
        block = "\n".join(lines)
        bound = set()
        for m in BIND.finditer(block):
            for g in m.groups():
                if g: bound |= set(g.split())
        def sub(m):
            tok = m.group(1)
            if tok in bound or tok.split(".")[0] in bound: return tok
            q = resolve(tok, opened, opened_local)
            if q: renames[tok] = q; return q
            return tok
        # skip comments and strings
        parts = re.split(r'(/-.*?-/|--[^\n]*|"(?:[^"\\]|\\.)*")', block, flags=re.S)
        block = "".join(p if i % 2 else ID.sub(sub, p) for i, p in enumerate(parts))
        out.append(block)
    open(fn, "w").write("".join(out))
for k in sorted(renames): print(f"{k}\t{renames[k]}")
