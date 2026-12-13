"""Re-wrap Lean lines to <= 100 chars (C6; D591 allows re-wrapping signed text). Breaks at a space outside string
literals and «» names; code continuations are indented 4 deeper than the line, comment text keeps its indent.
Usage: wrap.py FILE.lean... (in place)"""
import re, sys
W = 100
def breakable(line, limit):
    """Positions of spaces outside "..." and «...» up to limit."""
    pos, ins, ing = [], False, False
    for i, ch in enumerate(line[:limit + 1]):
        if ch == '"' and (i == 0 or line[i - 1] != "\\"): ins = not ins
        elif ch == "«": ing = True
        elif ch == "»": ing = False
        elif ch == " " and not ins and not ing and line[:i].strip(): pos.append(i)
    return pos
for fn in sys.argv[1:]:
    out, incom = [], False
    for line in open(fn).read().split("\n"):
        while len(line) > W:
            indent = len(line) - len(line.lstrip())
            comment = incom or line.lstrip().startswith(("--", "/-", "*"))
            ps = [p for p in breakable(line, W) if p > indent + 8]
            if not ps: break
            p = ps[-1]
            out.append(line[:p].rstrip())
            cont = indent if comment else indent + 4
            if line.lstrip().startswith("--"): line = " " * indent + "-- " + line[p:].lstrip()
            else: line = " " * cont + line[p:].lstrip()
        out.append(line)
        # track block comments
        o, c = line.count("/-"), line.count("-/")
        if o > c: incom = True
        elif c > o: incom = False
    open(fn, "w").write("\n".join(out))
