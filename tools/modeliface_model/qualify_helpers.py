#!/usr/bin/env python3
"""Qualify the Core.P theorem names that the D665 helper tactics quote (hygiene off), resolving each
word as Lean does at the Core.P site: the helper's namespace N, then its parents. Writes in place.
Usage: qualify.py <Core.P root> <tools root> <helper.lean>..."""
import re, sys
from pathlib import Path
TOK = re.compile(r"(?<![\w.'`])([A-Za-z_][\w']*)(?![\w'])")
def strip(s):
    s = re.sub(r"/-.*?-/", lambda m: re.sub(r"[^\n]", " ", m.group(0)), s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)
def theorems(root):
    out = set()
    for f in Path(root).rglob("*.lean"):
        stack = []
        for line in strip(f.read_text()).split("\n"):
            m = re.match(r"^namespace\s+(\S+)", line)
            if m: stack.append(m.group(1)); continue
            m = re.match(r"^end\s+(\S+)", line)
            if m and stack and stack[-1] == m.group(1): stack.pop(); continue
            m = re.match(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|nonrec)\s+)*theorem\s+(\S+)", line)
            if m:
                out.add(".".join(stack + [m.group(1).replace("«", "").replace("»", "")]))
    return out
thms = theorems(sys.argv[1]) | theorems(sys.argv[2])
for h in sys.argv[3:]:
    p = Path(h); src = p.read_text()
    ns = re.search(r"^namespace\s+(\S+)", src, re.M).group(1).split(".")
    lines, changed = src.split("\n"), []
    for i, line in enumerate(lines):
        code = line.split("--", 1)[0]
        if not code.startswith(" ") or "``" in code:   # macro bodies only; double-backtick names resolve at compile
            continue
        def rep(m):
            w = m.group(1)
            for k in range(len(ns), -1, -1):
                full = ".".join(ns[:k] + [w])
                if full in thms:
                    changed.append(w); return full
            return w
        new = TOK.sub(rep, code)
        lines[i] = new + line[len(code):]
    p.write_text("\n".join(lines))
    print(p.name, p.parent.name, sorted(set(changed)))
