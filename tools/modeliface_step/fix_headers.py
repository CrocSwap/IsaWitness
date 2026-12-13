#!/usr/bin/env python3
"""Header normalizer for every Step module (any generator): imports that appear after the import block (e.g. after
a module doc comment) move up to just after the last import of the block. Text moves only; nothing else changes.
Usage: fix_headers.py [--repo .] [--check]"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe as P
IMP = re.compile(r"^(public\s+)?(meta\s+)?import\s")

def fix(text):
    ls = text.split("\n")
    first_code = None; depth = 0
    for i, l in enumerate(ls):
        in_c = depth > 0 or l.lstrip().startswith(("/-", "--"))
        depth += l.count("/-") - l.count("-/")
        if in_c or not l.strip() or l.strip() == "module" or IMP.match(l): continue
        first_code = i; break
    if first_code is None: return text
    head = ls[:first_code]
    imps = [i for i, l in enumerate(head) if IMP.match(l)]
    if not imps: return text
    # the block = imports contiguous (blank lines allowed) after `module`
    mod = next((i for i, l in enumerate(head) if l.strip() == "module"), -1)
    k, last = mod + 1, mod
    while k < len(head) and (IMP.match(head[k]) or not head[k].strip()):
        if IMP.match(head[k]): last = k
        k += 1
    late = [i for i in imps if i > last]
    if not late: return text
    moved = [head[i] for i in late]
    rest = [l for i, l in enumerate(head) if i not in set(late)]
    rest[last + 1:last + 1] = moved
    return "\n".join(rest + ls[first_code:])

def main():
    repo = sys.argv[sys.argv.index("--repo") + 1] if "--repo" in sys.argv else "."
    n = 0
    for m, f in P.step_files(repo).items():
        p = os.path.join(repo, f); t = open(p).read(); u = fix(t)
        if u != t:
            n += 1
            if "--check" not in sys.argv: open(p, "w").write(u)
    print(n, "headers fixed" if "--check" not in sys.argv else "headers to fix")

if __name__ == "__main__":
    main()
