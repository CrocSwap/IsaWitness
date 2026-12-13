#!/usr/bin/env python3
"""Wrap tactic lines over 100 columns: break after '; ' or before ' | ' (preferred), else at a space,
with continuation indented 4 past the column where the broken tactic starts. Comments: plain wrap."""
import sys, re
W = 100
def tactic_start(s, upto):
    """Column where the tactic containing position `upto` starts: after the last '(', '; ', '| ' before it."""
    best = len(s) - len(s.lstrip())
    for m in re.finditer(r"\(|; |\| ", s[:upto]):
        best = m.end()
    return best
def wrap(line):
    out = []
    while len(line) > W:
        if line.lstrip().startswith("--"):
            ind = line[:len(line) - len(line.lstrip())]
            cut = line.rfind(" ", 0, W); out.append(line[:cut]); line = ind + "-- " + line[cut + 1:]; continue
        cands = [m.end() for m in re.finditer(r"; ", line[:W])] + [m.start() + 1 for m in re.finditer(r" \| ", line[:W])]
        cands = [c for c in cands if c > len(line) - len(line.lstrip()) + 8]
        if cands:
            cut = max(cands); head, rest = line[:cut].rstrip(), line[cut:].lstrip()
            ind = tactic_start(line, cut) if not rest.startswith("|") else line.find("|", len(line) - len(line.lstrip()))
            if rest.startswith("|"):
                # align the next alternative with the first '| ' of this `first` block
                m = re.search(r"first \|", line); ind = m.start() + 6 if m else ind
            else:
                ind = tactic_start(line, cut) if line[cut - 2:cut] != "; " else tactic_start(line, cut - 2)
        else:
            cut = line.rfind(" ", 0, W); head, rest = line[:cut], line[cut + 1:]
            ind = tactic_start(line, cut) + 4
        out.append(head); line = " " * ind + rest
    out.append(line)
    return out
for p in sys.argv[1:]:
    src = open(p, encoding="utf-8").read().split("\n")
    new = [x for l in src for x in wrap(l)]
    open(p, "w", encoding="utf-8").write("\n".join(new))
