#!/usr/bin/env python3
"""Wrap Lean lines to at most 100 columns (C6) for the generated ModelIface.Decode modules (D614).
Breaks only at a space outside string literals and comments, preferring the deepest bracket nesting.
Continuation lines get the line's indent plus 4 (plus 2 more per further continuation), which Lean reads as a
continuation of the same term or tactic. Usage: c6wrap.py FILE... (rewrites in place)."""
import re
import sys

LIMIT = 100


def candidates(line):
    """(position, depth) of each space where a break is allowed: outside strings and comments, and not inside
    braces (a structure instance's field value must not move left of its field)."""
    stack, out, in_str, i = [], [], False, 0
    while i < len(line):
        c = line[i]
        if in_str:
            if c == "\\": i += 1
            elif c == '"': in_str = False
        elif c == '"': in_str = True
        elif line.startswith("--", i): break
        elif c in "([{⟨": stack.append(c)
        elif c in ")]}⟩":
            if stack: stack.pop()
        elif c == " " and i > 0 and line[i - 1] != " " and "{" not in stack:
            out.append((i, len(stack)))
        i += 1
    return out


def wrap_line(line):
    indent = len(line) - len(line.lstrip(" "))
    first, rest, cont = line, [], " " * (indent + 4)
    while len(first) > LIMIT:
        cs = [(p, d) for p, d in candidates(first) if len(cont) < p <= LIMIT and p > indent]
        if not cs:
            break
        best_depth = max(d for _, d in cs)
        # the last allowed space at the deepest depth that still leaves the head non-trivial
        p = max(p for p, d in cs if d == best_depth or best_depth == 0)
        head, tail = first[:p], first[p + 1:]
        rest.append(head) if rest else None
        if not rest:
            rest.append(head)
        first = cont + tail
    return rest + [first] if rest else [first]


LONG = re.compile(r"(?<![A-Za-z0-9_.'])[A-Za-z_][A-Za-z0-9_.']{90,}")


def isolate_long(line):
    """A line holding an identifier too long to share a line: break before and after it, so that it stands alone
    (C6 accepts a line that is only indentation plus one identifier, R3.11). Used only inside brackets, where Lean
    does not check columns."""
    m = LONG.search(line)
    if not m or len(line) <= LIMIT:
        return [line]
    indent = len(line) - len(line.lstrip(" "))
    head, name, tail = line[:m.start()].rstrip(), m.group(0), line[m.end():].strip()
    out = [head] if head.strip() else []
    out.append(" " * min(indent + 2, 8) + name)
    if tail:
        out.append(" " * (indent + 4) + tail)
    return out


def wrap(text):
    out = []
    for line in text.split("\n"):
        for part in isolate_long(line):
            out.extend(wrap_line(part) if len(part) > LIMIT and not LONG.fullmatch(part.strip()) else [part])
    return "\n".join(out)


if __name__ == "__main__":
    bad = 0
    for f in sys.argv[1:]:
        s = open(f).read()
        w = wrap(s)
        open(f, "w").write(w)
        bad += sum(1 for l in w.split("\n") if len(l) > LIMIT and not LONG.fullmatch(l.strip()))
    print(f"c6wrap: {len(sys.argv) - 1} files, {bad} lines still over {LIMIT}")
    sys.exit(1 if bad else 0)
