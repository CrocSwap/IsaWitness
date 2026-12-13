#!/usr/bin/env python3
"""Wrap Lean 4 source lines to <= LIMIT columns (C6) without changing the token stream.

Break points are spaces outside strings and comments. A continuation line is indented so that
it parses as a continuation:
- inside an open bracket ( [ { ⟨ ⦃ the parser drops position checks, so any indent works; we use
  the bracket column + 1 (at least the line indent + 4);
- at bracket depth 0 we indent past the last block opener on the line (by · => <;> | ; then else do :=),
  so the moved text sits right of any tactic-sequence column opened on this line.
We never break directly after a block opener or an opening bracket: the token after such an opener fixes a
tactic-sequence column, and later lines align to it.
Long string literals get a string gap (backslash, newline, indent). Long `--` comments continue on a new
`--` line. Text inside block comments (doc strings included) wraps at spaces.
A line that cannot be broken is left as it is and reported.
Usage: lean_wrap.py LIMIT FILE...   (rewrites in place; prints per-file counts)
"""
import re, sys

LIMIT = int(sys.argv[1])
OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"
OPENERS = {"by", "·", "=>", "<;>", "|", ";", "then", "else", "do", ":=", "fun", "λ", "←", "with", "at"}
NOBREAK_AFTER = {"by", "·", "=>", "<;>", "|", "then", "else", "do", "first", "try", "repeat", "all_goals",
                 "any_goals", "case", "next", "focus", "on_goal", "calc", "show", "from", "at", "with",
                 "fun", "λ", "intro", "rintro", "obtain", "rcases", "match", "if", "←", "@", "$", "‹", "%"}
TACPAREN = OPENERS | {"first", "try", "all_goals", "any_goals", "repeat", "focus", ""}
DECLKW = {"def", "theorem", "private", "protected", "noncomputable", "instance", "abbrev",
          "partial", "unsafe", "example", "lemma", "initialize", "structure", "inductive", "macro",
          "syntax", "elab", "macro_rules", "elab_rules"}
NOBREAK_BEFORE = {")", "]", "}", "⟩", "⦄", ",", ":", "·", "]"}


def scan(line, st):
    """Classify each char. st: dict(depth, bc) carried across lines. Returns per-char list of
    (kind, depth) with kind in code/str/lc/bc, plus updated state."""
    out = []
    i, n = 0, len(line)
    depth, bc = st["depth"], st["bc"]
    if st.get("str"):
        j = 0
        while j < n and line[j] != '"':
            j += 2 if line[j] == "\\" else 1
        if j >= n:
            st["depth"], st["bc"] = depth, bc
            return [("str", depth)] * n
        out += [("str", depth)] * (j + 1); i = j + 1; st["str"] = False
    while i < n:
        c = line[i]
        if bc:
            if line.startswith("/-", i):
                bc += 1; out += [("bc", depth)] * 2; i += 2; continue
            if line.startswith("-/", i):
                bc -= 1; out += [("bc", depth)] * 2; i += 2; continue
            out.append(("bc", depth)); i += 1; continue
        if line.startswith("--", i):
            out += [("lc", depth)] * (n - i); break
        if line.startswith("/-", i):
            bc = 1; out += [("bc", depth)] * 2; i += 2; continue
        if c == '"':
            j = i + 1
            while j < n and line[j] != '"':
                j += 2 if line[j] == "\\" else 1
            if j >= n:
                st["str"] = True
            out += [("str", depth)] * (min(j, n - 1) - i + 1); i = j + 1; continue
        if c == "'" and (i == 0 or not (line[i - 1].isalnum() or line[i - 1] in "_'!?.₀₁₂₃₄₅₆₇₈₉")):
            m = re.match(r"'(\\.[^']*|[^\\'])'", line[i:])
            if m:
                out += [("str", depth)] * len(m.group(0)); i += len(m.group(0)); continue
        if c == "«":
            j = line.find("»", i)
            j = n - 1 if j < 0 else j
            out += [("str", depth)] * (j - i + 1); i = j + 1; continue
        if c in OPEN:
            out.append(("open", depth)); depth += 1; i += 1; continue
        if c in CLOSE:
            depth = max(0, depth - 1); out.append(("code", depth)); i += 1; continue
        out.append(("code", depth)); i += 1
    st["depth"], st["bc"] = depth, bc
    return out


def tok_before(line, i):
    """The token ending at i (exclusive), skipping spaces."""
    j = i
    while j > 0 and line[j - 1] == " ":
        j -= 1
    k = j
    if k > 0 and (line[k - 1].isalnum() or line[k - 1] in "_'!?.₀₁₂₃₄₅₆₇₈₉"):
        while k > 0 and (line[k - 1].isalnum() or line[k - 1] in "_'!?.₀₁₂₃₄₅₆₇₈₉"):
            k -= 1
    else:
        while k > 0 and line[k - 1] not in " " and not (line[k - 1].isalnum() or line[k - 1] in "_"):
            k -= 1
            if j - k >= 3:
                break
    return line[k:j]


def tok_after(line, i):
    j = i
    while j < len(line) and line[j] == " ":
        j += 1
    k = j
    while k < len(line) and line[k] != " ":
        k += 1
    return line[j:k]


def indent_of(line):
    return len(line) - len(line.lstrip(" "))


def wrap_line(line, st0):
    """Return (list of lines, ok)."""
    if len(line) <= LIMIT:
        st = dict(st0); scan(line, st); return [line], True, st
    st = dict(st0)
    kinds = scan(line, st)
    ind = indent_of(line)
    # whole-line block comment text (doc strings): wrap words
    if kinds and not st0.get("str") and all(k == "bc" for k, _ in kinds[ind:]):
        return wrap_words(line, ind, ""), True, st
    best = None
    last_opener_col = None
    open_cols = []
    for i, (k, d) in enumerate(kinds):
        if k == "open":
            open_cols.append((i, d))
        # track the last opener start column (code, depth 0 relative to line start depth)
        if k == "code" and line[i] != " " and (i == 0 or line[i - 1] == " "):
            t = tok_after(line, i)
            if t in OPENERS:
                last_opener_col = i + len(t) + 1
    # candidates
    cands = []
    for i in range(ind + 1, min(len(line), LIMIT + 1)):
        if line[i] != " " or i + 1 >= len(line) or line[i + 1] == " ":
            continue
        k, d = kinds[i]
        if k != "code" or kinds[i + 1][0] in ("lc",):
            continue
        tb, ta = tok_before(line, i), tok_after(line, i + 1)
        if tb in NOBREAK_AFTER or (tb and tb[-1] in OPEN) or ta in NOBREAK_BEFORE or ta.startswith(":="):
            continue
        cands.append((i, d))
    def cont_for(i, d):
        cols = [ind + 4]
        for j in range(ind, i):
            if kinds[j][0] not in ("code", "open") or line[j] == " ":
                continue
            if kinds[j][0] == "open" and line[j] == "(":
                if tok_before(line, j) in TACPAREN:
                    cols.append(j + 1 + 2)
                continue
            if j == ind or line[j - 1] == " " or line[j - 1] in OPEN:
                t = tok_after(line, j)
                if t in OPENERS:
                    cols.append(j + len(t) + 1 + 2)
                elif t in DECLKW and j > ind:
                    cols.append(j + 2)
        return max(cols)
    valid = [(i, d, cont_for(i, d)) for i, d in cands]
    valid = [v for v in valid if v[2] < v[0] - 10 and v[2] <= 64]
    if valid:
        far = [v for v in valid if v[0] >= max(ind + 30, LIMIT // 2)] or valid
        fits = [v for v in far if v[2] + len(line) - v[0] - 1 <= LIMIT]
        if fits:
            dmin = min(v[1] for v in fits)
            i, d, cont = [v for v in fits if v[1] == dmin][-1]
        else:
            i, d, cont = min(far, key=lambda v: (v[2] - v[0], v[1]))
        head, tail = line[:i].rstrip(), " " * cont + line[i + 1:]
        if len(tail) >= len(line):
            return [line], False, st
        rest, ok, _ = wrap_line(tail, dict(st0, depth=kinds[i][1], str=False, bc=0))
        st2 = dict(st0); scan(line, st2)
        return [head] + rest, ok, st2
    # line comment: continue on a new -- line
    lc = next((i for i, (k, _) in enumerate(kinds) if k == "lc"), None)
    if lc is not None and lc < LIMIT - 10:
        code = line[:lc].rstrip()
        text = line[lc + 2:].strip()
        pre = " " * (ind if not code else indent_of(line)) + "-- "
        lines = [code] if code else []
        return lines + wrap_words(pre + text, len(pre) - 3, "-- "), True, st
    # string literal: string gap
    for i in range(min(len(line), LIMIT) - 1, ind, -1):
        if kinds[i][0] == "str" and line[i] == " " and kinds[i - 1][0] == "str" and line[i - 1] != "\\":
            if i + 1 >= len(line) or line[i + 1] == " " or kinds[i + 1][0] != "str":
                continue
            j = i
            while j > 0 and kinds[j - 1][0] == "str":
                j -= 1
            seg = line[j:i]
            if seg.count("{") != seg.count("}"):
                continue
            head = line[:i + 1] + "\\"
            if len(head) > LIMIT:
                continue
            tail = " " * (ind + 4) + line[i + 1:]
            rest, ok, _ = wrap_line(tail, dict(st0, depth=kinds[i][1], str=True, bc=0))
            return [head] + rest, ok, st
    return [line], False, st


def wrap_words(line, ind, prefix):
    words = line[ind + len(prefix):].split(" ")
    lines, cur = [], " " * ind + prefix
    for w in words:
        if len(cur) + len(w) + 1 > LIMIT and cur.strip() not in ("", prefix.strip()):
            lines.append(cur.rstrip()); cur = " " * ind + prefix + w
        else:
            cur = cur + (" " if cur.strip() not in ("", prefix.strip()) else "") + w
    lines.append(cur.rstrip())
    return lines


PURE_LC = re.compile(r"^( *)-- (\S.*)$")


def reflow_comments(src):
    out = list(src)
    for k in range(len(out) - 1):
        m, m2 = PURE_LC.match(out[k]), PURE_LC.match(out[k + 1])
        if not m or len(out[k]) <= LIMIT or not m2 or m.group(1) != m2.group(1):
            continue
        if re.match(r"[-*•#|]|\d+[.)]|[A-Z]+:", m2.group(2)):
            continue
        words = out[k].split(" ")
        cut = len(words)
        while cut > 0 and len(" ".join(words[:cut])) > LIMIT:
            cut -= 1
        if cut <= len(m.group(1).split(" ")):
            continue
        out[k] = " ".join(words[:cut])
        out[k + 1] = m.group(1) + "-- " + " ".join(words[cut:]) + " " + m2.group(2)
    return out


for path in sys.argv[2:]:
    src = reflow_comments(open(path).read().split("\n"))
    st = {"depth": 0, "bc": 0, "str": False}
    out, bad, changed = [], 0, 0
    for line in src:
        new, ok, st = wrap_line(line, st)
        if len(new) > 1:
            changed += 1
        bad += 0 if ok else 1
        out += new
    longest = max(len(x) for x in out)
    open(path, "w").write("\n".join(out))
    print(f"{changed}\t{bad}\t{longest}\t{path}")
