"""Reflow Lean doc comments (/-- ... -/ and /-! ... -/) to <= 100 columns. A paragraph is a run of lines; blank
lines and lines starting with '- ' or '|' or 4+ spaces of extra indent start a new one. Usage: reflow.py FILE..."""
import re, sys, textwrap
W = 100
for fn in sys.argv[1:]:
    src = open(fn).read()
    def fix(m):
        indent, opener, body, closer = m.group(1), m.group(2), m.group(3), "-/"
        lines = body.split("\n"); paras = []; cur = []
        def flush():
            if cur: paras.append(("p", cur[0][0], " ".join(x[1] for x in cur))); cur.clear()
        for l in lines:
            s = l.strip(); lead = len(l) - len(l.lstrip())
            if not s: flush(); paras.append(("blank", 0, "")); continue
            if s.startswith(("- ", "|", "```")) or (cur and lead > cur[0][0] + 3 and not s.startswith(("- ",))):
                flush()
            cur.append((lead, s))
        flush()
        out = []; first = True
        for kind, lead, text in paras:
            if kind == "blank": out.append(""); continue
            ind = " " * (len(indent) + (len(opener) + 1 if first else 0)) if first else " " * lead
            sub = "  " if text.startswith("- ") else ""
            w = textwrap.wrap(text, W - len(ind), subsequent_indent=sub, break_long_words=False, break_on_hyphens=False)
            for k, x in enumerate(w):
                out.append(x if first and k == 0 else (ind if not first else " " * lead) + x)
            first = False
        txt = "\n".join(out).rstrip()
        res = indent + opener + " " + txt
        if len(res.split("\n")[-1]) + 3 <= W: return res + " -/"
        return res + "\n" + indent + "-/"
    src = re.sub(r"(?m)^([ \t]*)(/--|/-!) ?(.*?)\s*-/", fix, src, flags=re.S)
    open(fn, "w").write(src)
