#!/usr/bin/env python3
"""Porting tool (D691, D713): the KA (`KeepsA64EL0`) propGen modules on `replay_named`.

  gen_ka_replay.py lib [step|v10]      write KaReplay (KAREPLAY_OUT, default its Step path)
  gen_ka_replay.py rec MOD OUT         the v10 module with its scripts recording (porting step)
  gen_ka_replay.py rep MOD LOG OUT     the v10 module replaying the tables recorded in LOG
  gen_ka_replay.py emit REPO LOGDIR [ONLY]   port surge-program-a's KA modules into REPO (Step paths)

The KA step is v10's `ka_step_no_unfold` (A64EL0), flattened into one list of alternatives. A module's
script `repeat' (first | p.. | ka_step_no_unfold | q..)` (or `ka_steps_no_unfold`, with no p, q)
becomes `ka_replay_with [p..] [q..]`: the module's own alternatives stay in the module, where the
lemmas they cite are. The fast-rule table `ka_p<n>` is the KA one shifted past n alternatives in front.

Scripts converted: every propGenNames `let script`, and a hand theorem's script when it is the one KA
script of its declaration and runs once (no `<;>`, `·`, match arms or `all_goals` in the declaration):
`replay_named` keys by declaration, one script each.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_row_replay as R  # noqa: E402

V10 = R.V10
OUT_LIB = os.environ.get("KAREPLAY_OUT", "IsaWitness/ModelIface/Step/Decode/Outcome/Internal/KaReplay.lean")
LIB_MOD = "IsaWitness.ModelIface.Step.Decode.Outcome.Internal.KaReplay"
A64 = "UserView.Decode.Outcome.Internal.A64EL0"
NS = "IsaWitness.Std.UserView.Decode"
MAX_PRE = 4           # fast-rule tables ka_p0 .. ka_p<MAX_PRE>
# fast rules: (index, head or None for bind, lemma, the alternative it stands for: checked)
FAST = [(4, None, "ka_bind", "(ev_head Bind.bind; refine ka_bind ?_ (fun _ => ?_))"),
        (7, "Pure.pure", "ka_pure", "(ev_head Pure.pure; exact ka_pure _)"),
        (9, "ArmFull.readReg", "ka_read", "(ev_head ArmFull.readReg; exact ka_read _)"),
        (12, "ArmFull.sailThrow", "ka_throwUser", "(ev_head ArmFull.sailThrow; exact ka_throwUser _)")]


def ka_alts():
    lines = open(V10 + A64.replace(".", "/") + ".lean").read().split("\n")
    s = lines.index('macro "ka_step_no_unfold" : tactic => `(tactic| first')
    alts, cur = [], None
    for l in lines[s + 1:]:
        if l.startswith("  | "):
            if cur is not None:
                alts.append(cur)
            cur = l[4:]
        elif l.startswith("    ") and cur is not None:
            cur += "\n" + l
        else:
            break
    alts.append(cur.rstrip())
    assert alts[-1].endswith(")"), alts[-1]
    alts[-1] = alts[-1][:-1]
    for k, _, _, a in FAST:
        assert alts[k] == a, (k, alts[k])
    return alts


def split_top(s, sep="|"):
    """Split at `sep` outside parentheses/brackets."""
    parts, depth, cur = [], 0, ""
    for c in s:
        depth += c in "(["
        depth -= c in ")]"
        if depth == 0 and c == sep:
            parts.append(cur)
            cur = ""
        else:
            cur += c
    parts.append(cur)
    return parts


def split_first(a, ind=6):
    """`(ev_head h; first | t1 | t2)` too long for one line -> one `| t` per line. A term continued on
    a new line must lie right of `first`'s position, so a plain wrap does not parse; `first` takes its
    alternatives on lines of their own, all at one column."""
    k = a.find("; first | ")
    if len("    (" + a + "),") <= R.LINE_MAX or k < 0:
        return a
    head, rest = a[:k + len("; first")], a[k + len("; first "):]
    parts = [p.strip() for p in split_top(rest)]
    assert parts[0] == "", a
    out = head + "".join(f"\n{' ' * ind}| {p}" for p in parts[1:])
    assert all(len(l) <= R.LINE_MAX - 2 for l in out.split("\n")), out
    return out


def lib(target="step"):
    base = ka_alts()
    a64 = "IsaWitness.Std." + A64 if target == "v10" else "IsaWitness.ModelIface.Step." + A64.removeprefix("UserView.")
    out = ["/-",
           "Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.",
           "-/",
           "module",
           "public meta import IsaWitness.ModelIface.Core.Tools.Replay",
           f"public import {a64}",
           "",
           "/-! # Replay of the `KeepsA64EL0` propGen scripts",
           "",
           "Ported with tools/modeliface_step/gen_ka_replay.py. `ka_replay_with [p..] [q..]` replays the",
           "script `#replay_table` loaded for the declaration over the alternatives `p..`, then the",
           f"{len(base)} of `ka_step_no_unfold` in its order, then `q..`: v10's",
           "`repeat' (first | p.. | ka_step_no_unfold | q..)`. `ka_rec_with` records it (porting step).",
           "The fast-rule table of a script with n alternatives in front is `ka_p<n>`. -/",
           "",
           "open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions",
           "open IsaWitness.Std IsaWitness.Std.UserView",
           "open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure",
           "",
           f"namespace {NS}",
           "public section",
           "",
           "open Lean Meta IsaWitness.Replay in",
           "/-- Fast paths: `ka_bind`, `ka_pure`, `ka_read`, `ka_throwUser`, built in MetaM; `n`",
           "alternatives in front. -/",
           "meta def kaFast (n : Nat) : Array FastRule := #["]
    rules = []
    for k, head, lem, _ in FAST:
        c = f"(mkConstWithFreshMVarLevels ``{NS}.{lem})"
        if head is None:
            rules.append(f"  FastRule.bind ({k} + n) false {c}")
        else:
            rules.append(f"  {{ idx := {k} + n, isRun := false, head := ``{head},\n    rule := {c}, goals := [] }}")
    out += [",\n".join(rules) + "]", ""]
    for n in range(MAX_PRE + 1):
        out += [f"meta initialize IsaWitness.Replay.registerFast `ka_p{n} (kaFast {n})"]
    altlist = ",\n".join("    (" + split_first(a) + ")" for a in base)
    out += ["",
            "open Lean Elab Tactic in",
            "/-- The alternatives of `ka_step_no_unfold`, as syntax of this module. -/",
            "meta def kaAlts : TacticM (Array Syntax) := do",
            "  let s ← `(tactic| replay_named [",
            altlist + "])",
            "  return s.raw[2].getSepArgs",
            "",
            "syntax (name := kaRecWith)",
            '  "ka_rec_with " "[" sepBy(tacticSeq, ", ") "]" " [" sepBy(tacticSeq, ", ") "]" : tactic',
            "syntax (name := kaReplayWith)",
            '  "ka_replay_with " "[" sepBy(tacticSeq, ", ") "]" " [" sepBy(tacticSeq, ", ") "]" : tactic',
            "",
            "open Lean Elab Tactic in",
            "/-- The record walk saves and restores the state around every alternative: the porting step",
            "gets the 1600000 heartbeats of v10's costly propGen functions. -/",
            "@[tactic kaRecWith] meta def evalKaRecWith : Tactic := fun stx => do",
            "  let pre := stx[2].getSepArgs",
            "  let alts := pre ++ (← kaAlts) ++ stx[5].getSepArgs",
            "  withTheReader Core.Context (fun c => { c with maxHeartbeats := 1600000 * 1000 }) do",
            "    let d ← IsaWitness.Replay.currentDecl",
            "    let (ks, gs) ← IsaWitness.Replay.record alts .keep",
            '    logInfo m!"replay_entry ka_p{pre.size} ({d}, {IsaWitness.Replay.scriptLit ks})"',
            "    setGoals gs",
            "",
            "open Lean Elab Tactic in",
            "@[tactic kaReplayWith] meta def evalKaReplayWith : Tactic := fun stx => do",
            "  let alts := stx[2].getSepArgs ++ (← kaAlts) ++ stx[5].getSepArgs",
            "  evalTactic (Syntax.node .none ``IsaWitness.Replay.replayNamed #[mkAtom \"replay_named \",",
            "    mkAtom \"[\", mkNullNode (mkSepArray alts (mkAtom \",\")), mkAtom \"]\"])",
            "",
            "end", f"end {NS}", ""]
    text = "\n".join(R.wrap_code(l) for l in "\n".join(out).split("\n"))
    os.makedirs(os.path.dirname(OUT_LIB) or ".", exist_ok=True)
    open(OUT_LIB, "w").write(text)
    print(f"{OUT_LIB}: {len(base)} alternatives")


# ---- module rewriting

def balanced_end(text, i):
    """Index just past the parenthesis closing the one opened at text[i] == '('."""
    depth = 0
    for j in range(i, len(text)):
        depth += text[j] == "("
        depth -= text[j] == ")"
        if depth == 0:
            return j + 1
    raise ValueError("unbalanced")


def as_with(script):
    """A KA script -> (pre, post) alternatives, or None if it is not one."""
    s = " ".join(script.split())
    if s == "ka_steps_no_unfold":
        return [], []
    m = re.fullmatch(r"repeat' \(first (\|.*)\)", s)
    if not m:
        return None
    alts = [a.strip() for a in split_top(m.group(1))][1:]
    if alts.count("ka_step_no_unfold") != 1:
        return None
    k = alts.index("ka_step_no_unfold")
    return alts[:k], alts[k + 1:]


def with_text(pre, post, mode, ind):
    paren = [a if a.startswith("(") and balanced_end(a, 0) == len(a) else f"({a})" for a in pre + post]
    p, q = paren[:len(pre)], paren[len(pre):]
    one = f"ka_{mode}_with [{', '.join(p)}] [{', '.join(q)}]"
    if ind + len(one) <= R.LINE_MAX - 2:
        return one
    sp = " " * (ind + 4)
    return f"ka_{mode}_with\n{sp}[{', '.join(p)}]\n{sp}[{', '.join(q)}]"


ELAB_SCRIPT = re.compile(r"let script ← `\((?:Lean\.)?Parser\.Tactic\.tacticSeq\| ")
HAND = re.compile(r"ka_steps_no_unfold\b|repeat' \(first\b")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected )?(?:theorem|lemma|def|elab|macro|open|#|/--|/-!|"
                  r"namespace|end\b|section|set_option)", re.M)
MULTI = re.compile(r"<;>|·|^\s*\| |\ball_goals\b|\bany_goals\b|^\s*case |^\s*next\b", re.M)


KA_GEN = re.compile(r"^#ka_gen (\S+)$", re.M)


def convert(text, mode):
    """Rewrite the KA scripts of a module (see the module doc). Returns (text, elab, hand, kept).
    `#ka_gen f` (A64EL0: propGenRun f KeepsA64EL0 KAAuto with `ka_steps`, i.e.
    `repeat' (first | ka_steps_no_unfold | ev_unfold_head)`) becomes the same `#prop_gen` with the
    alternatives flattened."""
    out, pos = [], 0
    n_elab = n_hand = kept = 0
    text, n_gen = KA_GEN.subn(lambda m: (f"#prop_gen {m.group(1)} {NS}.KeepsA64EL0\n    {NS}.KAAuto by "
                                         f"ka_{mode}_with [] [(ev_unfold_head)]"), text)
    n_elab += n_gen
    for m in ELAB_SCRIPT.finditer(text):
        open_ = text.rindex("(", 0, m.end())
        end = balanced_end(text, open_)
        script = text[m.end():end - 1]
        pw = as_with(script)
        if pw is None:
            raise SystemExit(f"unknown propGen script {script!r}")
        out.append(text[pos:m.end()] + with_text(*pw, mode, 4) + ")")
        pos = end
        n_elab += 1
    out.append(text[pos:])
    text = "".join(out)
    starts = [m.start() for m in DECL.finditer(text)] + [len(text)]
    res, last = [], 0
    for a, b in zip(starts, starts[1:]):
        chunk = text[a:b]
        if not re.match(r"(?:@\[[^\]]*\]\s*)?(?:private |protected )?(?:theorem|lemma)\b", chunk):
            continue
        hits = []
        for h in HAND.finditer(chunk):
            if h.group(0).startswith("repeat"):
                e = balanced_end(chunk, chunk.index("(", h.start()))
            else:
                e = h.end()
            pw = as_with(chunk[h.start():e])
            if pw is not None:
                hits.append((h.start(), e, pw))
        if not hits:
            continue
        if len(hits) != 1 or MULTI.search(chunk):
            kept += len(hits)
            continue
        s, e, pw = hits[0]
        ind = s - (chunk.rfind("\n", 0, s) + 1)
        res.append(text[last:a + s] + with_text(*pw, mode, ind))
        last = a + e
        n_hand += 1
    res.append(text[last:])
    return "".join(res), n_elab, n_hand, kept


SHOW01 = re.compile(r"^(\s*)(rcases )?\(show (\w+) = 0#1 ∨ \3 = 1#1 by rcases \3 with ⟨⟨v, hv⟩⟩; match v, hv with "
                    r"\| 0, _ => exact Or\.inl rfl \| 1, _ => exact Or\.inr rfl\)(.*)$", re.M)


def depth_breaks(line, start, opens="([{⟨", closes=")]}⟩"):
    """Positions of the spaces in line[start:] at bracket depth 0 relative to `start`."""
    out, d = [], 0
    for i in range(start, len(line)):
        c = line[i]
        d += c in opens
        d -= c in closes
        if c == " " and d == 0:
            out.append(i)
    return out


def wrap_line(line):
    """C6 for a v10 hand-proof line: break where Lean reads the continuation the same (inside a
    bracket list, between rcases patterns, between a term's arguments), continuation to the right
    of the construct's start. Lines with no such place are returned whole (and C6 reports them)."""
    if len(line) <= R.LINE_MAX or re.fullmatch(r"\s*[\w.«»]+", line):
        return [line]
    ind = len(line) - len(line.lstrip())
    body = line.lstrip()
    if body.startswith("--"):
        k = line.rfind(" ", ind + 4, R.LINE_MAX + 1)
        return [line[:k]] + wrap_line(" " * ind + "-- " + line[k + 1:])
    if body.startswith("/--"):
        k = line.rfind(" ", ind + 4, R.LINE_MAX + 1)
        return [line[:k]] + wrap_line(" " * (ind + 4) + line[k + 1:])
    # match arms: two `| pat => ..` arms on one line -> the second on its own line, same column
    if body.startswith("| "):
        d, ks = 0, []
        for i in range(ind + 2, len(line) - 3):
            d += line[i] in "([{⟨"
            d -= line[i] in ")]}⟩"
            if d == 0 and line.startswith(" | ``", i):
                ks.append(i)
        if ks:
            return wrap_line(line[:ks[0]]) + wrap_line(" " * ind + line[ks[0] + 1:])
    # `first | a | b` on one line -> `first`, then one `| a` per line, all at one column (the position
    # `first` takes for its alternatives is that of the first `|`)
    k = line.find("first | ")
    if k > 0 and line[:k].count('"') % 2 == 0:
        parts = [p.strip() for p in split_top(line[k + len("first "):])]
        if parts[0] == "" and len(parts) > 2:
            col = ind + 4
            return wrap_line(line[:k + len("first")]) + [l for p in parts[1:] for l in wrap_line(" " * col + "| " + p)]
    # a first alternative `| (t1; t2; ..)`: break after a `;` inside it, continuing at t1's column
    m = re.match(r"(\s*\| \()", line)
    if m:
        col = m.end()
        d, ks = 0, []
        for i in range(col, min(len(line) - 1, R.LINE_MAX)):
            d += line[i] in "([{⟨"
            d -= line[i] in ")]}⟩"
            if d == 0 and line[i:i + 2] == "; ":
                ks.append(i)
        if ks:
            return [line[:ks[-1] + 1]] + wrap_line(" " * col + line[ks[-1] + 2:])
    # one long match arm `| pat => rhs`: rhs on its own line
    if body.startswith("| ``"):
        d = 0
        for i in range(ind + 2, len(line) - 4):
            d += line[i] in "([{⟨"
            d -= line[i] in ")]}⟩"
            if d == 0 and line.startswith(" => ", i):
                return [line[:i + 3]] + wrap_line(" " * (ind + 4) + line[i + 4:])
    # `{ p with f := a, g := b, .. }`: break after a field's comma, aligned with the first field
    m = re.search(r"\{ [\w.]+ with ", line)
    if m and m.start() < 60:
        k = line.rfind(", ", m.end(), R.LINE_MAX - 1)
        if k > m.end() and line[m.end():k].count("(") == line[m.end():k].count(")"):
            return [line[:k + 1]] + wrap_line(" " * m.end() + line[k + 2:])
    # a term tactic line (`exact/refine/apply t ..`, `have h := t ..`): break between t's top-level
    # arguments (a `=>` inside parentheses does not matter), right of the line's start
    m = re.match(r"\s*(?:exact|refine|apply|have [^:]*:=|let [^:]*:=|show) ", line)
    if m:
        ks = [k for k in depth_breaks(line, m.end()) if m.end() + 4 < k <= R.LINE_MAX]
        if ks:
            return [line[:ks[-1]]] + wrap_line(" " * (ind + 4) + line[ks[-1] + 1:])
    # a command's clause line (`as X reusing [] .. by tac`): break at a space (no column checks)
    if re.match(r"\s+(as|using|reusing|inlining|take|excluding) ", line):
        ks = [k for k in depth_breaks(line, ind) if ind + 8 < k <= R.LINE_MAX]
        if ks:
            return [line[:ks[-1]]] + wrap_line(" " * ind + line[ks[-1] + 1:])
    # a first alternative `| refine/exact t a b ..`: break between t's arguments, right of the tactic
    m = re.match(r"(\s*)\| (refine|exact|apply) ", line)
    if m:
        ks = [k for k in depth_breaks(line, m.end()) if m.end() + 8 < k <= R.LINE_MAX]
        if ks:
            return [line[:ks[-1]]] + wrap_line(" " * (len(m.group(1)) + 6) + line[ks[-1] + 1:])
    # `.. : T := t` on one line: t on its own line
    k = line.find(" := ")
    if k > ind and line[:k].count("(") == line[:k].count(")") and len(line) - k - 4 + ind + 2 <= R.LINE_MAX:
        return wrap_line(line[:k + 3]) + [" " * (ind + 2) + line[k + 4:]]
    # a string literal crossing the limit: a string gap (`\` at the line end; the next line's leading
    # whitespace is not part of the string) after a comma inside it
    q = line.find('"')
    if q >= 0:
        e = line.find('"', q + 1)
        if e > R.LINE_MAX:
            k = line.rfind(",", q, R.LINE_MAX - 1)
            if k > q:
                return [line[:k + 1] + "\\"] + wrap_line(" " * (ind + 2) + line[k + 1:])
    # `(name args)` whose name alone is too long for its line: `(` / the name alone (C6 identifier
    # exemption) / the rest, inside the parentheses (read without position checks)
    m = re.match(r"(\s*)(\(+)([\w.«»]{60,})( .*)?$", line)
    if m and len(m.group(1) + m.group(2) + m.group(3)) > R.LINE_MAX:
        c = len(m.group(1)) + len(m.group(2))
        return ([m.group(1) + m.group(2), " " * c + m.group(3)] +
                ([" " * c + m.group(4).strip()] if m.group(4) else []))
    # a declaration whose keyword and name alone are too long: the keyword alone, then the name alone
    # (the C6 identifier exemption), then the rest
    m = re.match(r"(\s*)((?:private |protected )?(?:theorem|lemma|def|abbrev)) ([^\s(]+)(.*)$", line)
    if m and len(m.group(1) + m.group(2) + " " + m.group(3)) > R.LINE_MAX:
        rest = [m.group(1) + "    " + m.group(4).strip()] if m.group(4).strip() else []
        return ([m.group(1) + m.group(2), m.group(1) + "    " + m.group(3)] +
                [l for r in rest for l in wrap_line(r)])
    # a command (`#prop_gen f H P [lo hi] by tac`): arguments on continuation lines (no column checks
    # in a command's arguments); `by tac` whole, on its own line if it does not fit
    if body.startswith("#") and ind == 0:
        head, sep, tac = line.partition(" by ")
        out, cur = [], ""
        for t in head.split(" "):
            if cur and len(cur) + 1 + len(t) > R.LINE_MAX:
                out.append(cur)
                cur = "    " + t
            else:
                cur = f"{cur} {t}" if cur else t
        if sep:
            if len(cur) + len(sep) + len(tac) <= R.LINE_MAX:
                cur += sep + tac
            else:
                out.append(cur)
                cur = "    by " + tac
        return out + [cur]
    # inside the last bracket list that crosses the limit: break after a comma, align after `[`
    # (also when the list closes before the limit and what follows it overflows: `simp only [..] at h`
    # must not break before `h`)
    for m in reversed(list(re.finditer(r"[\[⟨]", line[:R.LINE_MAX]))):
        b = m.start()
        k = line.rfind(", ", b, R.LINE_MAX - 1)
        close = "]" if line[b] == "[" else "⟩"
        if k > b and close not in line[b:k] and b < 60 and \
                line[b:k].count("(") == line[b:k].count(")") and line[b:k].count("⟨") - (line[b] == "⟨") == line[b:k].count("⟩"):
            return [line[:k + 1]] + wrap_line(" " * (b + 1) + line[k + 2:])
    # `simpa [..] using e` / `simp .. using`: `using e` on its own line (read as part of the tactic)
    k = line.rfind(" using ")
    if k > ind and len(line[k + 1:]) + ind + 4 <= R.LINE_MAX and line[:k].count("(") == line[:k].count(")"):
        return wrap_line(line[:k]) + [" " * (ind + 4) + line[k + 1:]]
    # `t1; t2` at depth 0 -> t2 on its own line at the column where the tactic sequence starts
    if "<;>" not in body:
        m = re.match(r"\s*(?:\| [^=]*=> |· )?", line)
        col = m.end()
        semis = [i for i in range(col, len(line) - 1) if line[i:i + 2] == "; " and
                 line[col:i].count("(") == line[col:i].count(")") and
                 line[col:i].count("[") == line[col:i].count("]")]
        fits = [i for i in semis if i < R.LINE_MAX] or semis[:1]
        if fits:
            k = fits[-1]
            return wrap_line(line[:k]) + wrap_line(" " * col + line[k + 2:])
    # rcases patterns: break before a ` | `, align at the first pattern
    m = re.match(r"\s*(?:· )?(?:rcases|obtain) [^()]*? with ", line)
    if m:
        k = line.rfind(" | ", m.end(), R.LINE_MAX - 1)
        if k > 0:
            return [line[:k]] + wrap_line(" " * m.end() + line[k + 1:])
    # a term's arguments (`exact f a ..`, a statement line): break at a top-level space
    if not re.search(r";|=>|\bby\b(?!$)", body.removesuffix(":= by")):
        start = ind + (len("exact ") if body.startswith("exact ") else 0)
        ks = [k for k in depth_breaks(line, start) if ind + 8 < k <= R.LINE_MAX]
        if ks:
            return [line[:ks[-1]]] + wrap_line(" " * (ind + 4) + line[ks[-1] + 1:])
    # `.. => do rest`: the do block on its own line, right of the line's start
    k = line.rfind(" do ", 0, R.LINE_MAX)
    if k > ind and len(line) - k - 4 + ind + 4 <= R.LINE_MAX:
        return [line[:k + 3]] + wrap_line(" " * (ind + 4) + line[k + 4:])
    # inside parentheses (read without position checks; not braces: a structure instance checks):
    # break at a space of the outermost group crossing the limit, continuation one right of its `(`
    for b in (i for i, c in enumerate(line[:60]) if c == "("):
        try:
            e = balanced_end(line, b)
        except ValueError:
            continue
        if e <= R.LINE_MAX and len(line) - len(line[e:].lstrip()) <= R.LINE_MAX and e < len(line) - 3:
            continue
        d, ks = 0, []
        for i in range(b + 1, min(e, R.LINE_MAX)):
            d += line[i] in "([{⟨"
            d -= line[i] in ")]}⟩"
            if line[i] == " " and d == 0 and i > b + 8:
                ks.append(i)
        if ks:
            return [line[:ks[-1]]] + wrap_line(" " * (b + 1) + line[ks[-1] + 1:])
    # a line that closes a group opened above (`(f _)) s r h`): break at a space outside it, the
    # rest being further arguments of the enclosing application, at the line's indentation
    d, ks = 0, []
    for i in range(ind, min(len(line), R.LINE_MAX + 1)):
        d += line[i] in "([{⟨"
        d -= line[i] in ")]}⟩"
        if line[i] == " " and d < 0:
            ks.append(i)
    if ks and "{" not in line[:ks[-1]]:
        return [line[:ks[-1]]] + wrap_line(" " * ind + line[ks[-1] + 1:])
    if d < 0 or sum(c in "([⟨" for c in line) < sum(c in ")]⟩" for c in line):
        ks = [k for k in depth_breaks(line, ind) if ind + 8 < k <= R.LINE_MAX]
        if ks and "{" not in line[:ks[-1]]:
            return [line[:ks[-1]]] + wrap_line(" " * (ind + 2) + line[ks[-1] + 1:])
    return [line]


def wrap_proofs(text):
    """C6 over the v10 hand proofs of a ported module, before port_module's wrap_long (which breaks
    the long lines left, at " (": inside a structure instance that does not parse)."""
    def show01(m):
        ind, x = m.group(1), m.group(3)
        head = f"{ind}rcases\n" if m.group(2) else ""
        ind = ind + "    " if m.group(2) else ind
        return (f"{head}{ind}(show {x} = 0#1 ∨ {x} = 1#1 by\n{ind}  rcases {x} with ⟨⟨v, hv⟩⟩\n"
                f"{ind}  match v, hv with\n{ind}  | 0, _ => exact Or.inl rfl\n"
                f"{ind}  | 1, _ => exact Or.inr rfl){m.group(4)}")
    text = SHOW01.sub(show01, text)
    return "\n".join(l for line in text.split("\n") for l in wrap_line(line))


def port_wrap(text):
    """l6-2's wrap_long (gen_step_port, REPO/tools/modeliface_step), so that the v10 rec/rep text has
    the hand-proof layout of the port."""
    sys.path.insert(0, os.path.join(os.environ.get("REPO", os.path.expanduser("~/fleet/rw/step-rows")),
                                    "tools/modeliface_step"))
    import gen_step_port as gp
    return gp.wrap_long(text)


def add_import(text, target):
    lib_mod = LIB_MOD if target == "step" else "IsaWitness.Std." + A64.rsplit(".", 1)[0] + ".KaReplay"
    last = list(R.IMPORT_LINE.finditer(text))[-1]
    eol = text.index("\n", last.start())
    return text[:eol + 1] + f"import {lib_mod}\n" + text[eol + 1:]


ENTRY = re.compile(r"replay_entry (ka_p\d+) \(([^,\s]+), #\[([0-9, ]*)\]\)")


def entries(log):
    """{tag: {decl: script}} from a record log."""
    got = {}
    for m in ENTRY.finditer(open(log).read()):
        tag, d, ks = m.group(1), m.group(2), m.group(3).replace(" ", "")
        for t, g in got.items():
            if d in g and (t != tag or g[d] != ks):
                raise SystemExit(f"{d}: two different scripts")
        got.setdefault(tag, {})[d] = ks
    return got


def add_tables(text, got):
    """The tables, after the module's first `namespace` line (before any declaration that replays)."""
    m = re.search(r"^namespace .*\n", text, re.M)
    tabs = "".join("\n" + R.table(got[t], t) for t in sorted(got))
    return text[:m.end()] + tabs + text[m.end():]


def has_ka(text):
    return bool(ELAB_SCRIPT.search(text) or KA_GEN.search(text))


def src_of(mod):
    return open(V10 + mod.removeprefix("IsaWitness.Std.").replace(".", "/") + ".lean").read()


# held (l6-2, 14:31Z): its per-form theorems are D706 Forms-private facts; split with ct-1 pending
# FetchCongr held (l6-2, 15:02Z): cites Arch-private IgpCongr; waits for its ArchFacts row (runtime-arch)
HOLD = {"IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetryProofs",
        "IsaWitness.Std.UserView.Fetch.Internal.FetchCongr"}


def emit(repo, logdir, only=None, has=None, conv=None, ents=None, imp=None, label="KA"):
    """Port surge-program-a's modules of this tool into REPO (Step paths) on replay_named, with the
    tables of their record logs: R.porter (l6-2's port with promotion), the conversion, wrap_proofs,
    l6-2's wrap_long, the tables."""
    has, conv, ents = has or has_ka, conv or (lambda t: convert(t, "replay")[0]), ents or entries
    imp = imp or (lambda t: add_import(t, "step"))
    gp, pm, port, unmapped = R.porter(repo)
    sel = set(open(only).read().split()) if only else None
    done = missing = changed = 0
    for r in pm:
        if r[2] != "surge-program-a" or (sel is not None and r[0] not in sel):
            continue
        if not has(src_of(r[0])) or r[0] in HOLD:
            continue
        log = os.path.join(logdir, r[0].split(".")[-1] + ".rec.log")
        if not os.path.exists(log):
            missing += 1
            continue
        txt = gp.wrap_long(wrap_proofs(conv(imp(port(r)))))
        txt = add_tables(txt, ents(log))
        changed += gp.write(gp.mod_path(repo, r[1]), txt, False)
        done += 1
    for t in sorted(unmapped):
        print(f"unmapped\t{t}\t{len(unmapped[t])}", file=sys.stderr)
    print(f"emitted {done} {label} modules ({changed} files changed); {missing} without a record log",
          file=sys.stderr)


def main():
    cmd = sys.argv[1]
    if cmd == "lib":
        lib(sys.argv[2] if len(sys.argv) > 2 else "step")
    elif cmd == "rec":
        mod, out = sys.argv[2], sys.argv[3]
        txt, e, h, k = convert(add_import(src_of(mod), "v10"), "rec")
        open(out, "w").write(port_wrap(wrap_proofs(txt)))
        print(f"{mod}\trec\t{e} propGen scripts\t{h} hand scripts\t{k} kept")
    elif cmd == "rep":
        mod, log, out = sys.argv[2], sys.argv[3], sys.argv[4]
        txt, e, h, k = convert(add_import(src_of(mod), "v10"), "replay")
        got = entries(log)
        open(out, "w").write(add_tables(port_wrap(wrap_proofs(txt)), got))
        n = sum(len(g) for g in got.values())
        steps = sum(len(v.split(",")) for g in got.values() for v in g.values())
        print(f"{mod}\t{','.join(sorted(got))}\t{n} entries\t{steps} steps\t{e}+{h} scripts\t{k} kept")
    elif cmd == "emit":
        emit(sys.argv[2], sys.argv[3], sys.argv[4] if len(sys.argv) > 4 else None)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
