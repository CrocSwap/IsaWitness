#!/usr/bin/env python3
"""Porting tool (D691, D713): the KA (`KeepsA64EL0`) propGen modules on `replay_named`.

  gen_ka_replay.py lib [step|v10]      write KaReplay (KAREPLAY_OUT, default its Step path)
  gen_ka_replay.py rec MOD OUT         the v10 module with its scripts recording (generator step)
  gen_ka_replay.py rep MOD LOG OUT     the v10 module replaying the tables recorded in LOG
  gen_ka_replay.py emit REPO LOGDIR [ONLY]   port surge-program-a's KA modules into REPO (Step paths)

The KA step is v10's `ka_step_no_unfold` (A64EL0), flattened into one list of alternatives. A family
appends alternatives to it (`ka_el0_split`: SeeRetry's `repeat' (first | ka_step_no_unfold | split)`),
so the fast-rule indices are the same in every family.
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

# family -> (alternatives appended to ka_step_no_unfold, the v10 script it replaces)
FAMILIES = {
    "ka_el0": ([], "ka_steps_no_unfold"),
    "ka_el0_split": (["split"], "repeat' (first | ka_step_no_unfold | split)"),
}
# fast rules: (index, head or None for bind, lemma); each index is checked against its alternative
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


def split_first(a, ind=6):
    """`(ev_head h; first | t1 | t2)` too long for one line -> one `| t` per line. A term continued on
    a new line must lie right of `first`'s position, so a plain wrap does not parse; `first` takes its
    alternatives on lines of their own, all at one column."""
    k = a.find("; first | ")
    if len("    (" + a + "),") <= R.LINE_MAX or k < 0:
        return a
    head, rest = a[:k + len("; first")], a[k + len("; first "):]
    parts, depth, cur = [], 0, ""
    i = 0
    while i < len(rest):
        c = rest[i]
        depth += c == "("
        depth -= c == ")"
        if depth == 0 and rest.startswith(" | ", i):
            parts.append(cur)
            cur, i = "", i + 3
            continue
        cur += c
        i += 1
    parts.append(cur)
    assert parts[0].startswith("| "), a
    parts[0] = parts[0][2:]
    out = head + "".join(f"\n{' ' * ind}| {p}" for p in parts)
    assert all(len(l) <= R.LINE_MAX - 2 for l in out.split("\n")), out
    return out


def lib(target="step"):
    base = ka_alts()
    pre = "IsaWitness.Std." if target == "v10" else "IsaWitness.ModelIface.Step."
    out = ["/-",
           "Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.",
           "-/",
           "module",
           "public meta import IsaWitness.ModelIface.Core.Tools.Replay",
           f"public import {pre}{A64.removeprefix('UserView.') if target != 'v10' else A64}",
           "",
           "/-! # Replay of the `KeepsA64EL0` propGen scripts",
           "",
           "Ported with tools/modeliface_step/gen_ka_replay.py. `<family>_rec` records (porting step),",
           "`<family>_replay` replays the script `#replay_table` loaded for the declaration. The",
           f"alternatives are `ka_step_no_unfold`'s {len(base)}, in its order, then the family's own. -/",
           "",
           "open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions",
           "open IsaWitness.Std IsaWitness.Std.UserView",
           "open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure",
           "",
           f"namespace {NS}",
           "public section",
           "",
           "open Lean Meta IsaWitness.Replay in",
           "/-- Fast paths: `ka_bind`, `ka_pure`, `ka_read`, `ka_throwUser`, built in MetaM. -/",
           "meta def kaFast : Array FastRule := #["]
    rules = []
    for k, head, lem, _ in FAST:
        c = f"(mkConstWithFreshMVarLevels ``{NS}.{lem})"
        if head is None:
            rules.append(f"  FastRule.bind {k} false {c}")
        else:
            rules.append(f"  {{ idx := {k}, isRun := false, head := ``{head},\n    rule := {c}, goals := [] }}")
    out += [",\n".join(rules) + "]", ""]
    for fam in FAMILIES:
        out += [f"meta initialize IsaWitness.Replay.registerFast `{fam} kaFast"]
    out += ["",
            "/-- `ka_rec_budget n [..]`: `rec_named` with the heartbeat limit raised to `n` (thousands) for",
            "the record step: the record walk saves and restores the state around every alternative. -/",
            "syntax (name := kaRecBudget)",
            '  "ka_rec_budget " num " [" sepBy1(tacticSeq, ", ") "]" : tactic',
            "",
            "open Lean Elab Tactic in",
            "@[tactic kaRecBudget] meta def evalKaRecBudget : Tactic := fun stx => do",
            "  let n := stx[1].isNatLit?.getD 0",
            "  withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 }) do",
            "    let d ← IsaWitness.Replay.currentDecl",
            "    let (ks, gs) ← IsaWitness.Replay.record stx[3].getSepArgs .keep",
            '    logInfo m!"replay_entry ({d}, {IsaWitness.Replay.scriptLit ks})"',
            "    setGoals gs",
            ""]
    for fam, (extra, _) in FAMILIES.items():
        altlist = ",\n".join("    (" + split_first(a) + ")" for a in base + extra)
        for mode, tac in (("rec", "ka_rec_budget 1600000"), ("replay", "replay_named")):
            out += [f'macro "{fam}_{mode}" : tactic =>', f"  `(tactic| {tac} [", altlist + "])", ""]
    out += ["end", f"end {NS}", ""]
    text = "\n".join(R.wrap_code(l) for l in "\n".join(out).split("\n"))
    os.makedirs(os.path.dirname(OUT_LIB) or ".", exist_ok=True)
    open(OUT_LIB, "w").write(text)
    print(f"{OUT_LIB}: {len(base)} alternatives")


SCRIPT = re.compile(r"let script ← `\(Parser\.Tactic\.tacticSeq\| (.*)\)\n")


def family_of(text):
    m = SCRIPT.search(text)
    if not m:
        return None
    for fam, (_, orig) in FAMILIES.items():
        if m.group(1) == orig:
            return fam
    raise SystemExit(f"unknown KA script {m.group(1)!r}")


def rewrite(text, fam, mode, target="v10"):
    """The script of propGenNames and of the hand theorems -> the family's rec/replay tactic."""
    tac = f"{fam}_{mode}"
    orig = FAMILIES[fam][1]
    text = SCRIPT.sub(lambda m: f"let script ← `(Parser.Tactic.tacticSeq| {tac})\n", text, count=1)
    text = re.sub(rf"^(\s+){re.escape(orig)}$", rf"\1{tac}", text, flags=re.M)
    lib_mod = LIB_MOD if target == "step" else "IsaWitness.Std." + A64.rsplit(".", 1)[0] + ".KaReplay"
    last = list(R.IMPORT_LINE.finditer(text))[-1]
    eol = text.index("\n", last.start())
    return text[:eol + 1] + f"import {lib_mod}\n" + text[eol + 1:]


def add_table(text, got, fam):
    k = text.index("open Lean Elab Command in\nelab")
    return text[:k] + R.table(got, fam) + "\n" + text[k:]


def src_of(mod):
    return open(V10 + mod.removeprefix("IsaWitness.Std.").replace(".", "/") + ".lean").read()


def emit(repo, logdir, only=None):
    """Port the KA propGen modules of surge-program-a with l6-2's port_module (and wrap_long), on
    replay_named with the tables of their record logs."""
    sys.path.insert(0, os.path.join(repo, "tools/modeliface_step"))
    import gen_step_port as gp
    pm = gp.tsv(os.path.join(repo, "IsaWitness/ModelIface/Step/PORTMAP.tsv"))
    step_of = {r[0]: r[1] for r in pm}
    cfg = os.path.join(repo, "tools/modeliface_step")
    imap = {}
    for f in sorted(x for x in os.listdir(cfg) if x.startswith("importmap") and x.endswith(".tsv")):
        for r in gp.tsv(os.path.join(cfg, f)):
            got = [] if r[1].strip() == "-" else [x.strip() for x in r[1].split(",") if x.strip()]
            imap[r[0]] = imap.get(r[0], []) + [x for x in got if x not in imap.get(r[0], [])]
    omit_path = os.path.join(cfg, "omit.tsv")
    omits = {}
    for r in (gp.tsv(omit_path) if os.path.exists(omit_path) else []):
        omits.setdefault(r[0], []).append(r[1])
    sel = set(open(only).read().split()) if only else None
    done = missing = changed = 0
    unmapped = {}
    for r in pm:
        if r[2] != "surge-program-a" or (sel is not None and r[0] not in sel):
            continue
        src = src_of(r[0])
        fam = family_of(src)
        if fam is None:
            continue
        log = os.path.join(logdir, r[0].split(".")[-1] + ".rec.log")
        if not os.path.exists(log):
            missing += 1
            continue
        txt = gp.apply_omits(gp.port_module(src, step_of, imap, unmapped, r[0]), omits.get(r[1], []))
        txt = gp.wrap_long(rewrite(txt, fam, "replay", target="step"))
        txt = add_table(txt, R.entries(log), fam)
        changed += gp.write(gp.mod_path(repo, r[1]), txt, False)
        done += 1
    for t in sorted(unmapped):
        print(f"unmapped\t{t}\t{len(unmapped[t])}", file=sys.stderr)
    print(f"emitted {done} KA modules ({changed} files changed); {missing} without a record log",
          file=sys.stderr)


def main():
    cmd = sys.argv[1]
    if cmd == "lib":
        lib(sys.argv[2] if len(sys.argv) > 2 else "step")
    elif cmd == "rec":
        mod, out = sys.argv[2], sys.argv[3]
        src = src_of(mod)
        fam = family_of(src)
        open(out, "w").write(rewrite(src, fam, "rec"))
        print(f"{mod}\t{fam}\trec")
    elif cmd == "rep":
        mod, log, out = sys.argv[2], sys.argv[3], sys.argv[4]
        src = src_of(mod)
        fam = family_of(src)
        got = R.entries(log)
        open(out, "w").write(add_table(rewrite(src, fam, "replay"), got, fam))
        print(f"{mod}\t{fam}\t{len(got)} entries\t{sum(len(v.split(',')) for v in got.values())} steps")
    elif cmd == "emit":
        emit(sys.argv[2], sys.argv[3], sys.argv[4] if len(sys.argv) > 4 else None)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
