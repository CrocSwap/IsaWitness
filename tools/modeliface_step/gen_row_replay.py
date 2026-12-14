#!/usr/bin/env python3
"""Step row replay generator (D691, surge-program-a).

Generator of IsaWitness/ModelIface/Step/Projection/Internal/RowReplay.lean and of the 361 scoped-system row
modules surge-program-a owns in Step/PORTMAP.tsv (C11). Inputs: the v10 tree (read-only, env V10, default
v10cold) and, for the tables, the logs of the record run.

lib [step|v10]      write RowReplay.lean (to $ROWREPLAY_OUT): the family replay/record macros over v10's
                    `systemXStep` alternatives, `scoped_system_step` with `rl_heads`/`rl_prims` flattened into
                    one list in the same order. `v10` imports the v10 tactic modules (measurement builds
                    against v10cold), `step` their Step ports (the checked-in file).
rec  MOD OUT        the record variant of v10 module MOD (step macro -> <family>_rec), for the record build
rep  MOD LOG OUT    the replay variant: step macro -> <family>_replay plus the `#replay_table` built from the
                    record log LOG (entries sorted by declaration name: regeneration is byte-identical)
emit REPO LOGDIR [ONLY]
                    write every owned row module into REPO at its Step path: the Step port of the v10 module
                    (tools/modeliface_step/gen_step_port.py's port_module, imports and StepFacts) with the
                    replay rewrite; tables from LOGDIR/<Module>.rec.log. ONLY: file of v10 module names.

Record run (the generator step): build each `rec` variant once (one lean per module); the logs' `replay_entry`
lines are the tables. Check (C11): recording again from the checked-in RowReplay and re-emitting changes no file.
"""
import os, re, sys

V10 = os.environ.get("V10", "/home/doug/fleet/sprint/launch-1/v10cold/IsaWitness/Std/")
OUT_LIB = os.environ.get("ROWREPLAY_OUT", "IsaWitness/ModelIface/Step/Projection/Internal/RowReplay.lean")
LIB_MOD = "IsaWitness.ModelIface.Step.Projection.Internal.RowReplay"
UV = "IsaWitness.Std.UserView."

# family: (v10 step macro, scope, leaf, member tactic)
FAMILIES = {
    "system_write": ("systemWriteStep", "ConcreteSystemWriteScope", "ConcreteSystemWrite", "system_write_member"),
    "system_read": ("systemReadStep", "ConcreteSystemReadScope", "ConcreteSystemRead", "system_read_member"),
    "system_instr": ("systemInstrStep", "ConcreteSystemInstrScope", "ConcreteSystemInstr", "system_instr_member"),
    "system_write128": ("systemWrite128Step", "ConcreteSystemWrite128Scope", "ConcreteSystemWrite128",
                        "system_write128_member"),
    "system_read128": ("systemRead128Step", "ConcreteSystemRead128Scope", "ConcreteSystemRead128",
                       "system_read128_member"),
    "system_instrresult": ("systemInstrResultStep", "ConcreteSystemInstrResultScope", "ConcreteSystemInstrResult",
                           "system_instrresult_member"),
}
TACTIC_MODS = ["Write", "Read", "Instr", "Write128", "Read128", "InstrResult"]


def split_alts(lines, indent):
    """Top-level `| alt` items at the given indentation (continuation lines kept)."""
    pre = " " * indent + "| "
    out, cur = [], None
    for l in lines:
        if l.startswith(pre):
            if cur is not None:
                out.append(cur)
            cur = l[len(pre):]
        elif cur is not None:
            cur += "\n" + l
    if cur is not None:
        out.append(cur)
    return [a.rstrip() for a in out]


def strip_close(a):
    """Drop the quotation's closing paren from the last alternative."""
    if a.count("(") < a.count(")") and a.endswith(")"):
        return a[:-1]
    return a


RL_NS = "IsaWitness.Std.Kit.Closure.RL"


def rl_names():
    """Theorems of namespace RL (RL.lean, RL/*.lean). Inlined rl_heads/rl_prims alternatives name them
    fully: RL.lean resolved them inside namespace RL, while RowReplay also opens Kit.Closure, whose
    Core.lean has lemmas of the same names (iteG, diteG, ...), which would make them ambiguous."""
    import glob
    names = set()
    for f in [V10 + "Model/Closure/RL.lean"] + glob.glob(V10 + "Model/Closure/RL/*.lean"):
        t = open(f).read()
        if f"namespace {RL_NS}" not in t:
            continue
        names |= set(re.findall(r"^(?:private )?theorem (\w+)", t, re.M))
    return names


def qualify(a, names):
    return re.sub(r"(?<![\w.])(" + "|".join(sorted(names, key=len, reverse=True)) + r")\b",
                  lambda m: f"{RL_NS}.{m.group(1)}", a)


def rl_inner(name):
    src = open(V10 + "Model/Closure/RL.lean").read().split("\n")
    s = [k for k, l in enumerate(src) if l.startswith(f"  | `(tactic| {name} $C resolving $reg)")][0]
    body = []
    for l in src[s + 1:]:
        if not l.strip():
            break
        body.append(l)
    alts = split_alts(body, 6)
    alts[-1] = strip_close(alts[-1])
    names = rl_names()
    return [qualify(a, names) for a in alts]


def step_alts():
    src = open(V10 + "UserView/Projection/Internal/ConcreteSystemAgreement.lean").read().split("\n")
    s = [k for k, l in enumerate(src) if l.startswith('macro "scoped_system_step"')][0]
    body = []
    for l in src[s + 2:]:  # after the macro line and "`(tactic| first"
        if not l.strip():
            break
        body.append(l)
    alts = split_alts(body, 2)
    alts[-1] = strip_close(alts[-1])
    flat = []
    for a in alts:
        m = re.fullmatch(r"(rl_heads|rl_prims) \(closed \$direct\) resolving \(intro _ _ _; rfl\)", a.strip())
        if m:
            for b in rl_inner(m.group(1)):
                flat.append(b.replace("$C", "(closed $direct)").replace("$reg", "(intro _ _ _; rfl)"))
        else:
            flat.append(a)
    first = f"ev_system_known {UV}ConcreteSystemUnallocatedAgreement.Leaf using $direct"
    # IMPDEF tables: the string-literal simproc decides each `x == ".."` natively, where
    # `decide := true` evaluated it in the elaborator (137 ms per use in ReadRows05Part09)
    fast = "simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true, ite_true, ite_false]"
    slow = "simp (config := {decide := true}) only [↓reduceIte]"
    if not os.environ.get("IMPDEF_ORIG"):
        flat = [a.replace(slow, fast) if "__IMPDEF_" in a else a for a in flat]
        out_flat = []
        for a in flat:
            if a.strip().startswith("(ev_head __IMPDEF_boolean;"):
                out_flat.append("fast_impdef_bool")
            elif a.strip() == "exact ((closed $direct)).pure _":
                out_flat.append("fast_pure_step $direct")
            elif a.strip() == "ev_known $specific":
                out_flat.append("ev_known_i $specific")
            else:
                out_flat.append(a)
        flat = out_flat
    return [first] + flat


def wrap_code(line):
    """C6: break a code line over LINE_MAX at the last space that fits; continuation lines are
    indented 4 deeper than the line (inside the alternatives' parentheses, so the syntax is the same)."""
    out = []
    ind = len(line) - len(line.lstrip())
    while len(line) > LINE_MAX:
        k = line.rfind(" ", ind + 8, LINE_MAX + 1)
        if k < 0:
            break
        out.append(line[:k])
        line = " " * (ind + 4) + line[k + 1:]
    return "\n".join(out + [line])


def lib(target="step"):
    alts = step_alts()
    altlist = ",\n".join("    (" + a.replace("\n", "\n  ") + ")" for a in alts)
    sig = '" direct:term:max " leaf " specific:ident " member "\n    named:tacticSeq : tactic =>'
    out = ["/-",
           "Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.",
           "-/",
           "module",
           "public meta import IsaWitness.ModelIface.Core.Tools.Replay",
           "public import IsaWitness.ModelIface.Step.Kit.EvKnownI"]
    pre = UV if target == "v10" else "IsaWitness.ModelIface.Step."
    out += [f"public import {pre}Projection.Internal.ConcreteSystem{t}Tactics" for t in TACTIC_MODS]
    out += ["",
            "/-! # Replay of the scoped system row families",
            "",
            "Generated by tools/modeliface_step/gen_row_replay.py lib: do not edit.",
            "",
            "`<family>_rec` records (generator step), `<family>_replay` replays the script that",
            "`#replay_table` loaded for the declaration. The alternatives are v10's `systemXStep`, i.e.",
            "`repeat' first | ev_system_known .. | scoped_system_step ..`, with `scoped_system_step` and",
            f"its `rl_heads`/`rl_prims` flattened into one list of {len(alts)} alternatives, in the same",
            "order. -/",
            "",
            "namespace IsaWitness.Std.UserView.ConcreteSystemAgreement",
            "open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions",
            "open IsaWitness.Std IsaWitness.Std.UserView",
            "open IsaWitness.Std.UserView.RegisterAgreement IsaWitness.Std.UserView.LocAlg",
            "open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL",
            "public section",
            "",
            ]
    ib = [k for k, a in enumerate(alts) if a.startswith("(ev_head Bind.bind; refine ((closed $direct)).bind")]
    ii = [k for k, a in enumerate(alts) if a.startswith(f"(ev_head ite; refine {RL_NS}.iteG (closed $direct)")]
    assert len(ib) == 1 and len(ii) == 1, (ib, ii)
    out += ["open Lean Meta in",
            "/-- Replay fast paths of a family (scope `direct`): the bind and ite alternatives built in",
            "MetaM. Same goals in the same order as their `refine`; a goal of another shape runs the",
            "tactic. -/",
            "meta def rowFast (direct : Name) : Array IsaWitness.Replay.FastRule :=",
            "  let c : MetaM Expr := mkAppM ``closed #[mkConst direct]",
            f"  #[IsaWitness.Replay.FastRule.bind {ib[0]} false",
            "      (do mkAppM ``IsaWitness.Std.Kit.Closure.RL.ClosedRL.bind #[← c]),",
            f"    {{ idx := {ii[0]}, isRun := false, head := ``ite, goals := [(1, 0), (0, 0)],",
            "      rule := do mkAppM ``IsaWitness.ModelIface.ModelFacts.Model.Closure.RL.Facts.iteG #[← c] }]",
            ""]
    for fam, (_, scope, _, _) in FAMILIES.items():
        # initialize takes a do block: a continuation must be indented past the element's column
        out += ["meta initialize", f"  IsaWitness.Replay.registerFast `{fam}", f"    (rowFast ``{UV}{scope}.direct)"]
    out += [""]
    # the record walk saves and restores the state around every alternative it tries, so a handler
    # near the driver's 200000 budget can exceed it (MPAM1_EL1 in WriteRows05Part15: 7.3 s searched,
    # 14 s recorded). The generator step gets 4x; replay never tries a failing alternative.
    out += ["/-- `rec_named_budget n [..]`: `rec_named` with the heartbeat limit raised to `n`",
            "(thousands) for the record step. A tactic-level `set_option maxHeartbeats` changes only the",
            "options, not the limit `Core.Context.maxHeartbeats` that whnf/isDefEq check. -/",
            'syntax (name := recNamedBudget)',
            '  "rec_named_budget " num " [" sepBy1(tacticSeq, ", ") "]" : tactic',
            "",
            "open Lean Elab Tactic in",
            "@[tactic recNamedBudget] meta def evalRecNamedBudget : Tactic := fun stx => do",
            "  let n := stx[1].isNatLit?.getD 0",
            "  withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 }) do",
            "    let d ← IsaWitness.Replay.currentDecl",
            "    let (ks, gs) ← IsaWitness.Replay.record stx[3].getSepArgs .keep",
            '    logInfo m!"replay_entry ({d}, {IsaWitness.Replay.scriptLit ks})"',
            "    setGoals gs",
            ""]
    out += ['macro "fast_pure_step " direct:term:max : tactic =>',
            "  `(tactic| first",
            "    | (ev_head Pure.pure; exact ((closed $direct)).pure _)",
            "    | (ev_unfold_head; repeat' first",
            "        | fast_impdef_bool",
            "        | (ev_head __IMPDEF_bits; unfold __IMPDEF_bits ImpDefBits;",
            "            simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true])",
            "        | system_fast_step $direct",
            "        | ev_beta",
            "        | ev_jp",
            "        | ev_unfold_head)",
            "    | exact ((closed $direct)).pure _)",
            ""]
    for mode, tac in (("rec", "rec_named_budget 800000"), ("replay", "replay_named")):
        out += [f'macro "system_rows_{mode} {sig}',
                f"  `(tactic| {tac} [",
                altlist + "])",
                ""]
    for fam, (_, scope, leaf, member) in FAMILIES.items():
        for mode in ("rec", "replay"):
            out += [f'macro "{fam}_{mode}" : tactic =>',
                    f"  `(tactic| system_rows_{mode} {UV}{scope}.direct",
                    f"      leaf {UV}{leaf}.Leaf member {member})",
                    ""]
    out += ["end", "end IsaWitness.Std.UserView.ConcreteSystemAgreement", ""]
    text = "\n".join(wrap_code(l) for l in "\n".join(out).split("\n"))
    os.makedirs(os.path.dirname(OUT_LIB) or ".", exist_ok=True)
    open(OUT_LIB, "w").write(text)
    print(f"{OUT_LIB}: {len(alts)} alternatives")


def src_of(mod):
    return open(V10 + mod.removeprefix("IsaWitness.Std.").replace(".", "/") + ".lean").read()


def family_of(text):
    hits = {fam for fam, (step, *_) in FAMILIES.items() if re.search(rf"\bby {step}\b", text)}
    if len(hits) != 1:
        raise SystemExit(f"expected one family, found {sorted(hits)}")
    return hits.pop()


IMPORT_LINE = re.compile(r"^(public\s+)?(meta\s+)?import\s", re.M)


def rewrite(text, fam, mode):
    """`by systemXStep` -> `by <family>_<mode>`, plus `import RowReplay` after the last import line."""
    step = FAMILIES[fam][0]
    n = len(re.findall(rf"\bby {step}\b", text))
    text = re.sub(rf"\bby {step}\b", f"by {fam}_{mode}", text)
    last = list(IMPORT_LINE.finditer(text))[-1]
    j = text.index("\n", last.start())
    text = text[:j + 1] + f"import {LIB_MOD}\n" + text[j + 1:]
    return text, n


def add_table(text, got, fam):
    text = reflow_slices(text)
    k = text.index("#scoped_system_slice")
    return text[:k] + table(got, fam) + "\n" + text[k:]


def porter(repo, v10=None):
    """l6-2's port of one v10 module as gen_step_port.main does it: D706 moved declarations, port_module,
    C1 promotion (a module some v10 module imports with `import all`), omits; wrap_long is left to the
    caller. Returns (gp, PORTMAP rows, port(row) -> text, unmapped)."""
    sys.path.insert(0, os.path.join(repo, "tools/modeliface_step"))
    import gen_step_port as gp
    v10 = v10 or V10.removesuffix("IsaWitness/Std/")
    cfg = os.path.join(repo, "tools/modeliface_step")
    pm = gp.tsv(os.path.join(repo, "IsaWitness/ModelIface/Step/PORTMAP.tsv"))
    step_of = {r[0]: r[1] for r in pm}
    imap = {}
    for f in sorted(x for x in os.listdir(cfg) if x.startswith("importmap") and x.endswith(".tsv")):
        for r in gp.tsv(os.path.join(cfg, f)):
            got = [] if r[1].strip() == "-" else [x.strip() for x in r[1].split(",") if x.strip()]
            imap[r[0]] = imap.get(r[0], []) + [x for x in got if x not in imap.get(r[0], [])]
    omits = {}
    op = os.path.join(cfg, "omit.tsv")
    for r in (gp.tsv(op) if os.path.exists(op) else []):
        omits.setdefault(r[0], []).append(r[1])
    moved = {}
    ip = os.path.join(cfg, "interface.tsv")
    for r in (gp.tsv(ip) if os.path.exists(ip) else []):
        moved[r[0]] = (r[1], [x.strip() for x in r[2].split(",") if x.strip()])
    import_all = set()
    for r in pm:
        if r[1] == "-":
            continue
        for l in open(gp.mod_path(v10, r[0])):
            m = gp.IMPORT.match(l.rstrip("\n"))
            if m and m.group(3) and m.group(4) in step_of:
                import_all.add(m.group(4))
    promo = {}
    pp = os.path.join(cfg, "c1-promote.tsv")
    for r in (gp.tsv(pp) if os.path.exists(pp) else []):
        if len(r) < 4 or r[3] != "keep-private":
            promo.setdefault(r[0], []).append(r[1])
    unmapped = {}

    def port(r):
        src = open(gp.mod_path(v10, r[0])).read()
        if r[0] in moved:
            import cut_decls as C
            src, _ = C.remove_decls(src, moved[r[0]][1])
            src = C.add_import(src, moved[r[0]][0], v10_form=True)
        txt = gp.port_module(src, step_of, imap, unmapped, r[0])
        if r[0] in import_all:
            txt = gp.promote(txt, promo.get(r[0], []))
        return gp.apply_omits(txt, omits.get(r[1], []))
    return gp, pm, port, unmapped


def emit(repo, logdir, only=None):
    gp, pm, port, unmapped = porter(repo)
    sel = set(open(only).read().split()) if only else None
    done = missing = skipped = changed = 0
    for r in pm:
        if r[2] != "surge-program-a" or (sel is not None and r[0] not in sel):
            continue
        src = src_of(r[0])
        hits = {f for f, (st, *_) in FAMILIES.items() if re.search(rf"\bby {st}\b", src)}
        if len(hits) != 1:
            skipped += 1                      # propGen families: not this generator's yet
            continue
        fam = hits.pop()
        log = os.path.join(logdir, r[0].split(".")[-1] + ".rec.log")
        if not os.path.exists(log):
            missing += 1
            continue
        txt, _ = rewrite(port(r), fam, "replay")
        txt = add_table(txt, entries(log), fam)
        changed += gp.write(gp.mod_path(repo, r[1]), txt, False)
        done += 1
    if unmapped:
        for t in sorted(unmapped):
            print(f"unmapped\t{t}\t{len(unmapped[t])}", file=sys.stderr)
    print(f"emitted {done} modules ({changed} files changed); {missing} without a record log; "
          f"{skipped} not a system row family", file=sys.stderr)


def entries(log):
    pat = re.compile(r"replay_entry \(([^,\s]+), #\[([0-9, ]*)\]\)")
    got = {}
    for m in pat.finditer(open(log).read()):
        d, ks = m.group(1), m.group(2).replace(" ", "")
        if d in got and got[d] != ks:
            raise SystemExit(f"{d}: two different scripts")
        got[d] = ks
    return got


LINE_MAX = 100        # C6


def wrap_nums(ks, first, cont):
    """`#[k, ..]` filled to LINE_MAX: the first line starts with `first`, the rest with `cont`."""
    lines, cur = [], first + "#["
    nums = ks.split(",")
    for i, k in enumerate(nums):
        tok = k + ("" if i == len(nums) - 1 else ",")
        add = tok if cur.endswith("[") else " " + tok
        if len(cur) + len(add) > LINE_MAX - 3:       # room for the closing "]),"
            lines.append(cur)
            cur = cont + tok
        else:
            cur += add
    lines.append(cur + "]")
    return lines


def table(got, tag):
    """The table, C6-clean: a name that does not fit on `  (name,` stands alone on its line (the
    identifier exemption: such a name is longer than 92 characters)."""
    rows = []
    for d, ks in sorted(got.items()):
        if len(f"  ({d},") <= LINE_MAX:
            ent = [f"  ({d},"] + wrap_nums(ks, "    ", "      ")
        else:
            ent = ["  (", f"    {d}"] + wrap_nums(ks, "    , ", "      ")
        ent[-1] += ")"
        rows.append("\n".join(ent))
    return f"#replay_table {tag} [\n" + ",\n".join(rows) + "]\n"


SLICE = re.compile(r"#scoped_system_slice (\S+) from (\d+) take (\d+)\s+using (\(.*?\)) as (\S+) "
                   r"excluding \[([^\]]*)\] by (\S+)")


def reflow_slices(text):
    """One clause per line (C6): the v10 command is one 150+ character line."""
    def f(m):
        excl = [x.strip() for x in m.group(6).split(",") if x.strip()]
        out = [f"#scoped_system_slice {m.group(1)} from {m.group(2)} take {m.group(3)}",
               f"  using {m.group(4)}", f"  as {m.group(5)}"]
        if not excl:
            out.append("  excluding []")
        else:
            out.append("  excluding [")
            out += [f"    {x}" + ("," if i < len(excl) - 1 else "]") for i, x in enumerate(excl)]
        out.append(f"  by {m.group(7)}")
        return "\n".join(out)
    return SLICE.sub(f, text)


def main():
    cmd = sys.argv[1]
    if cmd == "lib":
        lib(sys.argv[2] if len(sys.argv) > 2 else "step")
    elif cmd == "rec":
        mod, out = sys.argv[2], sys.argv[3]
        text = src_of(mod)
        fam = family_of(text)
        text, n = rewrite(text, fam, "rec")
        open(out, "w").write(text)
        print(f"{mod}\t{fam}\t{n} commands")
    elif cmd == "rep":
        mod, log, out = sys.argv[2], sys.argv[3], sys.argv[4]
        text = src_of(mod)
        fam = family_of(text)
        text, n = rewrite(text, fam, "replay")
        got = entries(log)
        if not got:
            raise SystemExit(f"{log}: no replay_entry lines")
        text = add_table(text, got, fam)
        open(out, "w").write(text)
        print(f"{mod}\t{fam}\t{n} commands\t{len(got)} entries\t{sum(len(v.split(',')) for v in got.values())} steps")
    elif cmd == "emit":
        emit(sys.argv[2], sys.argv[3], sys.argv[4] if len(sys.argv) > 4 else None)
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
