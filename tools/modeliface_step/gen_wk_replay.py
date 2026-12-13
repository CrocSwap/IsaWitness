#!/usr/bin/env python3
"""Porting tool (D691, D713): the `write_keep_tac` propGen modules on `replay_named`.

  gen_wk_replay.py lib [step|v10]      write WkReplay (WKREPLAY_OUT, default its Step path)
  gen_wk_replay.py rec MOD OUT         the v10 module recording (porting step)
  gen_wk_replay.py rep MOD LOG OUT     the v10 module replaying the tables recorded in LOG
  gen_wk_replay.py emit REPO LOGDIR [ONLY]   port surge-program-a's WK modules into REPO (Step paths)

`write_keep_tac K A` (v10 Model.Closure.WKeep) is `repeat' (first | rl_heads K.closed resolving wk_reg
| <writeReg rules> | ev_known A | rl_prims K.closed resolving wk_reg | ..)`. `wk_replay K A` replays the
script `#replay_table` loaded for the declaration over the same alternatives with `rl_heads`/`rl_prims`
flattened; its fast rules (bind, ite: `K.closed`) are registered under the tag `wk_<K>` by the call
itself, `K` being a constant of the module. `#prop_gen .. by write_keep_tac K A` is rewritten; other uses
of `write_keep_tac` stay as in v10.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_row_replay as R  # noqa: E402
import gen_ka_replay as K  # noqa: E402

V10 = R.V10
OUT_LIB = os.environ.get("WKREPLAY_OUT", "IsaWitness/ModelIface/Step/Frame/Internal/WkReplay.lean")
LIB_MOD = "IsaWitness.ModelIface.Step.Frame.Internal.WkReplay"
V10_LIB_MOD = "IsaWitness.Std.UserView.Frame.Internal.WkReplay"
WKEEP = "Model.Closure.WKeep"
NS = "IsaWitness.Std.Kit.Closure.WKeep"
RL = "IsaWitness.Std.Kit.Closure.RL"
BIND = "(ev_head Bind.bind; refine ($closed).bind _ _ ?_ (fun _ => ?_))"
ITE = f"(ev_head ite; refine {RL}.iteG $closed _ _ _ ?_ ?_)"


def wk_alts():
    """write_keep_tac's alternatives, rl_heads/rl_prims flattened, as quotation text over $closed,
    $iff, $pfx."""
    src = open(V10 + WKEEP.replace(".", "/") + ".lean").read().split("\n")
    s = src.index('macro "write_keep_tac " name:ident pfx:ident : tactic => do')
    body = []
    for l in src[s + 4:]:          # after the two lets and "`(tactic| repeat' (first"
        if not l.strip():
            break
        body.append(l)
    alts = R.split_alts(body, 4)
    alts[-1] = R.strip_close(R.strip_close(alts[-1]))
    flat = []
    for a in alts:
        m = re.fullmatch(r"(rl_heads|rl_prims) \$closed resolving wk_reg", a.strip())
        if m:
            flat += [b.replace("$C", "$closed").replace("$reg", "wk_reg") for b in R.rl_inner(m.group(1))]
        else:
            flat.append(" ".join(a.split()))
    assert flat[4] == BIND and flat[5] == ITE, (flat[4], flat[5])
    return flat


def lib(target="step"):
    alts = wk_alts()
    wk = "IsaWitness.Std." + WKEEP if target == "v10" else None
    if wk is None:   # the module that ports Model.Closure.WKeep (importmap-modelfacts.tsv)
        wk = "IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep"
    altlist = ",\n".join("    (" + K.split_first(a) + ")" for a in alts)
    out = ["/-",
           "Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.",
           "-/",
           "module",
           "public meta import IsaWitness.ModelIface.Core.Tools.Replay",
           f"public import {wk}",
           "",
           "/-! # Replay of the `write_keep_tac` propGen scripts",
           "",
           "Ported with tools/modeliface_step/gen_wk_replay.py. `wk_replay K A` replays the script",
           "`#replay_table` loaded for the declaration over `write_keep_tac K A`'s alternatives, with",
           f"`rl_heads`/`rl_prims` flattened ({len(alts)} in all, in the same order). `wk_rec K A` records",
           "it (porting step). The fast rules (bind, ite over `K.closed`) are registered under `wk_<K>` by",
           "each call: `K` is a constant of the calling module. -/",
           "",
           f"namespace {NS}",
           "public section",
           "",
           "open Lean Elab Tactic in",
           "/-- `write_keep_tac`'s alternatives for `closed`, `iff`, `pfx`, as syntax of this module",
           "(the three identifiers are the caller's). -/",
           "meta def wkAlts (closed iff pfx : Ident) : TacticM (Array Syntax) := do",
           "  let s ← `(tactic| replay_named [",
           altlist + "])",
           "  return s.raw[2].getSepArgs",
           "",
           "open Lean Meta IsaWitness.Replay in",
           "/-- The fast rules of `K.closed` (`closed` its full name). -/",
           "meta def wkFast (closed : Name) : Array FastRule :=",
           "  let c : MetaM Expr := mkConstWithFreshMVarLevels closed",
           f"  #[FastRule.bind 4 false (do mkAppM ``{RL}.ClosedRL.bind #[← c]),",
           "    { idx := 5, isRun := false, head := ``ite, goals := [(1, 0), (0, 0)],",
           f"      rule := do mkAppM ``{RL}.iteG #[← c] }}]",
           "",
           "syntax (name := wkRec) \"wk_rec \" ident ident : tactic",
           "syntax (name := wkReplay) \"wk_replay \" ident ident : tactic",
           "",
           "open Lean Elab Tactic in",
           "/-- `K.closed`, `K.iff`, `A` as the caller wrote them; the table tag `wk_<K>`. -/",
           "meta def wkArgs (stx : Syntax) : TacticM (Name × Array Syntax) := do",
           "  let k := stx[1].getId",
           "  let closed := mkIdent (k ++ `closed)",
           "  let alts ← wkAlts closed (mkIdent (k ++ `iff)) ⟨stx[2]⟩",
           "  let tag := Name.mkSimple (\"wk_\" ++ (k.toString.replace \".\" \"_\"))",
           "  let full ← realizeGlobalConstNoOverload closed",
           "  IsaWitness.Replay.registerFast tag (wkFast full)",
           "  return (tag, alts)",
           "",
           "open Lean Elab Tactic in",
           "/-- The record walk saves and restores the state around every alternative: the porting step",
           "gets the 1600000 heartbeats of v10's costly propGen functions. -/",
           "@[tactic wkRec] meta def evalWkRec : Tactic := fun stx => do",
           "  let (tag, alts) ← wkArgs stx",
           "  withTheReader Core.Context (fun c => { c with maxHeartbeats := 1600000 * 1000 }) do",
           "    let d ← IsaWitness.Replay.currentDecl",
           "    let (ks, gs) ← IsaWitness.Replay.record alts .keep",
           '    logInfo m!"replay_entry {tag} ({d}, {IsaWitness.Replay.scriptLit ks})"',
           "    setGoals gs",
           "",
           "open Lean Elab Tactic in",
           "@[tactic wkReplay] meta def evalWkReplay : Tactic := fun stx => do",
           "  let (_, alts) ← wkArgs stx",
           "  evalTactic (Syntax.node .none ``IsaWitness.Replay.replayNamed #[mkAtom \"replay_named \",",
           "    mkAtom \"[\", mkNullNode (mkSepArray alts (mkAtom \",\")), mkAtom \"]\"])",
           "",
           "end", f"end {NS}", ""]
    text = "\n".join(R.wrap_code(l) for l in "\n".join(out).split("\n"))
    os.makedirs(os.path.dirname(OUT_LIB) or ".", exist_ok=True)
    open(OUT_LIB, "w").write(text)
    print(f"{OUT_LIB}: {len(alts)} alternatives")


PROP = re.compile(r"^(#prop_gen(?:_slice)? .*\bby\s+)write_keep_tac (\S+) (\S+)", re.M)


def convert(text, mode):
    return PROP.subn(lambda m: f"{m.group(1)}wk_{mode} {m.group(2)} {m.group(3)}", text)


def add_import(text, target):
    lib_mod = LIB_MOD if target == "step" else V10_LIB_MOD
    last = list(R.IMPORT_LINE.finditer(text))[-1]
    eol = text.index("\n", last.start())
    return text[:eol + 1] + f"import {lib_mod}\n" + text[eol + 1:]


ENTRY = re.compile(r"replay_entry (wk_\w+) \(([^,\s]+), #\[([0-9, ]*)\]\)")


def entries(log):
    got = {}
    for m in ENTRY.finditer(open(log).read()):
        tag, d, ks = m.group(1), m.group(2), m.group(3).replace(" ", "")
        for t, g in got.items():
            if d in g and (t != tag or g[d] != ks):
                raise SystemExit(f"{d}: two different scripts")
        got.setdefault(tag, {})[d] = ks
    return got


def has_wk(text):
    return bool(PROP.search(text))


def emit(repo, logdir, only=None):
    K.emit(repo, logdir, only, has=has_wk, conv=lambda t: convert(t, "replay")[0], ents=entries,
           imp=lambda t: add_import(t, "step"), label="WK")


def main():
    cmd = sys.argv[1]
    if cmd == "lib":
        lib(sys.argv[2] if len(sys.argv) > 2 else "step")
    elif cmd == "rec":
        mod, out = sys.argv[2], sys.argv[3]
        txt, n = convert(add_import(K.src_of(mod), "v10"), "rec")
        open(out, "w").write(K.port_wrap(K.wrap_proofs(txt)))
        print(f"{mod}\trec\t{n} propGen scripts")
    elif cmd == "rep":
        mod, log, out = sys.argv[2], sys.argv[3], sys.argv[4]
        txt, n = convert(add_import(K.src_of(mod), "v10"), "replay")
        got = entries(log)
        open(out, "w").write(K.add_tables(K.port_wrap(K.wrap_proofs(txt)), got))
        ne = sum(len(g) for g in got.values())
        steps = sum(len(v.split(",")) for g in got.values() for v in g.values())
        print(f"{mod}\t{','.join(sorted(got))}\t{ne} entries\t{steps} steps\t{n} scripts")
    elif cmd == "emit":
        emit(sys.argv[2], sys.argv[3], sys.argv[4] if len(sys.argv) > 4 else None)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
