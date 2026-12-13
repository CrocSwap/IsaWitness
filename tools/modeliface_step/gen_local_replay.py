#!/usr/bin/env python3
"""Porting tool (D691, D713): propGen modules whose `#prop_gen .. by T` uses a step macro T defined in
the module itself, `macro "T" : tactic => `(tactic| repeat' (first | a | b ..))`, on `replay_named`.

  gen_local_replay.py rec MOD OUT | rep MOD LOG OUT | emit REPO LOGDIR [ONLY]

After T's definition the module gets `T_rec` / `T_replay`: core `rec_named` / `replay_named` over T's
alternatives with `rl_heads C resolving R` / `rl_prims ..` flattened (same order). No fast rules: the
tables are tagged `none`. `#prop_gen .. by T` becomes `.. by T_replay`; other uses of T stay.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_row_replay as R  # noqa: E402
import gen_ka_replay as K  # noqa: E402

REPLAY = "IsaWitness.ModelIface.Core.Tools.Replay"
MACRO = re.compile(r'^macro "(\w+)" : tactic =>\s*`\(tactic\|\s*repeat\'\s*(\(?)\s*first\b(.*?)\n\n', re.M | re.S)


def macros(text):
    """{T: (start, end, flattened alternatives)} for the module's repeat'-first step macros."""
    out = {}
    for m in MACRO.finditer(text):
        body = " ".join(m.group(3).split())
        body = body[:-1] if body.endswith(")") else body          # `(tactic| ..`
        if m.group(2):
            body = body[:-1] if body.endswith(")") else body      # `repeat' (first ..)`
        alts = [a.strip() for a in K.split_top(body)][1:]
        flat = []
        for a in alts:
            r = re.fullmatch(r"(rl_heads|rl_prims) (\S+) resolving (.+)", a)
            if r:
                reg = r.group(3) if r.group(3).startswith("(") or " " not in r.group(3) else f"({r.group(3)})"
                flat += [b.replace("$C", r.group(2)).replace("$reg", reg) for b in R.rl_inner(r.group(1))]
            else:
                flat.append(a)
        out[m.group(1)] = (m.start(), m.end(), flat)
    return out


def used(text, ms):
    return [t for t in ms if re.search(rf"^#prop_gen(?:_slice)? .*\bby\s+{t}\s*$", text, re.M)]


def convert(text, mode):
    ms = macros(text)
    ts = used(text, ms)
    tac = "rec_named" if mode == "rec" else "replay_named"
    for t in sorted(ts, key=lambda t: -ms[t][1]):              # insert from the end
        _, end, flat = ms[t]
        altlist = ",\n".join("    (" + K.split_first(a) + ")" for a in flat)
        new = (f"/-- `{t}` replayed: the script `#replay_table` loaded for the declaration over `{t}`'s\n"
               f"alternatives, `rl_heads`/`rl_prims` flattened (tools/modeliface_step/gen_local_replay.py). -/\n"
               f'macro "{t}_{mode}" : tactic => `(tactic| {tac} [\n{altlist}])\n\n')
        text = text[:end] + "\n".join(R.wrap_code(l) for l in new.split("\n")) + text[end:]
    n = 0
    for t in ts:
        text, k = re.subn(rf"^(#prop_gen(?:_slice)? .*\bby\s+){t}(\s*)$", rf"\g<1>{t}_{mode}\2", text, flags=re.M)
        n += k
    return text, n


def add_import(text):
    last = list(R.IMPORT_LINE.finditer(text))[-1]
    eol = text.index("\n", last.start())
    return text[:eol + 1] + f"import {REPLAY}\n" + text[eol + 1:]


def entries(log):
    return {"none": R.entries(log)}


def has(text):
    return bool(used(text, macros(text)))


def main():
    cmd = sys.argv[1]
    if cmd == "rec":
        mod, out = sys.argv[2], sys.argv[3]
        txt, n = convert(add_import(K.src_of(mod)), "rec")
        open(out, "w").write(K.port_wrap(K.wrap_proofs(txt)))
        print(f"{mod}\trec\t{n} propGen scripts")
    elif cmd == "rep":
        mod, log, out = sys.argv[2], sys.argv[3], sys.argv[4]
        txt, n = convert(add_import(K.src_of(mod)), "replay")
        got = entries(log)
        open(out, "w").write(K.add_tables(K.port_wrap(K.wrap_proofs(txt)), got))
        steps = sum(len(v.split(",")) for v in got["none"].values())
        print(f"{mod}\tnone\t{len(got['none'])} entries\t{steps} steps\t{n} scripts")
    elif cmd == "plain":                    # no replay: the v10 text with the port's wrapping (to compile)
        mod, out = sys.argv[2], sys.argv[3]
        open(out, "w").write(K.port_wrap(K.wrap_proofs(K.src_of(mod))))
    elif cmd == "emitplain":                # no replay: l6-2's port + wrapping, for the listed modules
        repo, only = sys.argv[2], set(open(sys.argv[3]).read().split())
        gp, pm, port, unmapped = R.porter(repo)
        n = 0
        for r in pm:
            if r[2] == "surge-program-a" and r[0] in only:
                n += gp.write(gp.mod_path(repo, r[1]), gp.wrap_long(K.wrap_proofs(port(r))), False)
        for t in sorted(unmapped):
            print(f"unmapped\t{t}\t{len(unmapped[t])}", file=sys.stderr)
        print(f"emitted {len(only)} plain modules ({n} files changed)", file=sys.stderr)
    elif cmd == "emit":
        K.emit(sys.argv[2], sys.argv[3], sys.argv[4] if len(sys.argv) > 4 else None, has=has,
               conv=lambda t: convert(t, "replay")[0], ents=entries, imp=add_import, label="local")
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
