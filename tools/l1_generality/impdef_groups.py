#!/usr/bin/env python3
"""Group the model-fixed IMPDEF answers of docs/l1-generality/l1-assumptions.tsv for the G3 design.

    python3 tools/l1_generality/impdef_groups.py            # writes docs/l1-generality/impdef-groups.tsv

One row per model-fixed IMPDEF answer: group, name, fixed answer, model call sites, calling model functions, and how
many times proofs under IsaWitness/ name the IMPDEF string (each is a proof step that today relies on the constant).
Groups are name patterns (GROUPS, first match wins). Reads sources only; no Lean build.
"""
import collections, csv, os, re, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_table

GROUPS = [
    ("fp-trap", r"rapping of .*floating-point"),
    ("fp-other", r"FPSCR|FPEXC|floating|FP16|BFloat|BF16"),
    ("id-trap", r"trapped by H[CD]{1,2}R(_EL2)?\.TID|Unallocated encodings trapped|UNDEFINED at EL0|Reserved Control Space"),
    ("pmu-spe-events", r"^event |filtering on|SPE|PMU|Capture events|Data Source|[Ee]vent counter"),
    ("debug", r"TDOSA|[Dd]ebug|watchpoint|breakpoint|DCC|Software Lock|Coresight|CTI|halt"),
    ("activity-monitors", r"AMEVCNTR|activity monitor"),
    ("translation-memory", r"[Tt]ranslation|TxSZ|[Gg]ranule|BBM|contiguous|shareability|PoP|PoDP|PoE|GPC|LSE2|access flag|"
                           r"IC_IVAU|DC|[Cc]ache|PAR|descriptor|52-bit|Physical Address|ISV|tag fault|TLB|stage"),
    ("mops", r"CPY|SETG|copy"),
    ("security-el3-gic", r"Secure|EL3|SDD|SMCU|GIC|ICC|ICH|Realm"),
    ("aarch32", r"CP15|T32|ITD|AArch32|RW==0|short descriptor|Jazelle"),
    ("ras-serror", r"SError|Error|ESB|IESB|RAS|ErrorState"),
    ("reset", r"reset"),
    ("mpam", r"MPAM"),
    ("feature-flags", r"^Has |^Have |^IMPLEMENTED_|extension|is implemented"),
]


def main():
    root = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else ".")
    rows, _, _, _, _ = gen_table.impdef_rows(root, "")
    uses = collections.Counter()
    out = subprocess.run(["git", "-C", root, "grep", "-hoE",
                          r'(__IMPDEF_boolean|__IMPDEF_integer|__IMPDEF_bits( [0-9]+)?|ImpDefBool|ImpDefInt|ImpDefBits) "[^"]*"',
                          "--", "IsaWitness/*.lean", ":!" + gen_table.CENSUS], capture_output=True, text=True).stdout
    for line in out.splitlines():
        uses[line.split('"')[1]] += 1
    res = []
    for r in rows:
        if r["_akind"] != "constant" or not r["_used"]:
            continue
        name = r["name"].split('"')[1]
        group = next((g for g, pat in GROUPS if re.search(pat, name)), "other")
        callers = r["_callers"].split()
        res.append([group, r["category"].split(":")[1], name, r["statement"].split(" [")[0], str(r["_used"]),
                    str(len(callers)), " ".join(callers[:4]) + (" ..." if len(callers) > 4 else ""), str(uses[name])])
    order = {g: i for i, (g, _) in enumerate(GROUPS)}
    res.sort(key=lambda x: (order.get(x[0], 99), x[2]))
    path = os.path.join(root, gen_table.OUT_DIR, "impdef-groups.tsv")
    with open(path, "w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n", quoting=csv.QUOTE_NONE, escapechar="\\")
        w.writerow(["group", "type", "name", "fixed answer", "model call sites", "calling functions",
                    "callers (first 4)", "proof references"])
        w.writerows(res)
    summ = collections.OrderedDict()
    for g, *_rest in res:
        s = summ.setdefault(g, [0, 0, 0])
        s[0] += 1; s[1] += int(_rest[3]); s[2] += int(_rest[6])
    print("group\tanswers\tmodel call sites\tproof references")
    for g, s in summ.items():
        print("%s\t%d\t%d\t%d" % (g, *s))
    print("TOTAL\t%d\t%d\t%d" % (len(res), sum(s[1] for s in summ.values()), sum(s[2] for s in summ.values())))


if __name__ == "__main__":
    main()
