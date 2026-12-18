"""D2303 W3 witness emitter. Renders a D2049 witness module from a JSON spec.

spec = {"module": ..., "kind": "synthesized" | "recorded-EL0+contract-system" | "replay",
        "header": {...}, "load"|"store"|"loadB"|"storeB": {placeholder: value, ...} | null}
Families: load/store (`LineCert.LdstU`, base `Rn ≠ 31`), loadB/storeB (`LineCert.LdstUB`, base
`SP`). A family whose spec value is a LIST (viewN/viewBN) renders one block per instance, each
with its `SUF` name suffix: the first instance's row is the registry row, the others are coverage
rows (D2157), printed with a leading `COV<TAB>`. Each public witness gets a `<name>_kind : String`
constant carrying the label (D2305), and
the emitter prints the registry rows (5th column = kind) for the purpose gate (W4).
"""
import json, sys
KINDS = {"synthesized", "recorded-EL0+contract-system", "replay"}
FAMS = [("loadSingle", ["armLoadSingle", "loadSingleStep"],
         "SingleMode SingleCase loadSingleProg siteLoadSingle offsetAt loadBindsB"),
        ("storeSingle", ["armStoreSingle", "storeSingleStep"],
         "SingleMode SingleCase storeSingleProg siteStoreSingle offsetAt"),
        ("load", ["armLoadU", "loadUStep"], "siteLoadU loadBinds"),
        ("store", ["armStoreU", "storeUStep"], "siteStoreU"),
        ("loadB", ["armLoadUB", "loadUStepB"], "siteLoadUB loadBindsB"),
        ("storeB", ["armStoreUB", "storeUStepB"], "siteStoreUB"),
        ("view", ["loadBinds_of_view"], ""), ("viewB", ["loadBindsB_of_view"], ""),
        ("viewW", ["loadBinds_of_view_w"], ""), ("viewBW", ["loadBindsB_of_view_w"], ""),
        ("viewN", ["loadBinds_of_view_n"], ""), ("viewBN", ["loadBindsB_of_view_n"], ""),
        ("ldpPost", ["armLdpPost", "ldpPostStep", "siteLdpPost_of_view",
                     "ReadReadyViewTc.ldp_readReadyT"], ""),
        ("ldpB", ["armLdpB", "ldpStepB", "siteLdpB_of_view"], ""),
        ("stpPre", ["armStpPre", "stpPreStep"], ""), ("stpOff", ["armStpOff", "stpOffStep"], ""),
        ("rrT", ["ReadReadyViewTc.ldr_readReadyT", "ReadReadyViewTc.accScope_accGPR0T"], ""),
        ("nextAt", ["nextWordFacts_at"], ""),
        ("pairW", ["ready_pair", "hprog_of_line", "hup_of_line", "readyInit", "lineInit",
                   "ready_of_start"], ""),   # A1b: the entry lemmas at the real site
        ("heapW", ["line_run_H", "hstep_of_ldp"], "")]
P_IMPORTS = ("public import IsaWitness.Release.Export.LineCert.LdpStp\n"
             "public import IsaWitness.Release.Export.ReadReadyViewTc\n"
             "public import IsaWitness.Release.Export.D2049.RatCarrier")
B_IMPORTS = ("public import IsaWitness.Release.Export.LineCert.LdstUB\n"
             "public import IsaWitness.Release.Export.ReadReadyViewTc\n"
             "public import IsaWitness.Release.Export.IscStoreSp")


def c6(text):
    """C6: break a line over 100 characters at its last top-level space before column 99, the
    rest indented 4 deeper (term mode and tactic arguments only; the templates avoid `--`)."""
    out = []
    for l in text.split("\n"):
        while len(l) > 100:
            ind = len(l) - len(l.lstrip())
            cut, depth = -1, 0
            for j, ch in enumerate(l[:99]):
                depth += ch in "([{⟨"
                depth -= ch in ")]}⟩"
                if ch == " " and j > ind and depth <= 0 and l[j + 1:j + 2] != "+":
                    cut = j
            if cut < 0:
                cut = max((j for j in range(ind + 1, 99) if l[j] == " " and l[j + 1] != "+"),
                          default=-1)
            assert cut > ind, ("C6: no break", l)
            out.append(l[:cut])
            l = " " * (ind + 4) + l[cut + 1:]
        out.append(l)
    return "\n".join(out)


def fill(t, d):
    for k, v in d.items():
        t = t.replace("@%s@" % k, str(v))
    assert "@" not in t.replace("@[", "").replace("@WithS3Facts", "").replace("@scallPT", ""), \
        "unfilled placeholder"
    return t


def main():
    tpl = json.load(open(sys.argv[1])); spec = json.load(open(sys.argv[2])); out = sys.argv[3]
    kind = spec["kind"]; assert kind in KINDS, kind
    fams = [f for f in FAMS if spec.get(f[0])]
    hdr = dict(spec["header"])
    hdr["LCNAMES"] = " ".join(f[2] for f in fams if f[2])
    hdr["LDSTU"] = ("" if all(f[0] == "nextAt" for f in fams)
                    else "public import IsaWitness.Release.Export.LineCert.LdstU\n")
    if any(f[0].endswith("B") for f in fams) and B_IMPORTS not in hdr["IMPORTS"]:
        hdr["IMPORTS"] = hdr["IMPORTS"] + "\n" + B_IMPORTS
    if any(f[0] in ("ldpPost", "ldpB", "stpPre", "stpOff", "rrT") for f in fams):
        for imp in P_IMPORTS.split("\n"):
            if imp not in hdr["IMPORTS"]:
                hdr["IMPORTS"] += "\n" + imp
    if any(f[0].startswith("view") for f in fams):
        hdr["IMPORTS"] += ("\npublic import IsaWitness.Release.Export.LineCert.LdstUView"
                           "\npublic import IsaWitness.Release.Export.D2049.RatCarrier")
    if any(f[0] in ("viewN", "viewBN") for f in fams):
        hdr["IMPORTS"] += "\npublic import IsaWitness.Release.Export.LineCert.LdstUViewN"
    if any(f[0].endswith("Single") for f in fams):
        hdr["IMPORTS"] += "\npublic import IsaWitness.Release.Export.LineCert.LdstReg"
    if any(f[0].endswith("Single") and spec[f[0]]["RN"] == 31 for f in fams):
        hdr["IMPORTS"] += "\n" + B_IMPORTS
    body = fill(tpl["header"], hdr)
    rows = []
    has_load = any(f[0].startswith(("load", "ldp", "stp")) for f in fams)
    for i, (fam, names, _) in enumerate(fams):
        insts = spec[fam] if isinstance(spec[fam], list) else [spec[fam]]
        for j, inst in enumerate(insts):
            key = fam + "Sp" if fam.endswith("Single") and inst["RN"] == 31 else fam
            block = tpl[key]
            if key == "loadSingle":
                bits = inst["DSZ"]
                narrow = bits == 32
                block = block.replace("@SITE_BIND@", tpl[f"loadSingle{bits}"])
                inst = dict(inst, VIEW="rd, dis" if narrow else "-, -",
                            OPEN="open ReadReadyView in\n" if narrow else "",
                            LOADED=inst["EXPECT"] if narrow else inst["VALNAME"],
                            RESULT=inst["EXPECT"] if narrow else inst["S"] + "." + inst["VALNAME"])
            blk = fill(block, inst)
            if fam in ("store", "storeB", "storeSingle") and not has_load and i == 0:
                k = blk.index("private theorem")
                blk = blk[:k] + tpl["hcanon"] + blk[k:]
            body += blk + ("\n" if fam.startswith(("load", "view")) else "")
            body = body.rstrip("\n") + "\n"
            for n in names:
                claim = ("IsaWitness.Release.Export." + n if "." in n
                         else "IsaWitness.Release.Export.LineCert." + n)
                note = inst.get("NOTE", spec.get("note", "generated (W3)")) \
                    if isinstance(spec[fam], list) else spec.get("note", "generated (W3)")
                rows.append(("COV\t" if j else "") + "%s\t%s.w_%s%s\tjoint\t%s\t%s"
                            % (claim, spec["module"], n.split(".")[-1], inst.get("SUF", "")
                               if isinstance(spec[fam], list) else "", note, kind))
    wit = [r.split("\t")[-4].split(".w_")[1] for r in rows]
    kinds = "\n".join('/-- D2305 witness kind of `w_%s`. -/\ndef w_%s_kind : String := "%s"\n'
                      % (w, w, kind) for w in wit)
    body += "\n" + kinds + "\n" + fill(tpl["footer"].lstrip("\n"), hdr)
    open(out, "w").write(c6(body))
    print("\n".join(rows))


if __name__ == "__main__":
    main()
