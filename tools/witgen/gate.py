"""D2303 W4 / D2305 witness gates (tools/witgen/gate.py).

  gate.py purpose <registry.tsv> <purpose.tsv> [<phasec claims.tsv> <phasec gates.py>]
      Every row with a kind (column 5) has a known kind fitting its purpose: claim-level rows
      (claim key or witness in claim_level(): claims.tsv theorems/witnesses, WITNESS_EXEMPT_IDS
      theorems, contract_nonvacuous, purpose.tsv's explicit names) need recorded-EL0+contract-
      system or replay; per-theorem rows accept synthesized too. Prints the metric.
  gate.py lint <module.lean>...
      No line of a generated module instantiates a predicate with a literal `True` (D2305: no
      trivial instantiation), helpers included; a frame parameter (reviewer-2: Regs, Site; an
      exit predicate a conclusion does not use) is exempted by a `/- frame -/` marker on its line.
  gate.py covreg <registry tsv> <coverage tsv> <out dir>
      Coverage rows (reviewer-2, D2157: the other branch of a claim) are checked exactly as
      registry rows, by C17 on swapped registries: pass j is the registry with each claim's row
      replaced by that claim's j-th coverage row (several coverage rows per claim are allowed).
      Prints the pass files; FAILs a coverage row whose claim has no registry row, a malformed
      row, or a kind outside KINDS.
  gate.py mutants <witgen dir> <src dir> <work dir> <build cmd>
      Negative controls: every spec's `negatives` entry is a mutant that falsifies one hypothesis
      (e.g. the load reads another slot, the store page is read-only). Each mutant is generated
      under a fresh name and built with `<build cmd> <module>` (cwd = work dir); it must FAIL,
      with an error inside the theorem named by `expect`. A mutant that builds is a trivial
      witness: the gate fails.
"""
import copy, json, os, re, subprocess, sys

KINDS = {"synthesized", "recorded-EL0+contract-system", "replay"}
CLAIM_KINDS = {"recorded-EL0+contract-system", "replay"}


def claim_level(pur, claims=None, gates=None):
    """The claim-level names (boss, D2305 implementation): every theorem and witness of phasec
    tools/claims.tsv, every theorem keyed in gates.py's WITNESS_EXEMPT_IDS (witnesses retiring
    an exemption), every contract_nonvacuous name, and the explicit names in purpose.tsv
    (W4 / replay)."""
    names = {l.split("\t")[0].strip() for l in open(pur).read().split("\n")
             if l.strip() and not l.startswith("#")}
    if claims:
        rows = [l.split("\t") for l in open(claims).read().split("\n") if l.strip()]
        hdr = rows[0]
        for r in rows[1:]:
            for col in ("theorem", "witness"):
                if col in hdr and hdr.index(col) < len(r) and r[hdr.index(col)].strip():
                    names.add(r[hdr.index(col)].strip())
    if gates:
        t = open(gates).read()
        a = t.index("WITNESS_EXEMPT_IDS = {")
        b = t.index("# end WITNESS_EXEMPT_IDS", a)
        names |= set(re.findall(r'^    "([^"]+)": \(', t[a:b], re.M))
    return names


def purpose(reg, pur, claims=None, gates=None):
    claims_set = claim_level(pur, claims, gates)
    bad, gen, legacy, nclaim = [], 0, 0, 0
    for n, line in enumerate(open(reg).read().split("\n"), 1):
        if not line.strip() or line.startswith("#"):
            continue
        cols = line.split("\t")
        if len(cols) < 5 or not cols[4].strip():
            legacy += 1
            continue
        kind = cols[4].strip()
        names = {cols[0].strip(), cols[1].strip() if len(cols) > 1 else ""}
        claim = bool(names & claims_set) or any("contract_nonvacuous" in x for x in names)
        nclaim += claim
        if kind not in KINDS:
            bad.append("%d: unknown kind %r" % (n, kind))
        elif claim and kind not in CLAIM_KINDS:
            bad.append("%d: claim-level row %s has kind %s (needs recorded or replay)"
                       % (n, cols[0], kind))
        else:
            gen += 1
    for b in bad:
        print("FAIL\tpurpose\t" + b)
    print("SUMMARY\tpurpose\tclaim_names=%d\tlabelled=%d\tclaim_rows=%d\tlegacy=%d\tfailed=%d"
          % (len(claims_set), gen, nclaim, legacy, len(bad)))
    return not bad


def lint(paths):
    """`lint --all <repo>`: every D2049 module (reviewer-2: the rules hold repo-wide), with the
    shrink-only baseline tools/witgen/lint-baseline.tsv (path, then the offending line or the
    message as printed after `path[:line]: `, then a required reason): a baselined finding prints
    BASELINE, a baseline row that no longer matches FAILs (stale: delete it), and a row without
    a reason FAILs (reviewer-2: each row says why it is harmless or names its coverage row)."""
    base, root = None, None
    if paths[:1] == ["--all"]:
        import glob
        root = paths[1]
        paths = sorted(glob.glob(os.path.join(root, "IsaWitness/Release/Export/D2049/*.lean"))
                       + glob.glob(os.path.join(root, "IsaWitness/Release/Export/Syn*.lean")))
        base, noreason = {}, []
        for l in open(os.path.join(root, "tools/witgen/lint-baseline.tsv"), encoding="utf-8"):
            if l.strip() and not l.startswith("#"):
                c = l.rstrip("\n").split("\t")
                base[tuple(c[:2])] = False
                if len(c) < 3 or not c[2].strip():
                    noreason.append("baseline row without a reason (3rd column): %s"
                                    % "\t".join(c[:2]))
    # reviewer-2 A1b (3): a literal True inside a REGISTERED witness gets its own message, so a
    # baseline row written for an unregistered legacy witness cannot cover it once re-registered
    reg = set()
    if root is not None:
        for f in ("tools/d2049-witnesses.tsv", "tools/d2049-coverage.tsv"):
            for l in open(os.path.join(root, f), encoding="utf-8"):
                c = l.split("\t")
                if len(c) > 1:
                    reg.add(c[1].strip())
    dname = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*"
                       r"(?:abbrev|def|theorem|lemma|instance|example|structure)\s+(\S+)")
    bad = []
    for p in paths:
        mod = os.path.relpath(p, root)[:-5].replace("/", ".") if root is not None else ""
        cur = None
        for n, line in enumerate(open(p, encoding="utf-8"), 1):
            m = dname.match(line)
            if m:
                cur = m.group(1)
            if re.search(r"=>\s*True\b", line) and "/- frame -/" not in line:
                if "%s.%s" % (mod, cur) in reg:
                    bad.append("%s:%d: literal True instantiation in registered witness %s: %s"
                               % (p, n, cur, line.strip()))
                else:
                    bad.append("%s:%d: literal True instantiation: %s" % (p, n, line.strip()))
            # reviewer-2 LOW-2: a label that makes nothing public (an empty `pub` list, a
            # constant-False `pubMem`) relates any two states; no frame exemption
            if re.search(r"\bpub\s*:=\s*\[\s*\]", line):
                bad.append("%s:%d: empty pub list in a label: %s" % (p, n, line.strip()))
            if re.search(r"\bpubMem\s*:=\s*fun\b[^=]*=>\s*False\b", line):
                bad.append("%s:%d: constant-False pubMem in a label: %s" % (p, n, line.strip()))
        # reviewer-2 LOW-A: a regex cannot see a label split over lines or a named constant
        # predicate, so a module that defines a label (a `Lab`-valued def) must also state that its
        # public memory is non-constant: a theorem `..._nonconst` (as PairW.pubK_nonconst)
        txt = open(p, encoding="utf-8").read()
        if (re.search(r"^(?:private )?(?:abbrev|def) \w+ :[^:=]*\bLab :=", txt, re.M)
                and not re.search(r"^(?:private )?theorem \w*_nonconst\b", txt, re.M)):
            bad.append("%s: defines a Lab but states no ..._nonconst theorem (reviewer-2 LOW-A)"
                       % p)
        # reviewer-2 C1 (fix B): C17 sees Prop binders, not a precondition moved into a subtype
        # binder; a public theorem with a `{_ // _}` binder needs `NAME_nonempty : Nonempty {…}`
        for m in re.finditer(r"^theorem (\S+)((?:(?!:=).)*?)\(\w+ : \{[^{}]*//", txt,
                             re.M | re.S):
            nm = m.group(1)
            if not re.search(r"^(?:private )?theorem %s_nonempty\s*:\s*Nonempty\s*\{"
                             % re.escape(nm), txt, re.M):
                bad.append("%s: public theorem %s has a subtype binder but no %s_nonempty : "
                           "Nonempty {…} (reviewer-2 C1)" % (p, nm, nm))
        # reviewer-2 (LOW-A residual): an anonymous label (a structure literal with `pubMem :=`
        # passed inline) is allowed only as the body of a Lab-valued def; with the rule above,
        # that def's module then states a ..._nonconst theorem
        decl = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*"
                          r"(abbrev|def|theorem|lemma|instance|example|structure)\b(.*)$")
        cur = None
        for n, line in enumerate(txt.split("\n"), 1):
            m = decl.match(line)
            if m:
                cur = (m.group(1), m.group(2), n)
            if re.search(r"\bpubMem\s*:=", line):
                ok = (cur is not None and cur[0] in ("abbrev", "def")
                      and re.search(r"\bLab\s*:=", "\n".join(txt.split("\n")[cur[2] - 1:n])))
                if not ok:
                    bad.append("%s:%d: inline label literal (pubMem := outside a Lab-valued def):"
                               " %s" % (p, n, line.strip()))
    if base is not None:
        keep = []
        for b in bad:
            m = re.match(r"(.+?\.lean)(?::\d+)?: (.*)$", b)
            key = (os.path.normpath(os.path.relpath(m.group(1), root)), m.group(2).strip())
            if key in base:
                base[key] = True
                print("BASELINE\tlint\t" + b)
            else:
                keep.append(b)
        bad = keep + ["stale baseline row (no longer found; delete it): %s\t%s" % k
                      for k, hit in base.items() if not hit] + noreason
    for b in bad:
        print("FAIL\tlint\t" + b)
    print("SUMMARY\tlint\tfiles=%d\tfailed=%d" % (len(paths), len(bad)))
    return not bad


def encode(spec):
    if "single" in spec:
        import gen_arm
        return hex(gen_arm.single(spec)[0])
    op = 0xf9000000 if spec["rw"] else 0xf9400000
    return "%#010x" % (op | ((spec["off"] // 8) << 10) | (spec["rn"] << 5) | spec["rt"])


def owner(path, line):
    name = None
    for i, l in enumerate(open(path, encoding="utf-8"), 1):
        if i > line:
            break
        m = re.match(r"(?:private )?(?:theorem|def) (\w+)", l)
        if m:
            name = m.group(1)
    return name


def covreg(reg, cov, outdir):
    rows = [l for l in open(reg).read().split("\n") if l.strip()]
    keys = [l.split("\t")[0] for l in rows]
    ok, per = True, {}
    for l in open(cov).read().split("\n"):
        if not l.strip():
            continue
        c = l.split("\t")
        if len(c) != 5 or c[2] != "joint" or c[4] not in KINDS:
            print("FAIL\tcoverage\tmalformed row\t%s" % l[:120]); ok = False; continue
        if c[0] not in keys:
            print("FAIL\tcoverage\tclaim has no registry row\t%s" % c[0]); ok = False; continue
        per.setdefault(c[0], []).append(l)
    n = max((len(v) for v in per.values()), default=0)
    os.makedirs(outdir, exist_ok=True)
    for j in range(n):
        out = [per[k][j] if k in per and j < len(per[k]) else r for k, r in zip(keys, rows)]
        f = os.path.join(outdir, "cov%d.tsv" % j)
        open(f, "w").write("\n".join(out) + "\n")
        print("PASS_FILE\t%s\t%d" % (f, sum(1 for k in per if j < len(per[k]))))
    print("SUMMARY\tcovreg\tclaims=%d\trows=%d\tpasses=%d\tfailed=%d"
          % (len(per), sum(map(len, per.values())), n, 0 if ok else 1))
    return ok


PAIR_FAM = {"ldpPost": "ldpPost", "ldpPostSp": "ldpPost", "ldpB": "ldpB", "stpPre": "stpPre",
            "stpPreX": "stpPre", "stpOff": "stpOff"}


def mutants(wg, src, work, build):
    sys.path.insert(0, wg)
    import gen_state, gen_arm
    tpl = json.load(open(os.path.join(wg, "ldstu.tpl.json")))
    ok = True

    def wnegs(wspec, kind):
        wok = True
        # W-spec negatives (D2286 A2): mutate the GENERATED W module's text inside one named
        # theorem and require the build to fail inside that theorem (instance lists, whose
        # value facts and byte proofs no state patch isolates)
        for neg in wspec.get("negatives", []) if kind != "s" else []:
            mod = wspec["module"].split(".")[-1]
            txt = open(os.path.join(src, "D2049", mod + ".lean")).read()
            st = re.search(r"^(?:private )?theorem %s\b" % re.escape(neg["in"]), txt, re.M)
            nx = re.search(r"^(?:/--|(?:private )?theorem |end |section )", txt[st.end():], re.M)
            a, b = st.start(), st.end() + nx.start()
            old, new = neg["replace"]
            assert txt[a:b].count(old) == 1, ("W negative: not exactly once", neg["id"])
            name = "Mu" + neg["id"]
            d = os.path.join(work, "IsaWitness/Release/Export/D2049")
            os.makedirs(d, exist_ok=True)
            open(os.path.join(d, name + "W.lean"), "w").write(
                txt[:a] + txt[a:b].replace(old, new) + txt[b:])
            r = subprocess.run(build + ["Release/Export/D2049/" + name + "W"], cwd=work,
                               capture_output=True, text=True)
            errs = re.findall(r"IsaWitness/(\S+?)\.lean:(\d+):\d+: error", r.stdout + r.stderr)
            at = owner(os.path.join(work, "IsaWitness", errs[0][0] + ".lean"),
                       int(errs[0][1])) if errs else None
            if at in neg["expect"]:
                print("OK\tmutant\t%s\t%s fails at %s (%s)" % (mod, neg["id"], at, neg["why"]))
            else:
                wok = False
                print("FAIL\tmutant\t%s\t%s: expected failure in %s, got %s" % (
                    mod, neg["id"], neg["expect"], at or "a clean build"))
        return wok

    for f in sorted(os.listdir(os.path.join(wg, "specs"))):
        if f.endswith("W.json") or not f.endswith(".json") or ".tables." in f:
            continue
        only = os.environ.get("MUTANTS_ONLY")   # optional spec filter (runs stay under R5/D733)
        if only and f[:-5] not in only.split(","):
            continue
        spec = json.load(open(os.path.join(wg, "specs", f)))
        wspec = json.load(open(os.path.join(wg, "specs", f[:-5] + "W.json")))
        kind = os.environ.get("MUTANTS_KIND", "")   # "w": only the W-spec negatives (R5)
        for neg in spec.get("negatives", []) if kind != "w" else []:
            m = copy.deepcopy(spec)
            m.pop("negatives")
            m.update(neg["patch"])
            m["name"] = "Mu" + neg["id"]  # ids are unique across specs (C6: short names)
            m["mutant"] = True   # gen_arm: a mutant may move the VA off the data slot
            if "pair" not in m:   # pair specs keep their word (gen_arm.PAIRS)
                m["words"] = [encode(m)] + m["words"][1:]
            files = {}
            files.update(gen_state.render(src, m))
            arm, armtxt, emitd = gen_arm.render(src, m)
            files[arm] = armtxt
            w = copy.deepcopy(wspec)
            if "pair" in m:
                fam = PAIR_FAM[m["pair"]]
            elif "single" in m:
                fam = "storeSingle" if m["rw"] else "loadSingle"
            else:
                fam = ("store" if m["rw"] else "load") + ("B" if m["rn"] == 31 else "")
            for k in list(w):   # one family, at the mutant's arm (a W spec may carry more, rrT)
                if isinstance(w[k], str) and w[k].startswith("@arm:") or \
                        isinstance(w[k], list):   # instance lists (viewN): W negatives below
                    del w[k]
            w[fam] = emitd
            w.pop("coverage", None)
            w["module"] = "IsaWitness.Release.Export.D2049.%sW" % m["name"]
            w["header"] = dict(w["header"], MODNS=w["module"],
                               IMPORTS="public import IsaWitness.Release.Export.%s\n"
                               "public import IsaWitness.Release.Export.KitLoadVal" % arm)
            jp = os.path.join(work, m["name"] + ".wspec.json")
            json.dump(w, open(jp, "w"))
            tp = os.path.join(work, "tpl.json")
            json.dump(tpl, open(tp, "w"))
            d = os.path.join(work, "IsaWitness/Release/Export")
            os.makedirs(os.path.join(d, "D2049"), exist_ok=True)
            for k, v in files.items():
                open(os.path.join(d, k + ".lean"), "w").write(v)
            subprocess.run([sys.executable, os.path.join(wg, "emit.py"), tp, jp,
                            os.path.join(d, "D2049", m["name"] + "W.lean")],
                           check=True, stdout=subprocess.DEVNULL)
            subprocess.run([sys.executable, os.path.join(wg, "fixb.py"), d, m["name"], arm,
                            os.path.join(d, "D2049", m["name"] + "W.lean")], check=True)
            suffixes = ("", "Arm") if "single" in m else ("", "Sys", "Start", "Arm")
            mods = ["Release/Export/" + m["name"] + s for s in suffixes]
            mods.append("Release/Export/D2049/" + m["name"] + "W")
            failed_at = None
            for mod in mods:
                r = subprocess.run(build + [mod], cwd=work, capture_output=True, text=True)
                errs = re.findall(r"IsaWitness/(\S+?)\.lean:(\d+):\d+: error", r.stdout + r.stderr)
                if errs:
                    p, ln = errs[0]
                    failed_at = (mod, owner(os.path.join(work, "IsaWitness", p + ".lean"),
                                            int(ln)))
                    break
            if failed_at and failed_at[1] in neg["expect"]:
                print("OK\tmutant\t%s\t%s fails at %s (%s)" % (spec["name"], neg["id"],
                                                             failed_at[1], neg["why"]))
            else:
                ok = False
                print("FAIL\tmutant\t%s\t%s: expected failure in %s, got %s" % (
                    spec["name"], neg["id"], neg["expect"], failed_at or "a clean build"))
        ok = wnegs(wspec, kind) and ok
    # W-only specs (a family over a registered instance: NextAtW, PairW, HeapW)
    for f in sorted(os.listdir(os.path.join(wg, "specs"))):
        if not f.endswith("W.json") or os.path.exists(
                os.path.join(wg, "specs", f[:-6] + ".json")):
            continue
        only = os.environ.get("MUTANTS_ONLY")
        if only and f[:-5] not in only.split(","):
            continue
        ok = wnegs(json.load(open(os.path.join(wg, "specs", f))),
                   os.environ.get("MUTANTS_KIND", "")) and ok
    print("SUMMARY\tmutants\tfailed=%d" % (0 if ok else 1))
    return ok


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "purpose":
        r = purpose(sys.argv[2], sys.argv[3], *(sys.argv[4:6]))
    elif cmd == "lint":
        r = lint(sys.argv[2:])
    elif cmd == "covreg":
        r = covreg(sys.argv[2], sys.argv[3], sys.argv[4])
    elif cmd == "mutants":
        r = mutants(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5].split())
    else:
        sys.exit(__doc__)
    sys.exit(0 if r else 1)
