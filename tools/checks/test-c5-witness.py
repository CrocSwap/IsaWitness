#!/usr/bin/env python3
"""Discriminating plant tests for D2355/D2356 (C5 witness-only leaf exclusion + C5w 300 s cap)."""
import collections
import pathlib
import sys
import time

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))
import rwcheck


class FakeTree:
    """Minimal Tree stand-in for testing witness_exclusion and budget_checks."""
    def __init__(self, modules, imports, links=(), kinds=None):
        self.repo = "."
        self.ref = "HEAD"
        self.files = {path: "0" * 40 for _, path in modules.items()}
        self.links = set(links)
        self.modules = {m: (path, "0" * 40) for m, path in modules.items()}
        self.imports = {m: [(d, False) for d in imports.get(m, [])] for m in modules}
        self._kinds = kinds or {}

    def kind(self, m):
        return self._kinds.get(m, "code")


def run_case(name, tree, times, reg="", bas="", cov=""):
    v = collections.defaultdict(list)
    facts = rwcheck.budget_checks(tree, times, v, reg_text=reg, bas_text=bas, cov_text=cov)
    return v, facts


def main():
    passed = failed = 0

    def check(name, cond, detail=""):
        nonlocal passed, failed
        status = "PASS" if cond else "FAIL"
        print(f"  [{status}] {name:34s} {detail}")
        if cond:
            passed += 1
        else:
            failed += 1

    # Base valid shipped graph: Signed -> Export.Core -> Lib; D2049.W1 (leaf) -> Export.Core; Syn1 -> Lib; D2049.Syn1W -> Syn1
    base_mods = {
        "IsaWitness.Release.Signed": "IsaWitness/Release/Signed.lean",
        "IsaWitness.Release.Export.Core": "IsaWitness/Release/Export/Core.lean",
        "IsaWitness.Lib": "IsaWitness/Lib.lean",
        "IsaWitness.Release.Export.D2049.W1": "IsaWitness/Release/Export/D2049/W1.lean",
        "IsaWitness.Release.Export.Syn1": "IsaWitness/Release/Export/Syn1.lean",
        "IsaWitness.Release.Export.D2049.Syn1W": "IsaWitness/Release/Export/D2049/Syn1W.lean",
    }
    base_imps = {
        "IsaWitness.Release.Signed": ["IsaWitness.Release.Export.Core"],
        "IsaWitness.Release.Export.Core": ["IsaWitness.Lib"],
        "IsaWitness.Lib": [],
        "IsaWitness.Release.Export.D2049.W1": ["IsaWitness.Release.Export.Core"],
        "IsaWitness.Release.Export.Syn1": ["IsaWitness.Lib"],
        "IsaWitness.Release.Export.D2049.Syn1W": ["IsaWitness.Release.Export.Syn1"],
    }
    base_times = {m: 10.0 for m in base_mods}
    base_reg = "IsaWitness.Release.Export.Core.thm\tIsaWitness.Release.Export.D2049.W1.w\tjoint\tnote\n"

    # Plant 1: excluded leaf witness modules (D2049.* and Syn* -> D2049.Syn*W) PASS
    v, facts = run_case("excludedLeafOk", FakeTree(base_mods, base_imps), base_times, reg=base_reg)
    check(
        "pExcludedLeafOk",
        not any(v.values()) and "excl. 3 witness-only leaf mod(s)" in facts["C5 scope (D870/D2355)"],
        f"v={dict(v)} scope={facts['C5 scope (D870/D2355)']}",
    )

    # Plant 2: non-witness module importing a D2049.* witness module -> FAIL C5w witness-leaf AND counts in C5
    imps2 = {k: list(val) for k, val in base_imps.items()}
    imps2["IsaWitness.Release.Export.D2049.W1"] = ["IsaWitness.Lib"]
    imps2["IsaWitness.Release.Export.Core"].append("IsaWitness.Release.Export.D2049.W1")
    v, facts = run_case("nonWitnessImportsWitness", FakeTree(base_mods, imps2), base_times, reg=base_reg)
    check(
        "pNonWitnessImportsWitnessFail",
        bool(v["C5w witness-leaf"]) and "imports witness-only module" in v["C5w witness-leaf"][0]
        and "excl. 2 witness-only leaf mod(s)" in facts["C5 scope (D870/D2355)"],
        f"v={v['C5w witness-leaf']}",
    )

    # Plant 3: non-witness module importing a Syn* fixture -> FAIL C5w witness-leaf AND counts in C5
    imps3 = {k: list(val) for k, val in base_imps.items()}
    imps3["IsaWitness.Release.Export.Core"].append("IsaWitness.Release.Export.Syn1")
    v, facts = run_case("nonWitnessImportsSyn", FakeTree(base_mods, imps3), base_times, reg=base_reg)
    check(
        "pNonWitnessImportsSynFail",
        bool(v["C5w witness-leaf"]) and "Syn1" in v["C5w witness-leaf"][0]
        and "excl. 2 witness-only leaf mod(s)" in facts["C5 scope (D870/D2355)"],
        f"v={v['C5w witness-leaf']}",
    )

    # Plant 4: path trick A — symlink under IsaWitness/Release/Export/D2049/ -> FAIL C5w witness-leaf
    v, facts = run_case(
        "symlinkPathTrick",
        FakeTree(base_mods, base_imps, links={"IsaWitness/Release/Export/D2049/Sneaky.lean"}),
        base_times,
        reg=base_reg,
    )
    check(
        "pPathTrickSymlinkFail",
        bool(v["C5w witness-leaf"]) and "symlink" in v["C5w witness-leaf"][0],
        f"v={v['C5w witness-leaf']}",
    )

    # Plant 5: path trick B — non-canonical path for a D2049.* module -> FAIL C5w witness-leaf
    mods5 = dict(base_mods)
    mods5["IsaWitness.Release.Export.D2049.W1"] = "IsaWitness/Release/Export/Other/W1.lean"
    v, facts = run_case("nonCanonicalPathTrick", FakeTree(mods5, base_imps), base_times, reg=base_reg)
    check(
        "pPathTrickNonCanonicalFail",
        bool(v["C5w witness-leaf"]) and "non-canonical path" in v["C5w witness-leaf"][0]
        and "excl. 2 witness-only leaf mod(s)" in facts["C5 scope (D870/D2355)"],
        f"v={v['C5w witness-leaf']}",
    )

    # Plant 6: path trick C — non-witness module with D2049 in another namespace (Release.D2049.Heavy)
    # is NOT excluded and counts in C5 (triggers C5 cold-budget failure if over COLD_MAX_S)
    mods6 = dict(base_mods)
    mods6["IsaWitness.Release.D2049.Heavy"] = "IsaWitness/Release/D2049/Heavy.lean"
    imps6 = {k: list(val) for k, val in base_imps.items()}
    imps6["IsaWitness.Release.D2049.Heavy"] = []
    imps6["IsaWitness.Release.Export.Core"].append("IsaWitness.Release.D2049.Heavy")
    # Build a serial chain in non-witness Release.D2049.* of modules of 55 s each, just long enough to pass COLD_MAX_S
    times6 = dict(base_times)
    prev = None
    for i in range(int(rwcheck.COLD_MAX_S // 55) + 1):
        nm = f"IsaWitness.Release.D2049.Heavy{i}"
        mods6[nm] = f"IsaWitness/Release/D2049/Heavy{i}.lean"
        imps6[nm] = [prev] if prev else []
        times6[nm] = 55.0
        prev = nm
    imps6["IsaWitness.Release.Export.Core"].append(prev)
    times6["IsaWitness.Release.D2049.Heavy"] = 10.0
    v, facts = run_case("nonExportD2049NotExcluded", FakeTree(mods6, imps6), times6, reg=base_reg)
    check(
        "pPathTrickNonExportD2049CountsInC5",
        bool(v["C5 cold-budget"]) and "excl. 3 witness-only leaf mod(s)" in facts["C5 scope (D870/D2355)"],
        f"v={v['C5 cold-budget']}",
    )

    # Plant 7: path trick D — claimed export hiding under Release.Export.D2049.* -> FAIL C5w witness-leaf
    reg7 = base_reg + "IsaWitness.Release.Export.D2049.W1.fakeClaim\tIsaWitness.Release.Export.D2049.Syn1W.w\tjoint\tnote\n"
    v, facts = run_case("claimedUnderD2049", FakeTree(base_mods, base_imps), base_times, reg=reg7)
    check(
        "pPathTrickClaimedInD2049Fail",
        bool(v["C5w witness-leaf"]) and "claimed/non-witness export" in v["C5w witness-leaf"][0],
        f"v={v['C5w witness-leaf']}",
    )

    # Plant 8 (D2356): witness cone exceeds 300 s calibrated cap -> FAIL C5w witness-cold-budget (while C5 stays OK!)
    mods8 = dict(base_mods)
    imps8 = {k: list(val) for k, val in base_imps.items()}
    times8 = dict(base_times)
    prev = None
    # Serial chain of 7 witness modules x 55 s = 385 s critical path -> > 300 s C5w cap
    for i in range(7):
        nm = f"IsaWitness.Release.Export.D2049.Chain{i}"
        mods8[nm] = f"IsaWitness/Release/Export/D2049/Chain{i}.lean"
        imps8[nm] = [prev] if prev else ["IsaWitness.Lib"]
        times8[nm] = 55.0
        prev = nm
    v, facts = run_case("witnessOver300s", FakeTree(mods8, imps8), times8, reg=base_reg)
    check(
        "pWitnessConeOver300sFail",
        bool(v["C5w witness-cold-budget"]) and not v["C5 cold-budget"] and not v["C5w witness-leaf"],
        f"v={v['C5w witness-cold-budget']}",
    )

    # Plant 9: current main. These budgets refuse no land any more, they are report lines; so the case asks that the report
    # names every kind of finding with its number and counts the modules without a stored time, not that there is no finding
    repo = str(pathlib.Path.home() / "fleet/repos/IsaWitness")
    wt = str(pathlib.Path.home() / "fleet/rw/IsaWitness-rewrite")
    if pathlib.Path(repo).exists() and pathlib.Path(wt).exists():
        t0 = time.monotonic()
        ns = rwcheck.Namespaces(rwcheck.show(repo, "main", rwcheck.NAMESPACES))
        tree = rwcheck.Tree(repo, "main", ns)
        times, c5_times = rwcheck.stored_times(wt)[:2]
        v = collections.defaultdict(list)
        t_bc0 = time.monotonic()
        facts = rwcheck.budget_checks(tree, times, v, c5_times)
        dt_bc = time.monotonic() - t_bc0
        report = rwcheck.budget_report(tree, times, c5_times)
        untimed = sum("no recorded build time" in x for x in v["C4 module-time"])
        check(
            "pLiveMainReported",
            all(report.get(f"{k} (report only, D2588)", "").startswith(f"{len(v[k])} finding(s): ") for k in v if v[k] and k != "C4 module-time")
            and f"{untimed} module(s) without a stored time" in report["module times (report only, D2588)"],
            f"findings={ {k: len(x) for k, x in v.items() if x} } dt_budget={dt_bc:.2f}s C5={facts['simulated cold build']} | C5w={facts['C5w witness cone (D2355/D2356)']}",
        )

    print(f"\nC5 witness plants summary: {passed}/{passed + failed} passed")
    sys.exit(0 if failed == 0 else 1)


if __name__ == "__main__":
    main()
