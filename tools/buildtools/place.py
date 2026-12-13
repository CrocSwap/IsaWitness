#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Critical-path-aware placement check: predict the cold build, with pipeline's C5 simulator, before a generator's
output lands (buildtools; surge-stageb, 2026-12-13).

    place.py --tree ROOT [ROOT ...] --times TSV|LOG ... --plan PLAN.json [--replace-prefix P] [--consumers C.json]
             [--family-map PREFIX=FAMILY ...] [--rwcheck PATH]

Base: every module under the --tree roots, with its recorded time (--times: the land store
~/fleet/rw/land-store/times.tsv (R3.3, A725-seconds), rwcheck's old `module key seconds` rows, a `module seconds`
TSV, or Lake logs). A base module with no recorded time is predicted by the
cost model (family by --family-map prefix, else the cold bound) and counted in the report.
Plan: pack.py's plan; its modules are added with their predicted costs and imports. --replace-prefix drops the base
modules a regeneration replaces. --consumers {"Existing.Module": ["Plan.Module", ...]} adds the edges from existing
modules that will import the plan.

The prediction runs rwcheck.budget_checks (pipeline's C5: critical path, total / 20, simulated 20-core schedule,
600 s each; C4: <= 60 s per module) twice: with the plan's MEDIAN costs and with its UPPER costs.
Exit 1 if the median run violates C4 or C5, or if any plan module's upper cost exceeds 60 s, or if --strict and the
upper run violates. The report lists plan modules on the predicted critical path and the plan's marginal cost on
each budget (after - before).
"""
import argparse, collections, importlib.util, json, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import costmodel as cm
from graph import Graph

# The gate's own C5 (launch-1 owns rwcheck since D566): read from the rewrite branch, not a working tree.
RWCHECK = "git:~/fleet/repos/IsaWitness:refs/heads/rewrite:tools/checks/rwcheck.py"
RWCHECK_FALLBACK = Path(__file__).resolve().parent.parent / "checks" / "rwcheck.py"


def load_rwcheck(spec_):
    """spec_: a file path, or git:REPO:REF:PATH (source read with git show). Falls back to the design-phase copy."""
    import os, subprocess, types
    if spec_.startswith("git:"):
        _, repo, ref, path = spec_.split(":", 3)
        r = subprocess.run(["git", "-C", os.path.expanduser(repo), "show", f"{ref}:{path}"], capture_output=True, text=True)
        if r.returncode == 0:
            mod = types.ModuleType("rwcheck")
            mod.__file__ = spec_
            exec(compile(r.stdout, spec_, "exec"), mod.__dict__)
            return mod, spec_
        print(f"place: note: cannot read {spec_} ({r.stderr.strip()[:80]}); using {RWCHECK_FALLBACK}")
        spec_ = str(RWCHECK_FALLBACK)
    sp = importlib.util.spec_from_file_location("rwcheck", spec_)
    mod = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(mod)
    return mod, spec_


class FakeTree:
    """The two attributes rwcheck.budget_checks reads: .modules (names) and .imports (name -> {(dep, all?)})."""
    def __init__(self, deps):
        self.modules = {m: None for m in deps}
        self.imports = {m: {(d, False) for d in ds} for m, ds in deps.items()}


def read_times(paths):
    out = {}
    for p in paths:
        got = {}
        for ln in open(p, errors="replace"):
            c = ln.rstrip("\n").split("\t")
            if len(c) >= 6 and c[3] == "a725eq":
                got[c[0]] = float(c[2]); continue          # land store (R3.3): module, key, A725-s, a725eq, log, core
            if len(c) == 3 and c[0] != "module":
                try:
                    got[c[0]] = float(c[2]); continue      # rwcheck store: module, build key, seconds
                except ValueError:
                    pass
        # a Lake log / `module seconds` TSV only when no store rows were found (a numeric build key in column 2
        # of a store row would otherwise read as seconds)
        out.update(got if got else cm.lake_times([p]))
    return out


def run(rw, deps, cost):
    v = collections.defaultdict(list)
    facts = rw.budget_checks(FakeTree(deps), cost, v)
    return facts, {k: list(x) for k, x in v.items() if x}


def numbers(deps, cost, cores=20):
    """critical path, total / cores, simulated schedule: the three C5 quantities, as floats (same rules as rwcheck)."""
    chain, finish = critical_chain(deps, cost)
    total = sum(cost.get(m, 0.0) for m in deps)
    users, waiting = collections.defaultdict(list), {m: len(set(deps[m])) for m in deps}
    for m in deps:
        for d in set(deps[m]):
            users[d].append(m)
    import heapq
    ready = collections.deque(sorted(m for m in deps if waiting[m] == 0))
    running, now = [], 0.0
    while ready or running:
        while ready and len(running) < cores:
            m = ready.popleft()
            heapq.heappush(running, (now + cost.get(m, 0.0), m))
        now, m = heapq.heappop(running)
        for u in sorted(users[m]):
            waiting[u] -= 1
            if waiting[u] == 0:
                ready.append(u)
    return {"critical path s": max(finish.values(), default=0.0), "total / 20 s": total / cores, "simulated s": now}


def critical_chain(deps, cost):
    finish = {}
    order = Graph(); order.deps = deps
    for m in order.order():
        finish[m] = cost.get(m, 0.0) + max((finish[d] for d in deps[m]), default=0.0)
    end = max(finish, key=finish.get) if finish else None
    chain = []
    while end:
        chain.append(end)
        end = max(deps[end], key=lambda d: finish[d], default=None)
    return chain, finish


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--tree", nargs="+", required=True); ap.add_argument("--times", nargs="+", required=True)
    ap.add_argument("--plan", required=True); ap.add_argument("--replace-prefix", action="append", default=[])
    ap.add_argument("--consumers"); ap.add_argument("--family-map", nargs="*", default=[])
    ap.add_argument("--rwcheck", default=str(RWCHECK)); ap.add_argument("--coef", default=str(cm.COEF))
    ap.add_argument("--strict", action="store_true"); ap.add_argument("--json")
    ap.add_argument("--only-timed", action="store_true", help="base = the modules that have a time (resolved under --tree)")
    a = ap.parse_args()
    rw, rw_src = load_rwcheck(a.rwcheck)
    reg = cm.load(a.coef)
    fmap = [tuple(x.split("=", 1)) for x in a.family_map]
    times = read_times(a.times)
    base = Graph.scan(a.tree, modules=sorted(times) if a.only_timed else None)
    drop = {m for m in base.deps if any(m == p or m.startswith(p + ".") for p in a.replace_prefix)}
    deps = {m: [d for d in ds if d not in drop] for m, ds in base.deps.items() if m not in drop}
    clos = None
    cost, predicted = {}, []
    for m in deps:
        if m in times:
            cost[m] = times[m]
        else:
            if clos is None:
                clos = base.closure_sizes()
            fam = next((f for p, f in fmap if m.startswith(p)), None)
            cost[m] = reg.estimate(cm.features(base.text[m], clos.get(m, 0)), fam).median
            predicted.append(m)
    plan = json.loads(Path(a.plan).read_text())
    pmods = {m["name"]: m for m in plan["modules"]}
    clash = [n for n in pmods if n in deps]
    if clash:
        raise SystemExit(f"place: plan modules already exist in the base tree (use --replace-prefix): {clash[:5]}")
    before_facts, before_v = run(rw, deps, cost)
    before_n = numbers(deps, cost)
    after = dict(deps)
    for n, m in pmods.items():
        missing = [i for i in m["imports"] if i not in deps and i not in pmods]
        after[n] = [i for i in m["imports"] if i in deps or i in pmods]
        if missing:
            print(f"place: note: {n} imports {len(missing)} modules outside the tree (treated as external): {missing[:3]}")
    if a.consumers:
        for user, used in json.loads(Path(a.consumers).read_text()).items():
            if user not in after:
                raise SystemExit(f"place: consumer {user} is not in the base tree")
            after[user] = list(dict.fromkeys(after[user] + used))
    res = {}
    for kind in ("median", "upper"):
        c = dict(cost)
        c.update({n: float(m[f"{kind}_s"]) for n, m in pmods.items()})
        facts, v = run(rw, after, c)
        chain, finish = critical_chain(after, c)
        on = [n for n in chain if n in pmods]
        nb = numbers(after, c)
        res[kind] = {"facts": facts, "violations": v, "plan modules on critical path": on,
                     "plan seconds on critical path": round(sum(c[n] for n in on), 1),
                     "delta (after - before)": {k: round(nb[k] - before_n[k], 1) for k in nb}}
    over = [n for n, m in pmods.items() if float(m["upper_s"]) > 60]
    report = {"rwcheck": rw_src, "unit": reg.d.get("unit", "?"), "base": {"modules": len(deps), "with recorded time": len(deps) - len(predicted), "predicted": len(predicted),
                       "dropped (replaced)": len(drop), "facts": before_facts, "violations": before_v},
              "plan": {"modules": len(pmods), "upper > 60 s": over, **plan.get("summary", {})},
              "after (plan at median)": res["median"], "after (plan at upper)": res["upper"]}
    print(json.dumps(report, indent=1, default=str))
    if a.json:
        Path(a.json).write_text(json.dumps(report, indent=1, default=str) + "\n")
    bad = bool(res["median"]["violations"]) or bool(over) or (a.strict and bool(res["upper"]["violations"]))
    if bad:
        d = res["median"]["delta (after - before)"]
        print("place: REJECT" + (f" (the base tree already violates C4/C5; the plan at median adds {d})" if before_v else ""))
    else:
        print("place: OK")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
