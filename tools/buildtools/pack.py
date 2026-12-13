#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Splitter/packer for generator output (buildtools; surge-stageb, 2026-12-13).

A generator hands over UNITS (one declaration group each: a function's ok.f, a form's facts, ...) instead of
writing module files. pack.py decides the modules:

  1. split: units go into modules level by level of the unit dependency DAG, so the module DAG is no deeper than the
     unit DAG, and no module's predicted UPPER cost exceeds max_s (30 s: R-30s, 2x margin under the 60 s check).
     A wide level is spread over up to `cores` modules (target = level work / cores, at least 2 x small_s), so
     one level does not serialise behind a few 30 s modules. On a narrow level (at most `cores` critical units), a
     unit on the unit-level critical path gets a module of its own, so nothing is packed onto the critical path.
     A unit that alone exceeds max_s is an error: the generator must split it.
  2. merge: modules whose upper cost is below small_s are merged into CLOSED merge sets only: no member reaches
     another member through any path (so no member's olean is needed to build the set, and no cycle can form), the
     set stays <= max_s, and the merge is accepted only if the plan's critical path (with the given ready times of
     external imports) does not grow. Modules on the critical path are never merged.
     A merged module is costed by Registry.pack: max(additive estimate, 0.93 x sum of members) (L4 lesson).
  3. band (optional, manifest "band_levels": K > 1): a thin, deep dependency chain of cheap modules (each below
     band_small_s, default small_s) pays one module's fixed cost (import loading) per level. Banding groups the cheap modules of K
     consecutive module levels, splits each band into its connected components (modules of one unit group only),
     and makes each component one module, so a chain pays the fixed cost once per K levels. A component is CONVEX (no path leaves it and comes
     back), checked explicitly, so no cycle can form; a component above max_s is cut into consecutive-level
     slices that fit. Band modules are costed additively (one fixed part plus the members' variable parts:
     measured on Frame.Link, 0.77 s load per module plus 1.5 ms per theorem). Banding is kept only if the plan's
     critical path (median) does not grow.

    pack.py MANIFEST.json [--out-dir DIR] [--plan PLAN.json] [--tree ROOT ...]

Manifest (JSON):
  {"family": "G.ok",                        calibrated cost family (costmodel.py calibrate-family)
   "prefix": "IsaWitness.ModelIface.G.Ok",  module names are prefix + ".M0000" ...
   "header": "module\\n",                    text placed before the imports of every module (optional)
   "preamble": "",                          text placed after the imports (optional; e.g. open/namespace)
   "max_s": 30, "small_s": 5, "cores": 20,  optional
   "band_levels": 6,                        optional: band cheap modules of K consecutive levels (step 3; default off)
   "band_small_s": 10,                      optional: "cheap" for banding means upper below this (default small_s)
   "ready": {"ArmModelIface.F": 45.0},      optional: predicted finish time of external imports (place.py gives it)
   "units": [{"id": "f1", "text": "theorem ...", "imports": ["ArmModelIface.F"], "deps": ["f0"],
              "group": "depth3", "extra": {"nodes": 812}, "hint_s": 0.4}]}
  deps: unit ids this unit needs; imports: external modules. group: units of one group are kept adjacent.
  hint_s: a measured marginal cost (seconds) for the unit; replaces the text model's variable part.
--tree: source roots of the tree the external imports live in, to size import closures (else: direct count).
"""
import argparse, collections, json, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import costmodel as cm
from graph import Graph


class Packer:
    def __init__(self, manifest, reg, base=None):
        self.m, self.reg = manifest, reg
        self.family = manifest.get("family")
        self.max_s = float(manifest.get("max_s", 30))
        self.small_s = float(manifest.get("small_s", 5))
        self.cores = int(manifest.get("cores", 20))
        self.band_levels = int(manifest.get("band_levels", 0))
        self.band_small_s = float(manifest.get("band_small_s", self.small_s))
        self.ready = manifest.get("ready", {})
        self.units = {u["id"]: u for u in manifest["units"]}
        if len(self.units) != len(manifest["units"]):
            raise SystemExit("pack: duplicate unit id")
        for u in self.units.values():
            for d in u.get("deps", []):
                if d not in self.units:
                    raise SystemExit(f"pack: unit {u['id']} depends on unknown unit {d}")
        self.base = base
        self.ext_closure = {}
        if base:
            bits, idx = base.closure_bits()
            names = list(base.deps)
            self._bits, self._idx = bits, idx
        self.uf = {}
        for uid, u in self.units.items():
            f = cm.features(u["text"], 0, None, u.get("extra"))
            f["imports"] = 0.0
            f["x:unit"] = 1.0                  # per-unit intercept (used by unit-calibrated families only)
            self.uf[uid] = f
        self.est = self.reg.estimate
        self.q = (self.reg.model(self.family).q_upper if self.reg.model(self.family) else self.reg.cold_q)
        self.calibrated = self.reg.model(self.family) is not None

    # ---- costs ----------------------------------------------------------------------------------------------
    def ext_set(self, imps):
        """External closure of a set of external imports, as a set of module names."""
        out = set()
        for i in imps:
            out.add(i)
            if self.base and i in self._idx:
                b = self._bits[i]
                out |= self._names_of(b)
        return out

    def _names_of(self, b):
        key = b
        if key not in self.ext_closure:
            names = list(self.base.deps)
            self.ext_closure[key] = {names[i] for i in range(b.bit_length()) if b >> i & 1}
        return self.ext_closure[key]

    def unit_var(self, uid):
        u = self.units[uid]
        f = self.uf[uid]
        if "hint_s" in u:
            return float(u["hint_s"])
        e = self.est(f, self.family).median
        return max(0.0, e - self.reg.fixed(f, self.family))

    def module_cost(self, uids, closure, imports_n):
        """(median, upper) of one module holding these units."""
        f = cm.add([self.uf[u] for u in uids if "hint_s" not in self.units[u]], closure)
        f["imports"] = float(imports_n)
        hint = sum(float(self.units[u]["hint_s"]) for u in uids if "hint_s" in self.units[u])
        e = self.est(f, self.family)
        med = e.median + hint
        return med, med * self.q

    # ---- planning -------------------------------------------------------------------------------------------
    def levels(self):
        lvl, order, state = {}, [], {}
        for root in self.units:
            stack = [(root, iter(self.units[root].get("deps", [])))]
            while stack:
                u, it = stack[-1]
                if u in lvl:
                    stack.pop(); continue
                state[u] = 1
                for d in it:
                    if d not in lvl:
                        if state.get(d) == 1:
                            raise SystemExit(f"pack: unit dependency cycle at {d}")
                        stack.append((d, iter(self.units[d].get("deps", [])))); break
                else:
                    lvl[u] = 1 + max((lvl[d] for d in self.units[u].get("deps", [])), default=-1)
                    order.append(u); stack.pop()
        return lvl

    def unit_slack(self, lvl):
        """Unit-level schedule (unit upper cost + one module fixed cost each; external ready times included):
        returns the set of critical units (slack <= max(1 s, 2% of the unit critical path))."""
        fixed_up = self.reg.fixed({"closure": 0.0, "imports": 1.0}, self.family) * self.q
        cost = {u: self.unit_var(u) * self.q + fixed_up for u in self.units}
        order = sorted(self.units, key=lambda u: lvl[u])
        ef = {}
        for u in order:
            un = self.units[u]
            st = max([ef[d] for d in un.get("deps", [])] + [float(self.ready.get(i, 0.0)) for i in un.get("imports", [])] + [0.0])
            ef[u] = st + cost[u]
        cp = max(ef.values(), default=0.0)
        users = collections.defaultdict(list)
        for u in order:
            for d in self.units[u].get("deps", []):
                users[d].append(u)
        lf = {}
        for u in reversed(order):
            lf[u] = min([lf[w] - cost[w] for w in users[u]] + [cp])
        tol = max(1.0, 0.02 * cp)
        return {u for u in self.units if lf[u] - ef[u] <= tol}

    def split(self):
        lvl = self.levels()
        self.critical_units = crit = set(self.unit_slack(lvl))
        by = collections.defaultdict(list)
        for u, l in lvl.items():
            by[l].append(u)
        mods, home = [], {}
        for l in sorted(by):
            # unlimited-core slack marks every unit of a wide level critical; isolation is for narrow levels only
            if sum(u in crit for u in by[l]) > self.cores:
                crit -= set(by[l])
            # spread a wide level over up to `cores` modules: target = level work / cores, within [2 small_s, max_s]
            work = sum(self.unit_var(u) for u in by[l]) * self.q
            target = min(self.max_s, max(2 * self.small_s, work / self.cores))
            def key(u):
                un = self.units[u]
                return (u in crit, str(un.get("group", "")), tuple(sorted({home[d] for d in un.get("deps", [])})),
                        tuple(sorted(un.get("imports", []))), u)
            cur = None
            for u in sorted(by[l], key=key):
                # a critical unit gets a module of its own: nothing else is ever placed on the critical path
                if cur is not None and u not in crit and not cur["critical"]:
                    trial = self.make(cur["units"] + [u])
                    if trial["upper"] <= target:
                        cur.update(trial)
                        home[u] = cur["id"]
                        continue
                one = self.make([u])
                if one["upper"] > self.max_s:
                    raise SystemExit(f"pack: unit {u} alone is predicted {one['upper']:.1f} s (upper) > {self.max_s:.0f} s; "
                                     f"split it in the generator")
                cur = dict(one, id=len(mods), level=l, critical=u in crit)
                mods.append(cur)
                home[u] = cur["id"]
        self.home = home
        return mods

    def make(self, uids):
        """Module record for a unit list: imports (external), deps (internal module ids filled later), cost."""
        ext = sorted({i for u in uids for i in self.units[u].get("imports", [])})
        internal_units = {d for u in uids for d in self.units[u].get("deps", [])} - set(uids)
        # closure: external closure plus internal dependency modules and their closures (approximated here by the
        # internal units' own external imports; the exact count is recomputed in finish())
        ext_all = set(ext) | {i for d in internal_units for i in self.units[d].get("imports", [])}
        closure = len(self.ext_set(ext_all)) + len(internal_units)
        med, up = self.module_cost(uids, closure, len(ext) + len(internal_units))
        return {"units": list(uids), "imports": ext, "median": med, "upper": up}

    def graph(self, mods):
        """Module-level deps (by id) from unit deps, given self.home."""
        deps = {}
        for m in mods:
            deps[m["id"]] = sorted({self.home[d] for u in m["units"] for d in self.units[u].get("deps", [])} - {m["id"]})
        return deps

    def schedule(self, mods, deps, cost="upper"):
        """Earliest finish per module (ready times of external imports included) and the plan's critical path."""
        byid = {m["id"]: m for m in mods}
        ef, order, seen = {}, [], set()
        def visit(r):
            stack = [(r, iter(deps[r]))]
            while stack:
                n, it = stack[-1]
                if n in seen:
                    stack.pop(); continue
                for d in it:
                    if d not in seen:
                        stack.append((d, iter(deps[d]))); break
                else:
                    seen.add(n); order.append(n); stack.pop()
        for m in mods:
            visit(m["id"])
        for n in order:
            m = byid[n]
            start = max([ef[d] for d in deps[n]] + [float(self.ready.get(i, 0.0)) for i in m["imports"]] + [0.0])
            ef[n] = start + m[cost]
        return ef, max(ef.values(), default=0.0), order

    def merge(self, mods):
        deps = self.graph(mods)
        ef, cp0, order = self.schedule(mods, deps)
        # latest finish (backward pass) -> slack; critical modules are never merged
        users = collections.defaultdict(list)
        for n, ds in deps.items():
            for d in ds:
                users[d].append(n)
        byid = {m["id"]: m for m in mods}
        lf = {}
        for n in reversed(order):
            lf[n] = min([lf[u] - byid[u]["upper"] for u in users[n]] + [cp0])
        anc, idx = {}, {m["id"]: i for i, m in enumerate(mods)}
        for n in order:
            b = 0
            for d in deps[n]:
                b |= anc[d] | (1 << idx[d])
            anc[n] = b
        desc = {n: 0 for n in order}
        for n in reversed(order):
            for d in deps[n]:
                desc[d] |= desc[n] | (1 << idx[n])
        small = sorted((m for m in mods if m["upper"] < self.small_s and not m.get("critical")
                        and lf[m["id"]] - ef[m["id"]] > 1e-6),
                       key=lambda m: (ef[m["id"]], m["id"]))
        bins, merges, tried = [], 0, 0
        for m in small:
            n = m["id"]
            placed = False
            for b in bins[-12:]:
                if (b["anc"] | b["desc"]) >> idx[n] & 1 or (anc[n] | desc[n]) & b["bits"]:
                    continue                               # not closed: a path joins m and the set
                members = b["members"] + [n]
                cand = self.make([u for k in members for u in byid[k]["units"]])
                pk = self.reg.pack([self.mod_features(self.orig[k]) for k in members], self.closure_of(cand), self.family)
                med = max(cand["median"], pk.median)
                up = max(cand["upper"], pk.upper)
                if up > self.max_s:
                    continue
                tried += 1
                trial = self.apply(mods, members, med, up)
                _, cp1, _ = self.schedule(trial, self.graph_after(trial))
                if cp1 <= cp0 + 1e-6:
                    b.update(members=members, anc=b["anc"] | anc[n], desc=b["desc"] | desc[n], bits=b["bits"] | 1 << idx[n],
                             median=med, upper=up)
                    merges += 1
                    placed = True
                    mods = trial
                    break
            if not placed:
                bins.append({"members": [n], "anc": anc[n], "desc": desc[n], "bits": 1 << idx[n]})
        return mods, merges, tried, cp0

    def band(self, mods):
        """Step 3: one module per connected component of the cheap modules of K consecutive module levels.
        Returns (mods, number of band modules made, modules absorbed)."""
        K = self.band_levels
        deps = self.graph_after(mods)
        byid = {m["id"]: m for m in mods}
        order, seen = [], set()
        for r in byid:
            st = [(r, iter(deps[r]))]
            while st:
                n, it = st[-1]
                if n in seen:
                    st.pop(); continue
                for d in it:
                    if d not in seen:
                        st.append((d, iter(deps[d]))); break
                else:
                    seen.add(n); order.append(n); st.pop()
        lv = {}
        for n in order:
            lv[n] = 1 + max((lv[d] for d in deps[n]), default=-1)
        idx = {n: i for i, n in enumerate(order)}
        anc = {}
        for n in order:
            b = 0
            for d in deps[n]:
                b |= anc[d] | (1 << idx[d])
            anc[n] = b
        desc = {n: 0 for n in order}
        for n in reversed(order):
            for d in deps[n]:
                desc[d] |= desc[n] | (1 << idx[n])
        cheap = {n for n in byid if byid[n]["upper"] < self.band_small_s}
        par = {n: n for n in cheap}
        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]; x = par[x]
            return x
        grp = {n: frozenset(str(self.units[u].get("group", "")) for u in byid[n]["units"]) for n in cheap}
        for n in cheap:
            for d in deps[n]:
                if d in cheap and lv[d] // K == lv[n] // K and grp[d] == grp[n]:
                    par[find(d)] = find(n)
        comps = collections.defaultdict(list)
        for n in cheap:
            comps[find(n)].append(n)
        groups = []
        for members in comps.values():
            if len(members) < 2:
                continue
            members.sort(key=lambda n: (lv[n], n))
            bits = 0
            for n in members:
                bits |= 1 << idx[n]
            # convex: no outside module has an ancestor and a descendant in the component
            if any(anc[x] & bits and desc[x] & bits for x in byid if not bits >> idx[x] & 1):
                continue
            # cut into consecutive-level slices that fit max_s (a level slice of a convex component is convex)
            cur = []
            for n in members:
                trial = cur + [n]
                if len(cur) and self.make([u for k in trial for u in byid[k]["units"]])["upper"] > self.max_s:
                    groups.append(cur); cur = [n]
                else:
                    cur = trial
            groups.append(cur)
        groups = [g for g in groups if len(g) > 1]
        if not groups:
            return mods, 0, 0
        gone = {n for g in groups for n in g}
        out = [m for m in mods if m["id"] not in gone]
        for g in groups:
            units = [u for k in g for u in byid[k]["units"]]
            c = self.make(units)
            out.append({"id": min(g), "from": [f for k in g for f in byid[k].get("from", [k])], "units": units,
                        "imports": c["imports"], "median": c["median"], "upper": c["upper"],
                        "level": min(byid[k]["level"] for k in g), "band": True})
        _, cp_before, _ = self.schedule(mods, deps, "median")
        _, cp_after, _ = self.schedule(out, self.graph_after(out), "median")
        if cp_after > cp_before + 1e-6:
            return mods, 0, 0
        return out, len(groups), len(gone)

    def mod_features(self, m):
        return cm.add([self.uf[u] for u in m["units"]], self.closure_of(m))

    def closure_of(self, m):
        ext = set(m["imports"]) | {i for u in m["units"] for d in self.units[u].get("deps", []) for i in self.units[d].get("imports", [])}
        return len(self.ext_set(ext))

    def apply(self, mods, members, med, up):
        """Mods with `members` (ids into self.orig) replaced by one merged module (id = smallest member)."""
        keep = [m for m in mods if not (set(m.get("from", [m["id"]])) & set(members))]
        units = [u for k in members for u in self.orig[k]["units"]]
        ext = sorted({i for k in members for i in self.orig[k]["imports"]})
        new = {"id": min(members), "from": list(members), "units": units, "imports": ext, "median": med, "upper": up,
               "level": min(self.orig[k]["level"] for k in members)}
        return keep + [new]

    def graph_after(self, mods):
        home = {u: m["id"] for m in mods for u in m["units"]}
        return {m["id"]: sorted({home[d] for u in m["units"] for d in self.units[u].get("deps", [])} - {m["id"]}) for m in mods}

    def run(self):
        mods = self.split()
        self.orig = {m["id"]: m for m in mods}
        n_split = len(mods)
        merged, merges, tried, cp0 = self.merge(mods)
        bands = absorbed = 0
        if self.band_levels > 1:
            merged, bands, absorbed = self.band(merged)
        merged.sort(key=lambda m: (m["level"], m["id"]))
        prefix = self.m["prefix"]
        width = max(4, len(str(len(merged))))
        name = {m["id"]: f"{prefix}.M{i:0{width}d}" for i, m in enumerate(merged)}
        deps = self.graph_after(merged)
        ef, cp1, _ = self.schedule(merged, deps)
        efm, cpm, _ = self.schedule(merged, deps, "median")
        out = []
        for m in merged:
            out.append({"name": name[m["id"]], "units": m["units"], "imports": sorted(set(m["imports"]) | {name[d] for d in deps[m["id"]]}),
                        "median_s": round(m["median"], 2), "upper_s": round(m["upper"], 2),
                        "finish_upper_s": round(ef[m["id"]], 1), "merged_from": len(m.get("from", [m["id"]])),
                        "critical_unit": bool(m.get("critical"))})
        summary = {"family": self.family, "calibrated": self.calibrated, "units": len(self.units),
                   "critical units (own module)": len(self.critical_units),
                   "modules after split": n_split, "modules": len(out), "merges": merges, "merge trials": tried,
                   "band modules (modules absorbed)": [bands, absorbed],
                   "total median s": round(sum(m["median"] for m in merged), 1),
                   "total upper s": round(sum(m["upper"] for m in merged), 1),
                   "max module upper s": round(max(m["upper"] for m in merged), 1),
                   "plan critical path upper s (before merge, after)": [round(cp0, 1), round(cp1, 1)],
                   "plan critical path median s": round(cpm, 1), "max_s": self.max_s, "small_s": self.small_s}
        if not self.calibrated:
            summary["WARNING"] = (f"family {self.family!r} is not calibrated: costs use the cold-start bound "
                                  f"(x{self.reg.cold_q:.2f}); run costmodel.py calibrate-family on a probe build first")
        return {"summary": summary, "modules": out}

    def emit(self, plan, out_dir):
        hdr, pre = self.m.get("header", "module\n"), self.m.get("preamble", "")
        out = Path(out_dir)
        for m in plan["modules"]:
            p = out / (m["name"].replace(".", "/") + ".lean")
            p.parent.mkdir(parents=True, exist_ok=True)
            body = hdr + "".join(f"public import {i}\n" for i in m["imports"]) + pre
            body += "\n".join(self.units[u]["text"].rstrip("\n") + "\n" for u in m["units"])
            p.write_text(body)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("manifest"); ap.add_argument("--out-dir"); ap.add_argument("--plan")
    ap.add_argument("--tree", nargs="*", default=[]); ap.add_argument("--coef", default=str(cm.COEF))
    a = ap.parse_args()
    man = json.loads(Path(a.manifest).read_text())
    base = Graph.scan(a.tree) if a.tree else None
    pk = Packer(man, cm.load(a.coef), base)
    plan = pk.run()
    if a.plan:
        Path(a.plan).write_text(json.dumps(plan, indent=1) + "\n")
    if a.out_dir:
        pk.emit(plan, a.out_dir)
    print(json.dumps(plan["summary"], indent=1))


if __name__ == "__main__":
    main()
