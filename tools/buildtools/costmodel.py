#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Per-module build-cost model for the ArmCert rewrite generators (buildtools; surge-stageb, 2026-12-13).

Predicts a module's Lake build seconds from its text and import closure before it is built. Standard library only.

    import costmodel as cm
    reg = cm.load()                                   # costmodel.json beside this file
    f = cm.features(text, closure=1200, model_sizes=cm.model_sizes(tree))   # model_sizes optional
    est = reg.estimate(f, family="G.ok")              # Estimate(median, upper, calibrated)

Model form, additive so that a module's cost is a sum over its parts:
    seconds = fixed(closure, imports) + sum_k c_k * count_k        (every c_k >= 0)
fitted to minimise sum_i (pred_i - t_i)^2 / t_i over measured Lake times (Poisson-like weighting: neither the
many sub-second modules nor the few huge ones dominate).

FAMILIES. Measured on the old tree (calibration.md): one global model predicts a module of an unseen generator only
to within about 2.8x (median), because per-theorem cost varies about 100x between generators. Calibrated on 5
measured modules of the same generator it is within about 1.45x (median; 70% within 2x). So every generator registers
a family and calibrates it from its probe build (`costmodel.py calibrate-family`) before its output may be packed;
an uncalibrated family gets the global model with the cold-start upper bound, which is wide on purpose.

`upper` is the planning number: median x the family's q90 ratio (actual / predicted). The 30 s split uses it.
Times are Lake's per-module wall seconds under a parallel build, the quantity rwcheck C4/C5 record.
"""
import argparse, json, math, os, re, statistics, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
# D574 (launch-1): GB10 cores are not uniform. Budget unit = A725-seconds (the slow type; C4's 60 s rule).
CORE_TYPE = {c: ("X925" if 5 <= c <= 9 or 15 <= c <= 19 else "A725") for c in range(20)}
UNIT = "A725-s"
COEF = HERE / "costmodel.json"

BLOCK = re.compile(r"/-.*?-/", re.S)
LINE = re.compile(r"--[^\n]*")
IMPORT = re.compile(r"^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(all[ \t]+)?([A-Za-z_][A-Za-z_0-9'.«»]*)", re.M)
HEARTBEATS = re.compile(r"maxHeartbeats[ \t]+(\d+)")
WORD = re.compile(r"[A-Za-z_#][A-Za-z_0-9'!?.]*|<;>|\+kernel")
IDENT = re.compile(r"[A-Za-z_][A-Za-z_0-9']*")
BUILT = re.compile(r"Built ([A-Za-z_][A-Za-z_0-9'.]*) \(((?:\d+m\s*)?[\d.]+m?s)\)")
STD_HEAD = set("""theorem lemma def abbrev instance structure inductive class opaque axiom example macro syntax elab
macro_rules elab_rules private protected public noncomputable unsafe partial nonrec scoped local namespace end section
open set_option variable universe attribute module import meta mutual deriving initialization builtin_initialize
notation infix infixl infixr prefix postfix where termination_by decreasing_by omit include export in at""".split())

TOKENS = {
    "thm": ["theorem", "lemma"],
    "defn": ["def", "abbrev", "instance", "structure", "inductive", "opaque", "class"],
    "simp": ["simp", "simp_all", "dsimp", "simp?", "simpa", "norm_num", "simp_arith"],
    "decide": ["decide", "native_decide", "bv_decide", "Decidable.decide"],
    "kernel": ["+kernel", "kernel_thm"],
    "omega": ["omega", "grind", "aesop", "linarith"],
    "first": ["first"],
    "repeat": ["repeat", "repeat'", "iterate", "all_goals", "any_goals", "<;>"],
    "split": ["split", "cases", "rcases", "obtain", "match", "induction", "by_cases", "split_ifs"],
    "unfold": ["unfold", "delta", "unfold_let"],
    "rw": ["rw", "rewrite", "erw", "rwa"],
    "basic": ["exact", "apply", "refine", "intro", "intros", "constructor", "rfl", "show", "have", "calc",
              "subst", "contradiction", "trivial", "assumption", "funext", "ext", "congr"],
}
TOKEN_FEATURE = {t: f for f, ts in TOKENS.items() for t in ts}
FIXED_COLS = ["one", "closure_k", "imports"]
COLUMNS = FIXED_COLS + ["kchars", "lines_k", "hb", "custom", "hashcmd", "model_kchars"] + list(TOKENS)


def strip(text):
    return LINE.sub("", BLOCK.sub("", text))


def imports(text):
    """[(module, is_all)] from a module text (same rule as rwcheck's header regex)."""
    return [(d, bool(a)) for a, d in IMPORT.findall(text)]


def model_sizes(tree):
    """Generated model def name -> source chars (model/ArmFull/Fn/*.lean). Used for the model_kchars feature:
    the size of the model functions a module names, which is what symbolic-evaluation proofs pay for."""
    DEF = re.compile(r"^(?:noncomputable\s+)?def\s+([A-Za-z_][A-Za-z0-9_']*)", re.M)
    size, fn = {}, os.path.join(tree, "model/ArmFull/Fn")
    for f in sorted(os.listdir(fn)) if os.path.isdir(fn) else []:
        t = open(os.path.join(fn, f), errors="replace").read()
        ms = list(DEF.finditer(t))
        for i, m in enumerate(ms):
            size[m.group(1)] = (ms[i + 1].start() if i + 1 < len(ms) else len(t)) - m.start()
    return size


def features(text, closure=None, model_sizes=None, extra=None):
    """Raw counts of one module text (or of one generator unit: a unit's features sum into its module's).
    closure: transitive import count; defaults to the direct import count. extra: generator work features."""
    body = strip(text)
    imps = imports(body)
    f = {k: 0.0 for k in ["lines", "kchars", "imports", "closure", "hb", "custom", "hashcmd", "model_kchars"] + list(TOKENS)}
    f["lines"] = float(sum(1 for ln in body.splitlines() if ln.strip()))
    f["kchars"] = sum(1 for c in body if not c.isspace()) / 1000.0
    f["imports"] = float(len(imps))
    f["closure"] = float(closure if closure is not None else len(imps))
    hb = [int(x) for x in HEARTBEATS.findall(body)]
    f["hb"] = max([math.log10(h / 200000.0) for h in hb if h > 200000] + [0.0]) * max(1, len(hb))
    for ln in body.splitlines():
        if not ln or ln[0].isspace():
            continue
        head = ln.split(None, 1)[0]
        if head.startswith("#"):
            f["hashcmd"] += head not in ("#print", "#check", "#eval", "#guard_msgs", "#exit")
        elif head[0].isalpha() and head.rstrip(":") not in STD_HEAD:
            f["custom"] += 1                       # generator/elaborator command at column 0
    for w in WORD.findall(body):
        k = TOKEN_FEATURE.get(w)
        if k:
            f[k] += 1
    if model_sizes:
        refs = {w for w in IDENT.findall(body) if w in model_sizes}
        f["model_kchars"] = sum(model_sizes[w] for w in refs) / 1000.0
    for k, v in (extra or {}).items():
        f["x:" + k] = float(v)
    return f


def add(fs, closure=None):
    """Features of the concatenation of units (counts add; closure is the union's, given by the caller)."""
    out = {}
    for f in fs:
        for k, v in f.items():
            out[k] = out.get(k, 0.0) + v
    if closure is not None:
        out["closure"] = float(closure)
    return out


def column(f, c):
    return {"one": 1.0, "closure_k": f.get("closure", 0) / 1000.0, "lines_k": f.get("lines", 0) / 1000.0}.get(c, f.get(c, 0.0))


class Estimate(tuple):
    __slots__ = ()
    def __new__(cls, median, upper, calibrated):
        return tuple.__new__(cls, (median, upper, calibrated))
    median = property(lambda s: s[0]); upper = property(lambda s: s[1]); calibrated = property(lambda s: s[2])


class Model:
    """One coefficient set: {column: c}, plus the q90 ratio actual/predicted that turns a median into `upper`."""
    def __init__(self, coef, q_upper, n=0, note=""):
        self.coef, self.q_upper, self.n, self.note = coef, q_upper, n, note

    def predict(self, f):
        return max(0.05, sum(c * column(f, k) for k, c in self.coef.items()))

    def fixed(self, f):
        return sum(self.coef.get(k, 0) * column(f, k) for k in FIXED_COLS)

    def to_json(self):
        return {"coef": self.coef, "q_upper": self.q_upper, "n": self.n, "note": self.note}


class Registry:
    def __init__(self, d):
        self.d = d
        self.globl = Model(**d["global"])
        self.cold_q = d["cold_q_upper"]
        self.families = {k: Model(**v) for k, v in d.get("families", {}).items()}
        self.pack_rho = d.get("pack_rho", 0.93)

    def model(self, family):
        return self.families.get(family)

    def estimate(self, f, family=None):
        m = self.families.get(family)
        if m:
            p = m.predict(f)
            return Estimate(p, p * m.q_upper, True)
        p = self.globl.predict(f)
        return Estimate(p, p * self.cold_q, False)

    def fixed(self, f, family=None):
        return (self.families.get(family) or self.globl).fixed(f)

    def pack(self, member_features, closure, family=None):
        """Estimate of one module made of several former modules (or units).
        additive part: fixed(union closure) + sum of variable parts (each member's fixed part is paid once);
        floor: pack_rho x sum of the members' own estimates. The floor is Doug's L4 lesson (a pack costs 0.6-0.93x
        the sum of its members; measured: raw median 0.68, p90 0.98, 0.84 after the build-to-build control,
        calibration.md). The larger of the two is returned, so a pack is never predicted cheaper than measured."""
        whole = add(member_features, closure)
        e = self.estimate(whole, family)
        if len(member_features) <= 1:
            return e
        parts = [self.estimate(f, family) for f in member_features]
        rho = self.pack_rho
        return Estimate(max(e.median, rho * sum(p.median for p in parts)),
                        max(e.upper, rho * sum(p.upper for p in parts)), e.calibrated)

    def save(self, path=COEF):
        self.d["global"] = self.globl.to_json()
        self.d["families"] = {k: v.to_json() for k, v in self.families.items()}
        Path(path).write_text(json.dumps(self.d, indent=1, sort_keys=True) + "\n")


def load(path=COEF):
    return Registry(json.loads(Path(path).read_text()))


def gram(rows, ys, cols, wpow=1.0):
    """Normal equations of sum_i y_i^wpow ((x_i.c - y_i)/y_i)^2. Additive over rows, so a leave-group-out fit is
    the total minus the group's."""
    n = len(cols)
    G = [[0.0] * n for _ in range(n)]
    b = [0.0] * n
    for f, y in zip(rows, ys):
        x = [column(f, c) for c in cols]
        s = y ** wpow / (y * y)
        nz = [i for i in range(n) if x[i]]
        for i in nz:
            b[i] += x[i] * s * y
            for j in nz:
                G[i][j] += x[i] * s * x[j]
    return G, b


def gsub(A, B):
    (G1, b1), (G2, b2) = A, B
    return [[x - y for x, y in zip(r1, r2)] for r1, r2 in zip(G1, G2)], [x - y for x, y in zip(b1, b2)]


def solve(Gb, cols, prior=None, lam=0.0, iters=4000):
    """Nonnegative minimiser of the quadratic (coordinate descent); prior/lam shrink toward a prior coefficient set."""
    G, b = [r[:] for r in Gb[0]], Gb[1][:]
    n = len(cols)
    pr = [prior.get(c, 0.0) for c in cols] if prior else [0.0] * n
    for i in range(n):
        reg = (lam if prior else 1e-6) * (G[i][i] + 1e-3)
        G[i][i] += reg
        b[i] += reg * pr[i]
    c = pr[:]
    for _ in range(iters):
        delta = 0.0
        for i in range(n):
            if G[i][i] <= 0:
                continue
            r = b[i] - sum(G[i][j] * c[j] for j in range(n)) + G[i][i] * c[i]
            new = max(0.0, r / G[i][i])
            delta = max(delta, abs(new - c[i]))
            c[i] = new
        if delta < 1e-10:
            break
    return dict(zip(cols, c))


def nnls(rows, ys, cols, wpow=1.0, prior=None, lam=0.0):
    return solve(gram(rows, ys, cols, wpow), cols, prior, lam)


def quantile(xs, q):
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(q * len(xs)))] if xs else float("nan")


def fit_family(reg, rows, ys, lam=0.3, q=0.9):
    """Family model from a generator's measured modules: shrink-to-global NNLS, then a median rescale; q_upper from
    leave-one-out ratios (with fewer than 10 modules: the max of q and the global cold q is NOT used; instead the
    largest leave-one-out ratio, times 1.25, so 5 shots cannot produce an optimistic bound)."""
    cols = list(reg.globl.coef) + sorted({k for f in rows for k in f if k.startswith("x:")})

    def one(rs, ts):
        c = nnls(rs, ts, cols, prior=reg.globl.coef, lam=lam)
        m = Model(c, 1.0)
        s = statistics.median(t / m.predict(f) for f, t in zip(rs, ts))
        return Model({k: v * s for k, v in c.items()}, 1.0)

    m = one(rows, ys)
    loo = []
    for i in range(len(rows)):
        mi = one(rows[:i] + rows[i + 1:], ys[:i] + ys[i + 1:]) if len(rows) > 2 else m
        loo.append(ys[i] / mi.predict(rows[i]))
    m.q_upper = max(1.0, quantile(loo, q) if len(rows) >= 10 else max(loo) * 1.25)
    m.n = len(rows)
    return m, loo


def fit_units(units, batches=None, q=0.9, batch_size=50, seed=7):
    """Family model from per-unit timings (no Lake log needed): units = [(features with x:* extras, seconds)].
    seconds = one (per-module fixed) + sum_units (x:unit + sum_k c_k x:k), fitted by NNLS on the units; `one` from
    batches = [(module seconds, [unit features])] as the median of (batch - predicted unit sum), else 1.0 s
    (burn-5: about 1 s of imports per batch module). q_upper: q90 of (sum actual / sum predicted) over random
    module-sized groups of held-out units (5 folds), because a module sums many units and the error of a sum is
    smaller than a unit's."""
    import random
    cols = ["x:unit"] + sorted({k for f, _ in units for k in f if k.startswith("x:") and k != "x:unit"})
    rows = [dict(f, **{"x:unit": 1.0}) for f, _ in units]
    ys = [t for _, t in units]
    rng = random.Random(seed)
    idx = list(range(len(rows)))
    rng.shuffle(idx)
    ratios, unit_lr = [], []
    for k in range(5):
        te = set(idx[k::5])
        c = nnls([rows[i] for i in idx if i not in te], [ys[i] for i in idx if i not in te], cols)
        m = Model(c, 1.0)
        tl = sorted(te)
        unit_lr += [math.log(m.predict(rows[i]) / ys[i]) for i in tl if ys[i] > 0]
        for _ in range(40):
            g = rng.sample(tl, min(batch_size, len(tl)))
            ratios.append(sum(ys[i] for i in g) / sum(m.predict(rows[i]) for i in g))
    med = statistics.median(ratios)               # heavy unit tail: rescale so a module-sized sum is unbiased
    c = {k: v * med for k, v in nnls(rows, ys, cols).items()}
    ratios = [r / med for r in ratios]
    m = Model(dict(c), 1.0)
    one = 1.0
    if batches:
        one = max(0.0, statistics.median(t - sum(m.predict(dict(f, **{"x:unit": 1.0})) for f in fs) for t, fs in batches))
    m.coef["one"] = one
    m.q_upper = max(1.0, quantile(ratios, q))
    if batches:                                   # whole-module check: batch time vs one + sum of unit predictions
        br = [t / m.predict(add([dict(f, **{"x:unit": 1.0}) for f in fs])) for t, fs in batches]
        m.q_upper = max(m.q_upper, quantile(br, q))   # real modules: the larger of the two q90s
        stats_b = {"batches": len(br), "batch actual/pred median": statistics.median(br), "batch q90": quantile(br, q),
                   "batch actual/pred max": max(br), "batches with actual <= upper": sum(r <= m.q_upper for r in br) / len(br)}
    else:
        stats_b = {}
    m.n = len(rows)
    ab = sorted(abs(x) for x in unit_lr)
    stats = {"units": len(rows), "unit median factor off (held out)": math.exp(statistics.median(ab)),
             "unit within 2x": sum(x <= math.log(2) for x in ab) / len(ab),
             f"group-of-{batch_size} sum ratio median before rescale": med,
             "group q90 (q_upper)": m.q_upper, "fixed per module (one)": one, **stats_b}
    return m, stats


LAND_STORE = os.path.expanduser("~/fleet/rw/land-store/times.tsv")


def land_store_times(path=LAND_STORE):
    """module -> (A725-seconds, core) from launch-1's land store (R3.3, D579): rows module, build key, A725-seconds
    (X925 times already x2.3), tag a725eq, land log, core. Later rows win."""
    out = {}
    for ln in open(path, errors="replace"):
        c = ln.rstrip("\n").split("\t")
        if len(c) >= 6 and c[3] == "a725eq":
            out[c[0]] = (float(c[2]), int(c[5]))
    return out


def lake_times(paths):
    """module -> seconds from Lake logs ('Built X (1.3s)' lines; the last occurrence wins) or module/seconds TSVs."""
    out = {}
    for p in paths:
        for ln in open(p, errors="replace"):
            cells = ln.rstrip("\n").split("\t")
            if len(cells) >= 2 and re.fullmatch(r"[\d.]+", cells[1]) and cells[0] != "module":
                out[cells[0]] = float(cells[1])          # a TSV of module, seconds (e.g. baseline module-times.tsv)
                continue
            m = BUILT.search(ln)
            if m:
                t = m.group(2)
                mins = re.match(r"(\d+)m(?!s)\s*(.*)", t)
                s = (int(mins.group(1)) * 60 + float(re.sub("[^0-9.]", "", mins.group(2)) or 0)) if mins else \
                    (float(t[:-2]) / 1000 if t.endswith("ms") else float(t[:-1]))
                out[m.group(1)] = s
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("predict", help="estimate modules: FILE.lean ... (closure = direct imports unless --closure)")
    p.add_argument("files", nargs="+"); p.add_argument("--family"); p.add_argument("--closure", type=int)
    p.add_argument("--tree", help="tree with model/ArmFull/Fn for the model_kchars feature")
    p = sub.add_parser("calibrate-family", help="fit FAMILY from built modules: their sources and the land store "
                       "(default) or Lake log(s)")
    p.add_argument("family"); p.add_argument("--src-root", required=True, help="root dir that module names map under")
    p.add_argument("--log", nargs="+", help="Lake logs / module-seconds TSVs instead of the land store")
    p.add_argument("--land-store", default=LAND_STORE)
    p.add_argument("--use-converted", action="store_true", help="land store: also use X925 times converted x2.3 "
                   "(default: A725-core rows only, which are exact)")
    p.add_argument("--prefix", required=True,
                   help="module-name prefix selecting the family's modules in the log")
    p.add_argument("--closure-from-lake", action="store_true", help="(reserved)"); p.add_argument("--tree")
    p.add_argument("--dry-run", action="store_true")
    p.add_argument("--core-type", choices=["A725", "X925", "mixed"],
                   help="cores the build ran on (D574); X925 needs --x925-factor; mixed is refused unless --allow-mixed")
    p.add_argument("--x925-factor", type=float); p.add_argument("--allow-mixed", action="store_true")
    p = sub.add_parser("calibrate-units", help="fit FAMILY from per-unit timings: TSV unit, seconds, feature...")
    p.add_argument("family"); p.add_argument("units_tsv")
    p.add_argument("--batches", help="TSV batch, seconds, comma-separated units: one module each, to fit the fixed cost")
    p.add_argument("--batch-size", type=int, default=50); p.add_argument("--dry-run", action="store_true")
    p.add_argument("--x925-factor", type=float, help="A725-s per X925-s measured for this workload; without it, "
                   "rows timed on X925 cores (5-9, 15-19) are dropped (D574)")
    a = ap.parse_args()
    reg = load()
    ms = model_sizes(a.tree) if getattr(a, "tree", None) else None
    if a.cmd == "predict":
        for fn in a.files:
            f = features(open(fn, errors="replace").read(), a.closure, ms)
            e = reg.estimate(f, a.family)
            print(f"{fn}\tmedian {e.median:.1f} s\tupper {e.upper:.1f} s\t{'calibrated' if e.calibrated else 'UNCALIBRATED family: cold bound'}")
    elif a.cmd == "calibrate-units":
        hdr, units, byname, dropped = None, [], {}, 0
        for ln in open(a.units_tsv):
            c = ln.rstrip("\n").split("\t")
            if hdr is None:
                hdr = c
                if "core" not in hdr:
                    sys.exit("calibrate-units: the units TSV needs a core column (D574: tag every timing with its core)")
                ci = hdr.index("core"); continue
            core = int(c[ci]); t = float(c[1])
            if CORE_TYPE[core] == "X925":
                if not a.x925_factor:
                    dropped += 1; continue
                t *= a.x925_factor
            f = {"x:" + h: float(v) for i, (h, v) in enumerate(zip(hdr, c)) if i >= 2 and h != "core"}
            units.append((f, t)); byname[c[0]] = f
        batches = []
        if a.batches:                         # batch, seconds, core, units
            for ln in list(open(a.batches))[1:]:
                c = ln.rstrip("\n").split("\t")
                t = float(c[1])
                if CORE_TYPE[int(c[2])] == "X925":
                    if not a.x925_factor:
                        continue
                    t *= a.x925_factor
                fs = [byname[u] for u in c[3].split(",") if u in byname]
                if fs:
                    batches.append((t, fs))
        m, st = fit_units(units, batches, batch_size=a.batch_size)
        m.note = (f"{UNIT}; per-unit timings {a.units_tsv}" + (f", fixed from {len(batches)} batches {a.batches}" if batches else "")
                  + (f"; X925 rows x{a.x925_factor}" if a.x925_factor else f"; {dropped} X925 rows dropped"))
        print(json.dumps({"family": a.family, "unit": UNIT, "X925 rows dropped": dropped, "coef": m.coef, **st}, indent=1))
        if not a.dry_run:
            reg.families[a.family] = m
            reg.save()
    elif a.cmd == "calibrate-family":
        k = 1.0
        if a.log and not a.core_type:
            sys.exit("calibrate-family: Lake logs need --core-type (D574); the land store carries the core per row")
        if not a.log:
            st = land_store_times(a.land_store)
            times = {m: t for m, (t, core) in st.items() if m.startswith(a.prefix)
                     and (CORE_TYPE[core] == "A725" or a.use_converted)}
            a.core_type = "land store" + (" incl. X925 x2.3" if a.use_converted else ", A725 rows")
        elif a.core_type == "X925":
            if not a.x925_factor:
                sys.exit("calibrate-family: an X925 build needs --x925-factor (A725-s per X925-s, measured)")
            k = a.x925_factor
        elif a.core_type == "mixed" and not a.allow_mixed:
            sys.exit("calibrate-family: unpinned builds mix A725 and X925 cores (D574); pin to A725 cores or pass "
                     "--allow-mixed (times then read low by up to 2x on the X925 share)")
        if a.log:
            times = {m: t * k for m, t in lake_times(a.log).items() if m.startswith(a.prefix)}
        rows, ys, names = [], [], []
        for m, t in sorted(times.items()):
            fn = os.path.join(a.src_root, m.replace(".", "/") + ".lean")
            if os.path.exists(fn) and t > 0:
                rows.append(features(open(fn, errors="replace").read(), None, ms)); ys.append(t); names.append(m)
        if len(rows) < 5:
            sys.exit(f"calibrate-family: {len(rows)} measured modules under {a.prefix}; need at least 5")
        m, loo = fit_family(reg, rows, ys)
        m.note = f"{UNIT} ({a.core_type}); {len(rows)} modules under {a.prefix} from {', '.join(a.log or [a.land_store])}"
        for n, y, r in zip(names, ys, loo):
            print(f"{n}\t{y:.2f} s\tloo actual/pred {r:.2f}")
        print(f"family {a.family}: n={m.n} q_upper={m.q_upper:.2f} loo median |log ratio| "
              f"{statistics.median(abs(math.log(r)) for r in loo):.3f}")
        if not a.dry_run:
            reg.families[a.family] = m
            reg.save()


if __name__ == "__main__":
    main()
