#!/usr/bin/env python3
"""D725 probe/build runner for the Step port: compile ported Step modules with plain `lean` in topological waves over
several cores (one module per core, ulimit -t, LEAN_NUM_THREADS=1), oleans into OUT, one log per module, then
classify the errors by cause. Tooling, not a gate (the land's lake build is the check).

  probe.py --repo R --out OUT --lean-path LP [--cores 10,11,..] [--mods FILE | --probe N] [--cpu 50]
  probe.py --classify OUT          (re-classify existing logs)
"""
import argparse, os, re, subprocess, sys, time, collections, queue, concurrent.futures as cf
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_step_port as G

STEP = "IsaWitness.ModelIface.Step."
LEAN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean")
CLASSES = [   # (class, regex over one error message); first match wins
    ("unknown-module", r"unknown module prefix|object file .* does not exist|unknown package"),
    ("unknown-namespace", r"unknown namespace"),
    ("unknown-identifier", r"unknown (identifier|constant)"),
    ("missing-instance", r"failed to synthesize"),
    ("private-access", r"private declaration|is private"),
    ("unexposed-unfold", r"failed to unfold|cannot unfold|irreducible|not exposed|unknown declaration"),
    ("simp-failed", r"simp made no progress|simp failed"),
    ("timeout", r"deterministic timeout|maximum recursion|heartbeats"),
    ("type-mismatch", r"type mismatch|application type mismatch"),
    ("unsolved-goals", r"unsolved goals"),
    ("parse", r"unexpected token|expected"),
    ("killed", r"^KILLED"),
]

def step_files(repo):
    root = os.path.join(repo, "IsaWitness/ModelIface/Step")
    out = {}
    for d, _, fs in os.walk(root):
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(d, f)
                out[os.path.relpath(p, repo)[:-5].replace(os.sep, ".")] = p
    return out

def imports(path):
    r, depth = [], 0
    for l in open(path):
        in_c = depth > 0 or l.lstrip().startswith(("/-", "--"))
        depth += l.count("/-") - l.count("-/")
        if in_c or not l.strip() or l.strip() == "module": continue
        m = G.IMPORT.match(l.rstrip("\n"))
        if not m: break
        r.append(m.group(4))
    return r

def waves(files, want):
    deps = {m: [i for i in imports(files[m]) if i in files] for m in files}
    need, st = set(), list(want)
    while st:
        m = st.pop()
        if m in need: continue
        need.add(m); st += deps[m]
    level = {}
    def lv(m, seen=()):
        if m in level: return level[m]
        if m in seen: raise SystemExit(f"import cycle at {m}")
        level[m] = 1 + max((lv(d, seen + (m,)) for d in deps[m]), default=-1)
        return level[m]
    for m in need: lv(m)
    w = collections.defaultdict(list)
    for m in need: w[level[m]].append(m)
    return [sorted(w[k]) for k in sorted(w)]

def classify(out):
    cls, per = collections.Counter(), collections.defaultdict(list)
    for f in sorted(os.listdir(os.path.join(out, "logs"))):
        txt = open(os.path.join(out, "logs", f)).read()
        msgs = re.split(r"\n(?=\S+\.lean:\d+:\d+: )", txt)
        seen = set()
        for msg in msgs:
            if ": error" not in msg and not msg.startswith("KILLED"): continue
            c = next((k for k, rx in CLASSES if re.search(rx, msg, re.M)), "other")
            if c in seen: continue
            seen.add(c); cls[c] += 1
            first = re.sub(r"\s+", " ", msg.split(": error", 1)[-1])[:160]
            per[c].append((f[:-4], first))
    with open(os.path.join(out, "classes.tsv"), "w") as o:
        for c, items in per.items():
            for m, e in items: o.write(f"{c}\t{m}\t{e}\n")
    for c, n in cls.most_common(): print(f"{n:5d} modules  {c}")
    return per

DECL = re.compile(r"^(@\[[^\]]*\]\s*)*((private|protected|noncomputable|nonrec|public|partial)\s+)*(theorem|lemma)\b")
OPEN, CLOSE = "([{⟨", ")]}⟩"


def stub_text(src):
    """Scratch stub (never committed): every top-level theorem's proof becomes sorry."""
    lines = src.split("\n"); out = []; i = 0
    while i < len(lines):
        if not DECL.match(lines[i]):
            out.append(lines[i]); i += 1; continue
        j = i + 1
        while j < len(lines) and not (lines[j][:1].strip() and not lines[j].startswith(("|", ")", "]"))):
            j += 1
        blk = "\n".join(lines[i:j]); d = 0; cut = None; k = 0
        while k < len(blk):
            c = blk[k]
            if blk.startswith("--", k): k = blk.find("\n", k); k = len(blk) if k < 0 else k; continue
            if c in OPEN: d += 1
            elif c in CLOSE: d -= 1
            elif d == 0 and blk.startswith(":=", k): cut = k; break
            elif d == 0 and blk.startswith("\n  |", k): cut = k; break
            k += 1
        out.extend((blk[:cut].rstrip() + " := sorry").split("\n") if cut is not None else lines[i:j])
        out.append(""); i = j
    return "\n".join(out)


ANY_DECL = re.compile(r"^(@\[[^\]]*\]\s*)*((private|protected|noncomputable|nonrec|public|partial|unsafe)\s+)*"
                      r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|example|opaque|axiom|macro|syntax|"
                      r"elab|macro_rules|elab_rules|attribute|deriving|notation|infix\w*|prefix|postfix)\b")


def drop_failing(src, log):
    """Deeper stub: blank every top-level block (decl + its doc/attrs) that has an error, keeping line numbers."""
    bad = {int(x) for x in re.findall(r"\.lean:(\d+):\d+: error", log)}
    missing = set(re.findall(r"object file '[^']*' of module (\S+) does not exist", log))
    lines = src.split("\n")
    for i, l in enumerate(lines):                       # imports of modules not built (held elsewhere): drop
        m = re.match(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", l)
        if m and m.group(1) in missing: lines[i] = ""
    for ns in set(re.findall(r"unknown namespace `([^`]+)`", log)):   # open lines: drop unknown namespaces
        for i, l in enumerate(lines):
            if l.startswith("open ") and ns in l.split()[1:]:
                lines[i] = ""                            # the whole open line (it may carry `(names)` / `in`)
    if "unexpected token 'import'" in log:              # imports after a non-import line: hoist them
        imps = [l for l in lines if re.match(r"^(public\s+)?(meta\s+)?import\s", l)]
        rest = [l for l in lines if not re.match(r"^(public\s+)?(meta\s+)?import\s", l)]
        k = next((i for i, l in enumerate(rest) if l.strip() == "module"), -1)
        lines = rest[:k + 1] + imps + [""] * (len(lines) - len(rest) - len(imps)) + rest[k + 1:]
    for nm in set(re.findall(r"type of theorem `([^`]+)` is not a proposition", log)):   # data-valued theorem
        short = nm.split(".")[-1]
        lines = [re.sub(r"\btheorem\s+" + re.escape(short) + r"\b", "def " + short, l) for l in lines]
        bad -= {n for n in bad}  if False else bad
    starts = [i for i, l in enumerate(lines) if ANY_DECL.match(l)] + [len(lines)]
    for a, b in zip(starts, starts[1:]):
        if any(a < n <= b for n in bad):
            k = a - 1                                    # the attached doc comment / attributes go too
            while k >= 0 and lines[k].startswith("@["): lines[k] = ""; k -= 1
            if k >= 0 and lines[k].rstrip().endswith("-/"):
                j = k
                while j >= 0 and "/-" not in lines[j]: j -= 1
                if j >= 0 and lines[j].lstrip().startswith("/--"):
                    for q in range(j, k + 1): lines[q] = ""
            for i in range(a, b):
                if lines[i][:1].strip() and not ANY_DECL.match(lines[i]) and i > a: break   # stop at next col-0 cmd
                lines[i] = ""
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=".")
    ap.add_argument("--out")
    ap.add_argument("--lean-path")
    ap.add_argument("--cores", default="10")
    ap.add_argument("--mods")
    ap.add_argument("--probe", type=int)
    ap.add_argument("--cpu", type=int, default=55)
    ap.add_argument("--classify")
    ap.add_argument("--stub", action="store_true", help="on failure, build a sorry stub so dependents still build")
    ap.add_argument("--extra", default="", help="comma-separated extra module files (not on the landed tree) to build first")
    ap.add_argument("--exclude", help="regex: modules never built (counted failed), e.g. a cone over the CPU cap")
    a = ap.parse_args()
    if a.classify: classify(a.classify); return
    files = step_files(a.repo)
    for x in filter(None, a.extra.split(",")):
        files[x[:-5].replace("/", ".")] = x
    want = [l.strip() for l in open(a.mods)] if a.mods else sorted(files)
    want = [m for m in want if m in files]
    ws = waves(files, want)
    if a.probe:                                   # topo-first modules, round-robin over the top-level areas
        flat = [m for w in ws for m in w]
        by = collections.defaultdict(list)
        for m in flat: by[m[len(STEP):].split(".")[0]].append(m)
        pick, k = [], 0
        while len(pick) < a.probe and any(by.values()):
            for area in sorted(by):
                if by[area] and len(pick) < a.probe: pick.append(by[area].pop(0))
        ws = waves(files, pick)
    cores = a.cores.split(",")
    os.makedirs(os.path.join(a.out, "logs"), exist_ok=True)
    # Lean resolves the IsaWitness package from the first search-path entry that has an IsaWitness/ directory, so
    # OUT is a symlink farm of every entry's IsaWitness tree (first wins) and Step oleans are written into it
    farm = [d for d in a.lean_path.split(":") if os.path.isdir(os.path.join(d, "IsaWitness"))]
    if not os.path.exists(os.path.join(a.out, "IsaWitness")):
        for d in farm:
            subprocess.run(["cp", "-rsn", os.path.join(os.path.abspath(d), "IsaWitness"), a.out], check=True)
        subprocess.run(["find", os.path.join(a.out, "IsaWitness"), "-type", "d", "-exec", "chmod", "u+w", "{}", "+"],
                       check=True)
    rest = ":".join(d for d in a.lean_path.split(":") if d not in farm)
    env = dict(os.environ, LEAN_PATH=f"{os.path.abspath(a.out)}:{rest}", LEAN_NUM_THREADS="1")
    status = {}; stubbed = set()
    free = queue.Queue()
    for c in cores: free.put(c)
    def run(m):
        core = free.get()
        try: return run1(m, core)
        finally: free.put(core)
    def run1(m, core):
        rel = m.replace(".", "/")
        ol = os.path.join(a.out, rel + ".olean"); os.makedirs(os.path.dirname(ol), exist_ok=True)
        for ext in (".olean", ".ilean", ".olean.private", ".olean.server", ".ir"):
            if os.path.islink(ol[:-6] + ext): os.unlink(ol[:-6] + ext)
        cmd = (f"ulimit -t {a.cpu}; exec taskset -c {core} {LEAN} --root={os.path.abspath(a.repo)} -o {ol} "
               f"-i {ol[:-6]}.ilean {files[m]}")
        t = time.time()
        r = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True, env=env, cwd=a.repo)
        dt = time.time() - t
        log = r.stdout + r.stderr + (f"\nKILLED rc={r.returncode}\n" if r.returncode < 0 or r.returncode > 128 else "")
        open(os.path.join(a.out, "logs", m + ".log"), "w").write(log)
        rc = r.returncode
        if rc != 0 and a.stub:
            sp = os.path.join(a.out, "stubsrc", rel + ".lean"); os.makedirs(os.path.dirname(sp), exist_ok=True)
            open(sp, "w").write(stub_text(open(os.path.join(a.repo, files[m])).read()))
            scmd = cmd.replace(f" {files[m]}", f" {sp}").replace(f"--root={os.path.abspath(a.repo)}",
                                                                f"--root={os.path.abspath(os.path.join(a.out, 'stubsrc'))}")
            r2 = subprocess.run(["bash", "-c", scmd], capture_output=True, text=True, env=env, cwd=a.repo)
            for _ in range(4):
                if r2.returncode == 0: break
                if r2.returncode < 0 or r2.returncode > 128:    # killed even as a stub: defs/instances -> sorry too
                    cur = open(sp).read()                         # read before truncating
                    open(sp, "w").write(re.sub(r"(?m)^((?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public)\s+)*"
                                               r"(?:def|abbrev|instance)\b[^\n]*?):=.*?(?=^\S|\Z)", r"\1:= sorry\n\n",
                                               cur, flags=re.S))
                    r2 = subprocess.run(["bash", "-c", scmd], capture_output=True, text=True, env=env, cwd=a.repo)
                    continue
                if "error" not in r2.stdout + r2.stderr: break
                deeper = drop_failing(open(sp).read(), r2.stdout + r2.stderr)   # read before truncating
                open(sp, "w").write(deeper)
                r2 = subprocess.run(["bash", "-c", scmd], capture_output=True, text=True, env=env, cwd=a.repo)
            open(os.path.join(a.out, "logs", m + ".stub.log"), "w").write(r2.stdout + r2.stderr)
            with open(os.path.join(a.out, "stubs.tsv"), "a") as f: f.write(f"{m}\t{rc}\t{r2.returncode}\n")
            if r2.returncode == 0: stubbed.add(m)
        return m, rc, dt
    t0 = time.time(); need = [m for w in ws for m in w]; n = len(need); needs = set(need)
    deps = {m: [d for d in imports(files[m]) if d in needs] for m in need}
    users = collections.defaultdict(list)
    for m in need:
        for d in deps[m]: users[d].append(m)
    def good(d): return status.get(d) == 0 or d in stubbed
    # dependency-driven: a module starts as soon as its own Step deps are done (no wave barrier)
    with cf.ThreadPoolExecutor(len(cores)) as ex, open(os.path.join(a.out, "times.tsv"), "a") as tf:
        running = {}
        def submit(m):
            if a.exclude and re.search(a.exclude, m) or not all(good(d) for d in deps[m]):
                skip(m); return
            running[ex.submit(run, m)] = m
        def skip(m):
            if m in status: return
            status[m] = -1
            open(os.path.join(a.out, "logs", m + ".log"), "w").write("SKIPPED: a Step dependency failed\n")
            for u in users[m]: maybe(u)
        def maybe(u):
            if u not in status and u not in running.values() and all(d in status for d in deps[u]): submit(u)
        for m in need:
            if not deps[m]: submit(m)
        done_n = 0
        while running:
            fin, _ = cf.wait(list(running), return_when=cf.FIRST_COMPLETED)
            for f in fin:
                m = running.pop(f); _, rc, dt = f.result(); status[m] = rc
                tf.write(f"{m}\t{rc}\t{dt:.2f}\n"); tf.flush(); done_n += 1
                for u in users[m]: maybe(u)
            if done_n % 50 == 0:
                print(f"{done_n} built, {sum(1 for v in status.values() if v == 0)} ok, {time.time() - t0:.0f}s",
                      file=sys.stderr, flush=True)
        for m in need:
            if m not in status: skip(m)
    ok = sum(1 for v in status.values() if v == 0)
    print(f"{ok}/{n} ok, {sum(1 for v in status.values() if v == -1)} skipped, wall {time.time() - t0:.0f}s", file=sys.stderr)
    classify(a.out)

if __name__ == "__main__":
    main()
