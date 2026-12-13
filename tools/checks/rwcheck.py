#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Land checks for the ArmCert rewrite (D526-D528, D542, D566). Every check enforces: exit 1 on any violation.
There is no shadow mode, no exemption file, no environment switch and no flag that skips a check.

  land    <repo> <worktree> <base>     every check on the commit checked out in <worktree>; runs `lake build`
                                       itself and records only the build times it watched (D5); what `land` calls
  static  <repo> <ref> [<base>]        the git-only checks (no build); what a pre-commit hook can run
  replay  <repo> <ref> --namespaces F --times-by-name F [--base B]   measurement on a tree that predates the rules

Checks (requirement numbers of ~/fleet/sprint/rewrite/BRIEF.md; ARCHITECTURE.md section 8):
  C1 no-import-all      no `import all` in any module; no allowImportAll in a lakefile; every module has `module`;
                        every header parses (Lean's own header parser, tools/checks/land_imports.lean)
  C2 namespace          every module is in exactly one namespace (NAMESPACES.tsv, longest prefix). An import that
                        leaves the namespace must name a foundational module, an allowed external root, an export
                        module (from Release only), or (only from the model-interface namespace) the vendored
                        model. Foundational imports only foundational or external.
  C2f frozen            a module that is foundational at base is byte-identical in the candidate; rows of
                        NAMESPACES.tsv present at base are unchanged
  C3 thin               foundational share <= 10% on each of: lines, non-whitespace characters, declarations.
                        Everything but the vendored Sail model counts, our own generated files included (D531)
  C6 line-length        no line of any module is longer than 100 characters
  C7 foundational-rfl   a foundational module holds no theorem, lemma or example whose proof is not `rfl`
                        (export modules [X] are not foundational and may hold proofs)
  C8 export             an export module (<prefix>.Export[.*]) is imported only by the Release namespace; it may
                        import its own namespace's private modules; <Release prefix>.Signed is imported by nothing
  C9 model-rule         outside the model-interface namespace, no `unfold`/`delta`/simp-family call names an
                        ArmFull constant, and no `open`/`export` names ArmFull (textual)
  C10 signed            Release's signed statements match docs/statements/ (via docs/statements/SIGNED-REFSET.tsv;
                        until l4-fidelity commits that file the check reports that it is absent)
  C11 generated         every gen/GENERATORS.tsv row with status `active` is regenerated and byte-compared; a built
                        module listed as generated must be `active`; model/ matches its two sha256 manifests;
                        a `sail-inputs/...` literal in a module outside the model occurs in the model (R6 lesson)
  C4 module-time        every module's recorded build time <= 60 A725-seconds; every module has a recorded time
                        for its current build key, recorded by `land` from its own build (D579: as measured on an
                        A725 core, else x2.3, the worst measured X925->A725 factor)
  C5 cold-budget        predicted cold build from recorded A725 times and the import DAG: critical path, total over
                        the A725-equivalent capacity, and a simulated schedule on 10 X925 (at the smallest measured
                        speedup, 1.5x) + 10 A725 cores (D579), each <= 600 s

Not modules (DATA_PATHS): `.lean` files under inputs/, model/sources/, gen/ or tools/, any lakefile.lean, and symlinks
(the model's Sail links point at vendor/lean-sail). They are generator inputs and data, never built.

Foundational is derived, never declared in a list (D531): a module is foundational if a module of another
namespace imports it, whatever it is called, or if it is named <namespace prefix>.Interface[.*]. Export modules
(<namespace prefix>.Export[.*]) are never foundational.
The rewrite lands on a branch of IsaWitness (TARGET); `ROOT` as base is valid only while that branch does not exist.
"""
import argparse, collections, hashlib, heapq, json, os, re, shutil, subprocess, sys, tempfile, time
from pathlib import Path

NAMESPACES, TARGET = "NAMESPACES.tsv", "refs/heads/rewrite"
INTERFACE, EXPORT, SIGNED, RELEASE = "Interface", "Export", "Signed", "release"
THIN_MAX, MODULE_MAX_S, COLD_MAX_S, CORES, LINE_MAX = 0.10, 60.0, 600.0, 20, 100
# D574/D575/D579: GB10 cores 0-4 and 10-14 are Cortex-A725 (slow), 5-9 and 15-19 Cortex-X925 (1.5-2.3x faster solo,
# measured on 10 modules). Budget unit = A725-seconds. land builds on all 20 cores and pins each Lean process to one
# free core as soon as it starts, so every module's core is known: a time measured on an A725 core counts as is; any
# other time (X925, or a process seen too late to attribute) is multiplied by the worst factor, so C4 never
# under-reports. C5 simulates 10 X925 + 10 A725 cores, taking the X925 speedup at its smallest measured value.
A725_PART, X925_PART, CORE_TAG = "0xd87", "0xd85", "a725eq"
X925_TO_A725_WORST, X925_SPEEDUP_MIN = 2.3, 1.5
FAST_CORES, SLOW_CORES = 10, 10
LAND_DIR = Path("/home/doug/fleet/rw/land-store")    # land-owned, outside every worktree (review #1)
TIMES, LAND_LOGS = LAND_DIR / "times.tsv", LAND_DIR / "logs"
DATA_PATHS = ("inputs/", "model/sources/", "gen/", "tools/")
DATA_NAMES = {"lakefile.lean"}
HEADER_TOOL = Path(__file__).resolve().parent / "land_imports.lean"
GENERATORS, REFSET = "gen/GENERATORS.tsv", "docs/statements/SIGNED-REFSET.tsv"
MODEL_MANIFESTS = (("model/sources/", "model/sources/SOURCE-MANIFEST.sha256"), ("", "model/CANONICAL-SOURCES.sha256"))
DECL = re.compile(r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec|scoped|local)[ \t]+)*"
                  r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque|example|macro|syntax|elab)\b", re.M)
PROOF_DECL = re.compile(r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|public|nonrec|scoped|local)[ \t]+)*"
                        r"(theorem|lemma|example)\b", re.M)
TOP = re.compile(r"^(?=\S)", re.M)                 # a top-level item starts in column 0
RFL_PROOF = re.compile(r":=\s*(?:rfl|by\s+rfl)\s*$")
UNFOLD = re.compile(r"\b(?:unfold|delta)\b([^\n;)]*)")
SIMP = re.compile(r"\b(?:simp|simp_all|dsimp|simp_rw|simp\?|simp_all\?|dsimp\?)\b(?:[^\[\n]*?)\[([^\]]*)\]")
OPEN = re.compile(r"^[ \t]*(?:open|export)\b([^\n]*)", re.M)
RW = re.compile(r"\b(?:rw|rwa|erw|rewrite|rw_mod_cast|nth_rewrite|nth_rw|simp_rw)\b(?:[^\[\n]*?)\[([^\]]*)\]")
EQN = re.compile(r"(?<![A-Za-z0-9_.'])(?:_root_\.)?ArmFull\.[A-Za-z0-9_'.]*\.(?:eq_\d+|eq_def|match_\d+|eq_unfold)\b")
MODEL_NAME = re.compile(r"(?<![A-Za-z0-9_.'])(?:_root_\.)?ArmFull(?:\.[A-Za-z_][A-Za-z0-9_'.]*)?")
SAIL_LIT = re.compile(r"sail-inputs/[A-Za-z0-9_.\-/]+")
BUILT = re.compile(r"\] Built ([A-Za-z_][A-Za-z_0-9'.]*) \(((?:\d+m\s*)?[\d.]+m?s)\)")


def git(repo, *args, stdin=None, text=True):
    out = subprocess.run(["git", "-C", str(repo), *args], check=True, stdout=subprocess.PIPE,
                         stderr=subprocess.DEVNULL, input=stdin).stdout
    return out.decode() if text else out


def show(repo, ref, path):
    try:
        return git(repo, "show", f"{ref}:{path}")
    except subprocess.CalledProcessError:
        return None


def strip_comments(text):
    """Lean source without comments (nested block comments, line comments) and string literal contents."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("-/", i):
                depth, i = depth - 1, i + 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text[i] == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'.!?")):
            j = i + 2 if i + 1 < n and text[i + 1] == "\\" else i + 1     # a char literal: skip to its closing quote
            if j < n and j + 1 < n and text[j + 1] == "'":
                out.append("' '")
                i = j + 2
            else:
                out.append(text[i])
                i += 1
        elif text[i] == "r" and re.match(r'r#*"', text[i:i + 8]) and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'.")):
            hashes = re.match(r'r(#*)"', text[i:]).group(1)
            end = text.find('"' + hashes, i + 2 + len(hashes))
            out.append('""')
            i = n if end < 0 else end + 1 + len(hashes)
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('""')
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


class Namespaces:
    """NAMESPACES.tsv: prefix, namespace, kind (code | model-interface | vendored-model | external), source root."""

    def __init__(self, text):
        self.rows, self.errors = [], []
        for line in (text or "").splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            f = line.split("\t")
            if len(f) != 4 or f[2] not in {"code", "model-interface", "vendored-model", "external"}:
                self.errors.append(f"bad {NAMESPACES} row: {line!r}")
                continue
            self.rows.append(tuple(f))
        self.rows.sort(key=lambda r: -len(r[0]))

    def row(self, module):
        for r in self.rows:
            if module == r[0] or module.startswith(r[0] + "."):
                return r
        return None

    def _named(self, module, word):
        r = self.row(module)
        return bool(r) and r[2] in {"code", "model-interface"} and (
            module == f"{r[0]}.{word}" or module.startswith(f"{r[0]}.{word}."))

    def named_interface(self, module):
        return self._named(module, INTERFACE)

    def export(self, module):
        return self._named(module, EXPORT)

    def signed(self, module):
        r = self.row(module)
        return bool(r) and r[1] == RELEASE and (module == f"{r[0]}.{SIGNED}" or module.startswith(f"{r[0]}.{SIGNED}."))


def is_data_path(path):
    return path.startswith(DATA_PATHS) or path.rsplit("/", 1)[-1] in DATA_NAMES


class Tree:
    """Sources of one commit: module -> (path, blob), headers (Lean's parser), import edges with their `all` flag."""

    def __init__(self, repo, ref, ns):
        self.repo, self.ref, self.ns = repo, ref, ns
        self.files, self.links = {}, set()
        for row in git(repo, "ls-tree", "-r", "-z", ref).split("\0"):
            if row:
                meta, path = row.split("\t", 1)
                mode, _, oid = meta.split()
                self.files[path] = oid
                if mode == "120000":
                    self.links.add(path)
        roots = sorted({r[3].strip("/") for r in ns.rows if r[2] != "external"}, key=len, reverse=True)
        self.modules, self.unmapped = {}, []
        for path, oid in self.files.items():
            if not path.endswith(".lean") or path in self.links or is_data_path(path):
                continue
            for root in roots:
                prefix = "" if root in {"", "."} else root + "/"
                if path.startswith(prefix):
                    module = path[len(prefix):-5].replace("/", ".")
                    r = ns.row(module)
                    if r and r[3].strip("/") == root:
                        self.modules[module] = (path, oid)
                        break
            else:
                self.unmapped.append(path)
        self.text = self.blobs(sorted({oid for _, oid in self.modules.values()}))
        self.imports, self.is_module, self.body, self.bad_header = {}, {}, {}, []
        self.parse_headers()

    def blobs(self, oids):
        data = git(self.repo, "cat-file", "--batch", stdin=("\n".join(oids) + "\n").encode(), text=False) if oids else b""
        out, pos = {}, 0
        for oid in oids:
            end = data.index(b"\n", pos)
            size = int(data[pos:end].split()[2])
            out[oid] = data[end + 1:end + 1 + size]
            pos = end + size + 2
        return out

    def parse_headers(self):
        """Lean's own header parser on every module (one `lean --run` process for the whole tree)."""
        if not self.modules:
            return
        with tempfile.TemporaryDirectory(prefix="rwcheck-") as tmp:
            names = {}
            for i, (module, (_, oid)) in enumerate(sorted(self.modules.items())):
                f = Path(tmp) / f"{i}.lean"
                f.write_bytes(self.text[oid])
                names[str(f)] = module
            listing = Path(tmp) / "list.txt"
            listing.write_text("\n".join(names) + "\n")
            run = subprocess.run(["lean", "--run", str(HEADER_TOOL), str(listing)], stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, text=True)
            if run.returncode != 0:
                raise SystemExit(f"rwcheck: header parser failed: {run.stderr.strip()[:400]}")
            for line in run.stdout.splitlines():
                row = json.loads(line)
                module = names[row["path"]]
                if "error" in row:
                    self.bad_header.append(module)
                    self.imports[module], self.is_module[module], self.body[module] = set(), False, b""
                    continue
                self.imports[module] = {(d, bool(a)) for d, a, _, _ in row["imports"]}
                self.is_module[module] = bool(row["module"])
                self.body[module] = self.text[self.modules[module][1]][row["end"]:]

    def kind(self, module):
        r = self.ns.row(module)
        return r[2] if r else None

    def source(self, module):
        return self.text[self.modules[module][1]].decode("utf-8", "replace")

    def foundational_set(self):
        """Named interface modules, plus every non-export module that a module of another namespace imports."""
        ns, out = self.ns, set()
        for m in self.modules:
            row = ns.row(m)
            if row[2] not in {"code", "model-interface"}:
                continue
            if ns.named_interface(m):
                out.add(m)
            for d, _ in self.imports[m]:
                drow = ns.row(d)
                if d in self.modules and drow[2] in {"code", "model-interface"} and drow[1] != row[1] and not ns.export(d):
                    out.add(d)
        return out


DATA_DECL = re.compile(r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec|scoped|local)[ \t]+)*"
                       r"(def|abbrev|instance|opaque|structure|class|inductive)\b", re.M)
META_DECL = re.compile(r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|public|scoped|local)[ \t]+)*"
                       r"(macro|macro_rules|elab|elab_rules|syntax|notation|infix|infixl|infixr|prefix|postfix)\b", re.M)


def proof_violations(body):
    """C7, in a comment-free foundational module body: a theorem/lemma/example whose proof is not `rfl`; a `by`
    proof inside a definition (review #5); a macro/elab/syntax command, which can declare uncounted constants
    (review #7)."""
    text, bad = strip_comments(body), []
    starts = [m.start() for m in TOP.finditer(text)] + [len(text)]
    for a, b in zip(starts, starts[1:]):
        item = text[a:b]
        name = item.split(None, 2)[1] if len(item.split()) > 1 else "?"
        m = PROOF_DECL.match(item)
        if m and not RFL_PROOF.search(item.rstrip()):
            bad.append(f"{name} has a proof that is not rfl")
        elif DATA_DECL.match(item) and re.search(r"\bby\b|\bdecreasing_by\b|\btermination_by\b", item):
            bad.append(f"{name}: a tactic proof inside a foundational definition")
        elif META_DECL.match(item):
            bad.append(f"{name}: macro/elab/syntax command in a foundational module")
    return bad


def model_rule_violations(body):
    """C9: model constants named by unfold/delta/simp-family calls, or opened, in a comment-free module body."""
    text, bad = strip_comments(body), []
    for regex, what in ((UNFOLD, "unfold/delta"), (SIMP, "simp"), (RW, "rw"), (OPEN, "open/export")):
        for m in regex.finditer(text):
            for name in MODEL_NAME.findall(m.group(1)):
                line = text.count("\n", 0, m.start()) + 1
                bad.append(f"{what} names {name} (body line {line})")
    for m in EQN.finditer(text):
        bad.append(f"uses model equation lemma {m.group(0)} (body line {text.count(chr(10), 0, m.start()) + 1})")
    return bad


def sha256_manifest(tree_files, blob_text, prefix, manifest):
    """Byte check of committed files against a committed sha256 manifest, from git blobs (no file system)."""
    text = blob_text.get(manifest)
    if text is None:
        return [f"{manifest} is missing"]
    bad = []
    for line in text.decode().splitlines():
        if not line.strip():
            continue
        digest, name = line.split(None, 1)
        path = prefix + name.lstrip("*")
        if path not in tree_files:
            bad.append(f"{manifest}: {path} missing")
        elif hashlib.sha256(blob_text[path]).hexdigest() != digest:
            bad.append(f"{manifest}: {path} differs")
    return bad


def static_checks(repo, ref, base, ns_text=None):
    """C1, C2, C2f, C3, C6-C10 and the git-only part of C11. Returns (violations, facts, tree)."""
    v = collections.defaultdict(list)
    ns = Namespaces(ns_text if ns_text is not None else show(repo, ref, NAMESPACES))
    if not ns.rows:
        v["C2 namespace"].append(f"{NAMESPACES} is missing or empty")
    v["C2 namespace"] += ns.errors
    tree = Tree(repo, ref, ns)
    v["C2 namespace"] += [f"source in no namespace: {p}" for p in tree.unmapped]
    v["C1 no-import-all"] += [f"{m}: header does not parse (Lean's header parser)" for m in tree.bad_header]
    found = tree.foundational_set()
    for path, oid in tree.files.items():
        if path.rsplit("/", 1)[-1] in {"lakefile.toml", "lakefile.lean"} and path not in tree.links \
                and "allowImportAll" in git(repo, "cat-file", "-p", oid):
            v["C1 no-import-all"].append(f"{path}: allowImportAll")
    code = {m for m in tree.modules if tree.kind(m) in {"code", "model-interface"}}
    measure = {}
    for m in code:
        text = tree.source(m)
        rows = text.split("\n")
        measure[m] = (len(rows) - (rows[-1] == ""), sum(1 for c in text if not c.isspace()), len(DECL.findall(text)))
        long = [i + 1 for i, r in enumerate(rows) if len(r) > LINE_MAX]
        if long:
            v["C6 line-length"].append(f"{m}: {len(long)} line(s) over {LINE_MAX} characters, first at line {long[0]}")
    for m in sorted(code):
        row, mine_found = ns.row(m), m in found
        if not tree.is_module[m]:
            v["C1 no-import-all"].append(f"{m}: no `module` header")
        for d, is_all in sorted(tree.imports[m]):
            if is_all:
                v["C1 no-import-all"].append(f"{m}: import all {d}")
            drow = ns.row(d)
            if drow is None:
                v["C2 namespace"].append(f"{m}: imports {d}, which is in no namespace and is not an allowed external root")
            elif drow[2] == "external":
                continue
            elif drow[2] == "vendored-model":
                if row[2] != "model-interface":
                    v["C2 namespace"].append(f"{m}: imports the vendored model ({d}) outside the model-interface namespace")
            elif d not in tree.modules:
                v["C2 namespace"].append(f"{m}: imports {d}, which does not exist")
            elif ns.export(d):
                if row[1] != RELEASE:
                    v["C8 export"].append(f"{m}: imports export module {d}; only the Release namespace may")
            elif mine_found and d not in found:
                v["C2 namespace"].append(f"{m}: foundational, imports non-foundational {d}")
            if ns.signed(d):
                v["C8 export"].append(f"{m}: imports {d}; the signed-statement module is a sink")
        body = tree.body[m].decode("utf-8", "replace")
        if mine_found:
            v["C7 foundational-rfl"] += [f"{m}: {x}" for x in proof_violations(body)]
        if row[2] != "model-interface":
            v["C9 model-rule"] += [f"{m}: {x}" for x in model_rule_violations(body)]
    if base:
        old_ns = Namespaces(ns_text if ns_text is not None else show(repo, base, NAMESPACES))
        v["C2f frozen"] += [f"{NAMESPACES} row removed or changed: {chr(9).join(r)}" for r in old_ns.rows if r not in ns.rows]
        old = Tree(repo, base, old_ns)
        old_found = old.foundational_set()
        for m, (path, oid) in sorted(old.modules.items()):
            if m in old_found and tree.modules.get(m, (None, None))[1] != oid:
                v["C2f frozen"].append(f"{m}: committed foundational module {'changed' if m in tree.modules else 'removed'}")
    found &= code
    facts = {"modules": len(code), "vendored model modules": sum(1 for m in tree.modules if tree.kind(m) == "vendored-model"),
             "namespaces": len({r[1] for r in ns.rows if r[2] != "external"}), "foundational modules":
             f"{len(found)} ({100 * len(found) / max(len(code), 1):.2f}%), of which {sum(1 for m in found if ns.named_interface(m))} named Interface",
             "export modules": sum(1 for m in code if ns.export(m))}
    for i, name in enumerate(("lines", "non-whitespace characters", "declarations")):
        total, part = sum(measure[m][i] for m in code), sum(measure[m][i] for m in found)
        share = part / total if total else 0.0
        facts[f"foundational share of {name}"] = f"{100 * share:.2f}% ({part}/{total})"
        if share > THIN_MAX:
            v["C3 thin"].append(f"foundational is {100 * share:.2f}% of {name} ({part} of {total}); limit {100 * THIN_MAX:.0f}%")
    signed_check(repo, ref, tree, v, facts)
    generated_static(repo, ref, base, tree, v, facts)
    return v, facts, tree


def signed_check(repo, ref, tree, v, facts):
    """C10. SIGNED-REFSET.tsv rows: statement file (docs/statements/...), its sha256, the Release module that states
    it. The file's sha256 must match, and each top-level `theorem` of the file must occur verbatim (whitespace
    normalized) in that module."""
    text = show(repo, ref, REFSET)
    if text is None:
        facts["signed refset"] = f"absent: C10 activates when {REFSET} is committed (l4-fidelity)"
        return
    norm = lambda s: " ".join(s.split())
    rows = [l.split("\t") for l in text.splitlines() if l.strip() and not l.startswith("#")]
    for r in rows:
        if len(r) != 3:
            v["C10 signed"].append(f"{REFSET}: bad row {chr(9).join(r)!r}")
            continue
        path, digest, module = r
        if path not in tree.files:
            v["C10 signed"].append(f"{path}: listed in {REFSET} but missing")
            continue
        blob = tree.blobs([tree.files[path]])[tree.files[path]]
        if hashlib.sha256(blob).hexdigest() != digest:
            v["C10 signed"].append(f"{path}: sha256 differs from {REFSET}")
        if module not in tree.modules or tree.ns.row(module)[1] != RELEASE:
            v["C10 signed"].append(f"{module}: not a Release module")
            continue
        target = norm(strip_comments(tree.source(module)))
        stmts = [s for s in re.split(r"(?m)^(?=theorem )", strip_comments(blob.decode("utf-8", "replace")))
                 if s.startswith("theorem ")]
        for s in stmts:
            head = norm(s.split(":=", 1)[0])
            if head not in target:
                v["C10 signed"].append(f"{module}: signed statement {s.split()[1]} not stated verbatim")
    facts["signed refset"] = f"{len(rows)} statement file(s)"


def generated_static(repo, ref, base, tree, v, facts):
    """C11 (git-only part): model manifests, generated modules must be `active`, sail-inputs literals."""
    paths = [p for prefix, m in MODEL_MANIFESTS for p in [m]]
    want = set(paths)
    for prefix, manifest in MODEL_MANIFESTS:
        text = show(repo, ref, manifest) or ""
        want |= {prefix + l.split(None, 1)[1].lstrip("*") for l in text.splitlines() if l.strip()}
    have = {p: tree.files[p] for p in want if p in tree.files}
    data = tree.blobs(sorted(set(have.values())))
    blob_text = {p: data[o] for p, o in have.items()}
    for prefix, manifest in MODEL_MANIFESTS:
        v["C11 generated"] += sha256_manifest(tree.files, blob_text, prefix, manifest)
    rows = active_generators(repo, ref)
    if base:                                     # rows at base may change only their status (review #6)
        key = lambda r: tuple(sorted((k, x) for k, x in r.items() if k != "status"))
        have = collections.Counter(key(r) for r in rows["all"])
        for r, n in collections.Counter(key(r) for r in active_generators(repo, base)["all"]).items():
            if have[r] < n:
                v["C11 generated"].append(f"{GENERATORS}: row {dict(r).get('generated_path')} removed or changed beyond its status")
    for r in rows["active"]:
        cmd = r.get("regeneration_command", "")
        if r["generated_path"] in cmd or not re.search(r"(?:^|[ /])(?:gen|tools)/\S+", cmd):
            v["C11 generated"].append(f"{GENERATORS}: active row {r['generated_path']}: the command must run a generator "
                                      f"under gen/ or tools/ and must not name its own output")
    built = {path: m for m, (path, _) in tree.modules.items()}
    for r in rows["all"]:
        if r["generated_path"] in built and r["status"] != "active":
            v["C11 generated"].append(f"{r['generated_path']}: a built module listed in {GENERATORS} with status "
                                      f"{r['status']!r}; generated modules must be `active` (regenerated at land)")
    model_text = b"".join(tree.text[o] for m, (_, o) in tree.modules.items() if tree.kind(m) == "vendored-model")
    for m in sorted(tree.modules):
        if tree.kind(m) in {"code", "model-interface"}:
            for lit in set(SAIL_LIT.findall(tree.source(m))):
                if lit.encode() not in model_text:
                    v["C11 generated"].append(f"{m}: cites {lit}, which the model no longer contains (stale)")
    facts["generated (active rows)"] = len(rows["active"])


def active_generators(repo, ref):
    text = show(repo, ref, GENERATORS) or ""
    lines = text.splitlines()
    if not lines:
        return {"all": [], "active": []}
    head = lines[0].split("\t")
    rows = [dict(zip(head, l.split("\t"))) for l in lines[1:] if l.strip()]
    return {"all": rows, "active": [r for r in rows if r.get("status") == "active"]}


def generated_land(worktree, v):
    """C11 (land part): run every `active` generator with RW_GEN_OUT=<tmp>, byte-compare its output."""
    for r in active_generators(worktree, "HEAD")["active"]:
        target = r["generated_path"]
        with tempfile.TemporaryDirectory(prefix="rwgen-") as out:
            run = subprocess.run(r["regeneration_command"], shell=True, cwd=worktree, env={**os.environ, "RW_GEN_OUT": out},
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            produced = Path(out) / target
            if run.returncode != 0:
                v["C11 generated"].append(f"{target}: generator failed (rc {run.returncode}): {run.stdout.strip()[-200:]}")
            elif not produced.is_file():
                v["C11 generated"].append(f"{target}: generator did not write $RW_GEN_OUT/{target}")
            elif produced.read_bytes() != (Path(worktree) / target).read_bytes():
                v["C11 generated"].append(f"{target}: committed file differs from its regeneration")


def seconds(text):
    total = 0.0
    for value, unit in re.findall(r"([\d.]+)\s*(ms|m|s)", text):
        total += float(value) * {"ms": 0.001, "s": 1.0, "m": 60.0}[unit]
    return total


def log_times(paths):
    out = {}
    for path in paths:
        for module, t in BUILT.findall(Path(path).read_text(errors="replace")):
            out[module] = seconds(t)             # a later log line for the same module is the later build
    return out


def trace_keys(worktree):
    out = {}
    for lake in [Path(worktree) / ".lake"] + [p / ".lake" for p in Path(worktree).iterdir() if p.is_dir()]:
        for trace in (lake / "build/lib/lean").glob("**/*.trace"):
            lib = str(trace).split("/.lake/build/lib/lean/", 1)[1]
            row = json.loads(trace.read_bytes())
            if row.get("depHash") and not row.get("synthetic"):
                out[lib[:-6].replace("/", ".")] = row["depHash"]
    return out


def core_parts():
    """cpu number -> CPU part, from /proc/cpuinfo; refuse if the machine is not 10 A725 + 10 X925."""
    part, cur = {}, None
    for line in Path("/proc/cpuinfo").read_text().splitlines():
        if line.startswith("processor"):
            cur = int(line.split(":")[1])
        elif line.startswith("CPU part") and cur is not None:
            part[cur] = line.split(":")[1].strip()
    kinds = collections.Counter(part.values())
    if kinds.get(A725_PART) != SLOW_CORES or kinds.get(X925_PART) != FAST_CORES:
        raise SystemExit(f"rwcheck: expected {SLOW_CORES} A725 + {FAST_CORES} X925 cores, found {dict(kinds)}")
    return part


def lean_output_module(pid, root):
    """The module a Lean process builds, from its `-o .../build/lib/lean/A/B.olean` argument; None if it is not a
    Lean process of this land (its cwd and its -o path must both be under `root`, the land worktree)."""
    try:
        args = Path(f"/proc/{pid}/cmdline").read_bytes().split(b"\0")
        cwd = os.readlink(f"/proc/{pid}/cwd")
    except OSError:
        return None
    if not (cwd + "/").startswith(root + "/"):
        return None
    if not args or not args[0].endswith(b"lean"):
        return None
    for a, b in zip(args, args[1:]):
        if a == b"-o" and b"/build/lib/lean/" in b and b.endswith(b".olean") and os.path.realpath(
                os.path.join(cwd, b.decode())).startswith(root + "/"):
            return b.split(b"/build/lib/lean/", 1)[1][:-6].decode().replace("/", ".")
    return None


def pin_and_watch(proc, parts, placed, root):
    """While `proc` (lake) runs: pin each new Lean process to a free core (a core no pinned Lean is using) and
    record module -> core. Polls every 50 ms."""
    pinned = {}                                      # pid -> core
    cores = sorted(parts)
    while proc.poll() is None:
        alive = set()
        for d in os.listdir("/proc"):
            if not d.isdigit():
                continue
            pid = int(d)
            if pid in pinned:
                alive.add(pid)
                continue
            module = lean_output_module(pid, root)
            if module is None:
                continue
            busy = set(pinned[p] for p in pinned if p in alive or Path(f"/proc/{p}").exists())
            free = [c for c in cores if c not in busy] or cores
            try:
                now = int(Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[36])
                free.sort(key=lambda c: (parts[c] != A725_PART, c != now, c))   # A725 first: measured, not converted
                core = free[0]
                os.sched_setaffinity(pid, {core})
            except (OSError, ValueError, IndexError):
                continue
            pinned[pid] = core
            alive.add(pid)
            placed[module] = core
        for p in [p for p in pinned if p not in alive and not Path(f"/proc/{p}").exists()]:
            del pinned[p]
        time.sleep(0.05)


def land_build(worktree, sha, v):
    """D5: land runs the build itself and records only the times in the log it wrote, converted to A725-seconds
    (D579): as measured if the module's Lean process was pinned to an A725 core, else x X925_TO_A725_WORST."""
    parts = core_parts()
    LAND_LOGS.mkdir(parents=True, exist_ok=True)
    log = LAND_LOGS / f"{sha}-{int(time.time())}.log"
    times_now, keys = stored_times(worktree)
    cold = bool(keys) and any(m not in times_now for m in keys)
    if cold:
        for build in [Path(worktree) / ".lake/build"] + [p / ".lake/build" for p in Path(worktree).iterdir() if p.is_dir()]:
            if build.is_dir():
                shutil.rmtree(build)
    t0, placed = time.monotonic(), {}
    with log.open("w") as w:
        for cmd in (["lake", "-d", "model", "build"], ["lake", "build"]):
            w.write(f"$ {' '.join(cmd)}\n")
            w.flush()
            env = {k: x for k, x in os.environ.items() if k != "LEAN_NUM_THREADS"}   # Lake's job pool = all cores;
            proc = subprocess.Popen(cmd, cwd=worktree, stdout=w, stderr=subprocess.STDOUT, env=env)  # lean gets -j1
            pin_and_watch(proc, parts, placed, os.path.realpath(worktree))
            if proc.returncode != 0:
                v["C4 module-time"].append(f"`{' '.join(cmd)}` failed (rc {proc.returncode}); see {log}")
                break
    keys, times = trace_keys(worktree), log_times([log])
    on_a725 = 0
    with TIMES.open("a") as w:
        for module, t in sorted(times.items()):
            if module in keys:
                core = placed.get(module, -1)
                slow = parts.get(core) == A725_PART
                on_a725 += slow
                w.write(f"{module}\t{keys[module]}\t{a725_seconds(t, slow):.3f}\t{CORE_TAG}\t{log.name}\t{core}\n")
    return {"build": f"{time.monotonic() - t0:.1f} s wall on 20 cores, {len(times)} module(s) built "
                     f"({on_a725} on A725, {len(times) - on_a725} converted x{X925_TO_A725_WORST})"
                     f"{' (cold: untagged times found)' if cold else ''}, log {log.name}"}


def a725_seconds(t, on_a725):
    return t if on_a725 else t * X925_TO_A725_WORST


def stored_times(worktree):
    """module -> A725-seconds for the module's CURRENT build key. A row counts only if it is tagged (D579), names a
    land log in the land-owned log dir, that log has this module's Built line, and the stored value is that time
    converted for the recorded core (review #1: the store cannot be fed by hand)."""
    keys, out = trace_keys(worktree), {}
    parts = core_parts()
    logs = {}
    for line in TIMES.read_text().splitlines() if TIMES.is_file() else ():
        f = line.split("\t")
        if len(f) != 6 or f[3] != CORE_TAG or keys.get(f[0]) != f[1]:
            continue
        path = LAND_LOGS / f[4]
        if f[4] not in logs:
            logs[f[4]] = log_times([path]) if path.is_file() and "/" not in f[4] else {}
        t = logs[f[4]].get(f[0])
        if t is not None and abs(a725_seconds(t, parts.get(int(f[5])) == A725_PART) - float(f[2])) < 0.002:
            out[f[0]] = float(f[2])
    return out, keys


def budget_checks(tree, times, v):
    """C4 and C5 on the import DAG of every built module (code and vendored model)."""
    mods = sorted(tree.modules)
    missing = [m for m in mods if m not in times]
    v["C4 module-time"] += [f"{m}: no recorded build time for its current build key" for m in missing]
    v["C4 module-time"] += [f"{m}: {times[m]:.1f} s > {MODULE_MAX_S:.0f} s" for m in mods if times.get(m, 0) > MODULE_MAX_S]
    deps = {m: [d for d, _ in tree.imports[m] if d in tree.modules] for m in mods}
    cost = {m: times.get(m, 0.0) for m in mods}
    finish, order, state = {}, [], {}
    for root in mods:                                    # iterative longest-path (import graphs are acyclic)
        stack = [(root, iter(deps[root]))]
        while stack:
            m, it = stack[-1]
            if m in finish:
                stack.pop()
                continue
            state[m] = 1
            for d in it:
                if d not in finish:
                    if state.get(d) == 1:
                        raise SystemExit(f"rwcheck: import cycle at {d}")
                    stack.append((d, iter(deps[d])))
                    break
            else:
                finish[m] = cost[m] + max((finish[d] for d in deps[m]), default=0.0)
                order.append(m)
                stack.pop()
    critical = max(finish.values(), default=0.0)
    total = sum(cost.values())
    users, waiting = collections.defaultdict(list), {m: len(set(deps[m])) for m in mods}
    for m in mods:
        for d in set(deps[m]):
            users[d].append(m)
    ready = sorted(m for m in mods if waiting[m] == 0)
    running, now, makespan = [], 0.0, 0.0
    ready = collections.deque(ready)
    free = [X925_SPEEDUP_MIN] * FAST_CORES + [1.0] * SLOW_CORES      # D579: 10 X925 + 10 A725; fast cores first
    while ready or running:
        while ready and free:
            m = ready.popleft()
            speed = free.pop(0)
            heapq.heappush(running, (now + cost[m] / speed, m, speed))
        now, m, speed = heapq.heappop(running)
        free.append(speed)
        free.sort(reverse=True)
        makespan = now
        for u in sorted(users[m]):
            waiting[u] -= 1
            if waiting[u] == 0:
                ready.append(u)
    capacity = FAST_CORES * X925_SPEEDUP_MIN + SLOW_CORES
    for name, value in (("critical path (A725)", critical), (f"total / {capacity:g} A725-equivalent cores", total / capacity),
                        (f"simulated schedule on {FAST_CORES} X925 + {SLOW_CORES} A725 cores", makespan)):
        if value > COLD_MAX_S:
            v["C5 cold-budget"].append(f"{name} {value:.0f} s > {COLD_MAX_S:.0f} s")
    end = max(finish, key=finish.get) if finish else None
    chain = []
    while end:
        chain.append(end)
        end = max(deps[end], key=lambda d: finish[d], default=None)
    return {"modules with a time": len(mods) - len(missing), "modules over 60 s": sum(1 for m in mods if cost[m] > MODULE_MAX_S),
            "slowest module": f"{max(cost.values(), default=0):.1f} s", "total build time": f"{total:.0f} A725 core-s",
            f"total / {capacity:g} A725-equivalent cores": f"{total / capacity:.0f} s", "critical path": f"{critical:.0f} A725-s over {len(chain)} modules",
            "simulated cold build": f"{makespan:.0f} s", "upper bound (any greedy schedule)": f"{total / capacity + critical:.0f} s",
            "critical path head": " <- ".join(chain[:4])}


def report(v, facts, t0, what):
    bad = {k: x for k, x in v.items() if x}
    for k, x in facts.items():
        print(f"  {k}: {x}")
    for k, x in bad.items():
        print(f"REJECT {k}: {len(x)} violation(s)" + "".join(f"\n    {line}" for line in x[:8]) + ("\n    ..." if len(x) > 8 else ""))
    print(f"rwcheck {what}: {'REJECTED' if bad else 'ADMITTED'} ({time.monotonic() - t0:.2f} s)")
    return 1 if bad else 0


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("land"); [s.add_argument(a) for a in ("repo", "worktree", "base")]
    s = sub.add_parser("static"); s.add_argument("repo"); s.add_argument("ref"); s.add_argument("base", nargs="?")
    s = sub.add_parser("replay"); s.add_argument("repo"); s.add_argument("ref"); s.add_argument("--namespaces", required=True)
    s.add_argument("--times-by-name"); s.add_argument("--base")
    a = p.parse_args()
    t0 = time.monotonic()
    if a.cmd == "static":
        v, facts, _ = static_checks(a.repo, a.ref, a.base)
        return report(v, facts, t0, f"static {a.ref}")
    if a.cmd == "replay":
        v, facts, tree = static_checks(a.repo, a.ref, a.base, Path(a.namespaces).read_text())
        if a.times_by_name:
            times = {l.split("\t")[0]: float(l.split("\t")[1]) for l in Path(a.times_by_name).read_text().splitlines()}
            facts.update(budget_checks(tree, times, v))
        report(v, facts, t0, f"replay {a.ref}")
        return 0                                   # a measurement of an old tree, not a land check
    base = None if a.base == "ROOT" else git(a.repo, "rev-parse", a.base).strip()
    if base is None and subprocess.run(["git", "-C", a.repo, "rev-parse", "-q", "--verify", TARGET],
                                       stdout=subprocess.DEVNULL).returncode == 0:
        raise SystemExit(f"rwcheck: ROOT is only valid before {TARGET} exists")
    if git(a.worktree, "status", "--porcelain", "--untracked-files=no").strip():
        raise SystemExit("rwcheck: tracked changes in the worktree; commit first")
    v, facts, tree = static_checks(a.worktree, "HEAD", base)
    t1 = time.monotonic()
    generated_land(a.worktree, v)
    facts["static checks"] = f"{t1 - t0:.2f} s; generators {time.monotonic() - t1:.2f} s"
    sha = git(a.worktree, "rev-parse", "--short", "HEAD").strip()
    facts.update(land_build(a.worktree, sha, v))
    times, keys = stored_times(a.worktree)
    v["C4 module-time"] += [f"{m}: not built (no Lake trace)" for m in sorted(tree.modules) if m not in keys][:50]
    facts.update(budget_checks(tree, times, v))
    return report(v, facts, t0, f"land {sha}")


if __name__ == "__main__":
    sys.exit(main())
