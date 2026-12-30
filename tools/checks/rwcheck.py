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
  C2f frozen            a module that is foundational at base is byte-identical in the candidate, unless (D659, Doug)
                        this land adds a docs/statements/**/*.diff, listed with its sha256 in its directory's
                        SHA256SUMS and in SIGNED-REFSET.tsv (empty module column), whose hunks for the module,
                        applied to the frozen text, give the candidate byte for byte; removal is admitted iff
                        covered by such a signed diff (D932, R3.28); any other removal or move is rejected. D785 (Doug): additions are allowed without a signature: new declarations,
                        imports (header) and comments, with every frozen line kept (whitespace aside) and no
                        insertion inside a frozen declaration. Rows of NAMESPACES.tsv present at base are unchanged
  C3 thin               foundational share <= 10% on each of: lines, non-whitespace characters, declarations.
                        Everything but the vendored Sail model counts, our own generated files included (D531)
  C7 foundational-rfl   a foundational module holds no theorem, lemma or example whose proof is not `rfl`; no
                        definition in it contains a tactic proof or names a theorem proved by more than rfl (D589)
                        (export modules [X] are not foundational and may hold proofs)
  C8 export             an export module (<prefix>.Export[.*]) is imported only by the Release namespace; it may
                        import its own namespace's private modules; <Release prefix>.Signed is imported by nothing
  C9 model-rule         (D592) outside the model-interface namespace, no `unfold`/`delta`/simp-/rw-family call names an
                        ArmFull constant, and no `open`/`export` names ArmFull (textual)
  C2t tooling           (D651) modules of NAMESPACES kind `tooling` [T] hold meta code (syntax/macro/elab/tactics)
                        and supporting lemmas. C1 applies and C6 reports; C7 does not; C3 counts them as private (in the
                        denominator, never foundational); importing one never makes it foundational. A [T] module
                        imports only external roots, foundational modules, other [T] modules and (only to step the
                        model) the vendored model; never private code of any namespace, nor export modules. Any
                        module may import a [T] module, except model tooling: a [T] module that imports the
                        vendored model, a model-interface module or model tooling is imported only by
                        model-interface and [T] modules.
                        C9's textual rules do not apply to model tooling, and do apply to every other [T] module.
                        Signed text may be stated in a [T] module (C10)
  C10 signed            Release's signed statements match docs/statements/ (via docs/statements/SIGNED-REFSET.tsv,
                        checksums in the signed SHA256SUMS), modulo whitespace and the identifier renames listed in
                        docs/statements/NAMEMAP.tsv (D591); until SIGNED-REFSET.tsv is committed the check reports absent
  C13 duplicate         (D820) a module the candidate adds or changes declares no fully qualified name that another
                        module also declares (textual scan: namespaces, _root_, private and anonymous skipped)
  C14 reachability      (D870) every module the candidate adds or changes is imported (transitively) by Release.Signed
                        or by some *.Export.* module, or is run by an active gen/GENERATORS.tsv command
  C15 banned-tactic     (D874, Doug D2957/D2958) no module of our code uses sorry, native_decide, bv_decide or
                        ofReduceBool (bare or Lean.-qualified; comments/strings stripped, interpolated `{...}` scanned)
  C12 instance          (D602) instances/<chip>/ modules (NAMESPACES kind `instance`) are configuration: literal-data
                        def/abbrev/instance, theorems proved by decide/rfl or by applying an imported generic theorem
                        to names/literals/(by decide), imports only Release.Card, [F] and the package; nothing imports them.
                        At land, a Lean pass (inst_values.lean, D604) checks every instance definition's value is
                        literals and constructor applications only (a function applied to data is rejected)
  C11 generated         every gen/GENERATORS.tsv row with status `active` is regenerated and byte-compared; a built
                        module listed as generated must be `active`; model/ matches its two sha256 manifests;
                        a `sail-inputs/...` literal in a module outside the model occurs in the model (R6 lesson)
  BUILD                 (land) `lake -d model build` and `lake build` of the exact commit succeed, and every module of
                        the tree has a Lake trace afterwards (built, not skipped)
  H1 axiom-closure      (land, Doug D2588, charter H1) every constant of the shipped cone (Release.Signed, every
                        *.Export.* module and their import closure, vendored model included) depends only on propext,
                        Classical.choice and Quot.sound: tools/checks/axiom_closure.lean reads the axiom table Lean
                        writes into each built .olean (Lean.collectAxioms' per-module table), failing closed
  C6 line-length        Report only (Doug D2638). Count lines over 100 characters, except indentation and
                        one identifier token too long to fit at indentation 8 (D615/D616).
  Reported, never gated (Doug D2588): per-module build times (A725-seconds, D579), modules over 60 A725-s, and the
                        cold-build estimate (critical path, total over capacity, simulated schedule; D814/D870).
                        C4 (module time), C5/C5w (cold budget) and C17 (D2049 witness registration) are not land
                        checks any more; the D740 solo re-time and the forced rebuild of untimed modules are gone.

Not modules (DATA_PATHS): `.lean` files under inputs/, model/sources/, gen/ or tools/, any lakefile.lean, and symlinks
(the model's Sail links point at vendor/lean-sail). They are generator inputs and data, never built.

Foundational is derived, never declared in a list (D531): a module is foundational if a module of another
namespace imports it, whatever it is called, or if it is named <namespace prefix>.Interface[.*]. Export modules
(<namespace prefix>.Export[.*]) are never foundational.
The rewrite lands on a branch of IsaWitness (TARGET); `ROOT` as base is valid only while that branch does not exist.
"""
import argparse, collections, hashlib, heapq, json, os, re, shutil, subprocess, sys, tempfile, threading, time
from pathlib import Path

NAMESPACES, TARGET = "NAMESPACES.tsv", "refs/heads/main"
# The one row that may change its folder, once: the model's Lean runtime was replaced. Remove this line in the release after.
RENAMED_ROW = (("Sail", "model", "vendored-model", "vendor/lean-sail"), ("Sail", "model", "vendored-model", "vendor/sail-runtime"))
# The Lean files of vendor/sail-runtime: exactly these, each a plain file with its sum in model/CANONICAL-SOURCES.sha256.
RUNTIME_FILES = frozenset(("Sail.lean", "Sail/AbstractReal.lean", "Sail/AbstractRealRat.lean", "Sail/Attr.lean", "Sail/BitVec.lean",
                           "Sail/Common.lean", "Sail/ConcurrencyInterfaceV1.lean", "Sail/IntRange.lean", "Sail/Sail.lean"))
INTERFACE, EXPORT, SIGNED, RELEASE = "Interface", "Export", "Signed", "release"
TOOLING = "tooling"                                   # D651: kind [T], meta code + lemmas; counted private
THIN_MAX, MODULE_MAX_S, COLD_MAX_S, WITNESS_COLD_MAX_S, CORES, LINE_MAX = 0.10, 60.0, 1800.0, 300.0, 20, 100
WITNESS_PREFIXES = ("IsaWitness.Release.Export.D2049.", "IsaWitness.Release.Export.Syn")
# D574/D575/D579: GB10 cores 0-4 and 10-14 are Cortex-A725 (slow), 5-9 and 15-19 Cortex-X925 (1.5-2.3x faster solo,
# measured on 10 modules). Budget unit = A725-seconds. land builds on all 20 cores and pins each Lean process to one
# free core as soon as it starts, so every module's core is known: a time measured on an A725 core counts as is; any
# other time (X925, or a process seen too late to attribute) is multiplied by the worst factor, so C4 never
# under-reports. C5 simulates 10 X925 + 10 A725 cores, taking the X925 speedup at its smallest measured value.
A725_PART, X925_PART, CORE_TAG = "0xd87", "0xd85", "a725eq"
X925_TO_A725_WORST, X925_SPEEDUP_MIN = 2.3, 1.5
FAST_CORES, SLOW_CORES = 10, 10
LAST_CORE = 0                                         # D689: placed on only when the other A725 cores are busy
_DEFAULT_LAND_DIR = Path("/home/doug/fleet/rw/land-store")
LAND_DIR = Path(os.environ["ISAW_LAND_STORE"]) if os.environ.get("ISAW_LAND_STORE") else (
    _DEFAULT_LAND_DIR if _DEFAULT_LAND_DIR.parent.is_dir() else Path(tempfile.gettempdir()) / "isaw-land-store"
)    # configurable via ISAW_LAND_STORE (D2881); defaults to land-store on GB10 or temp dir elsewhere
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


def lost_rows(old, new):
    """The rows of `old` that `new` no longer has. RENAMED_ROW counts as kept only if its new form is there."""
    was, now = RENAMED_ROW
    have = {tuple(r) for r in new}
    return [r for r in old if tuple(r) not in have and not (tuple(r) == was and now in have)]


def runtime_files_wrong(files, links, listed):
    """'' if the tree and the list of sums have exactly RUNTIME_FILES in vendor/sail-runtime, none of them a link. C11 compares the sums."""
    folder = RENAMED_ROW[1][3] + "/"
    for where, paths in (("tree", files), ("list of sums", listed)):
        have = {p[len(folder):] for p in paths if p.startswith(folder) and p.endswith(".lean")}
        if have != RUNTIME_FILES:
            return f"{where}: missing {sorted(RUNTIME_FILES - have)}, not expected {sorted(have - RUNTIME_FILES)}"
    linked = sorted(p for p in links if p == folder[:-1] or p.startswith(folder))
    return f"links {linked}" if linked else ""


class Namespaces:
    """NAMESPACES.tsv: prefix, namespace, kind (code | model-interface | vendored-model | external | instance |
    tooling), source root. An `instance` row is a chip instance package under instances/<chip>/ (D601), checked by C12;
    a `tooling` row holds meta code and its lemmas (D651, C2t)."""

    def __init__(self, text):
        self.rows, self.errors = [], []
        for line in (text or "").splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            f = line.split("\t")
            if len(f) != 4 or f[2] not in {"code", "model-interface", "vendored-model", "external", "instance", TOOLING}:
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
        self.runtime = {}
        self.read_runtime()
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

    def read_runtime(self):
        # Only these sixteen paths can come from setup. Never execute code
        # from the revision being checked. Authenticate before parsing.
        names = ("Sail.lean", "Sail/ArchSem.lean", "Sail/ArchSemSequential.lean",
                 "Sail/Attr.lean", "Sail/Common.lean", "Sail/ConcurrencyInterfaceV1.lean",
                 "Sail/IntRange.lean", "Sail/Sail.lean")
        # Admission runs before Lake in a fresh scratch checkout. Allow a
        # prepared source root, but never use its manifest or run its code.
        # With the new folder all runtime sources are in the tree: nothing comes from setup.
        if RENAMED_ROW[1] in [tuple(r) for r in self.ns.rows]:
            listed = [l.split(None, 1)[1].lstrip("*") for l in (show(self.repo, self.ref, MODEL_MANIFESTS[1][1]) or "").splitlines() if l.strip()]
            why = runtime_files_wrong(self.files, self.links, listed)
            if why:
                raise SystemExit(f"rwcheck: vendor/sail-runtime at {self.ref}: {why}")
            return
        override = os.environ.get("ISAWITNESS_RUNTIME_ROOT")
        root = Path(override) if override is not None else Path(self.repo).resolve()
        if not root.is_absolute() or root.resolve() != root:
            raise SystemExit("rwcheck: expected an absolute runtime root without links")
        for (prefix, manifest), folder in zip(MODEL_MANIFESTS, ("runtime-raw/", "vendor/lean-sail/")):
            if any(prefix + folder + n in self.links for n in names):
                raise SystemExit("rwcheck: runtime source cannot be a link")
            if all(prefix + folder + n in self.files for n in names):
                continue
            pins = dict((n, h) for h, n in (line.split() for line in
                        (show(self.repo, self.ref, manifest) or "").splitlines() if line.strip()))
            for name in names:
                path = prefix + folder + name
                if path in self.files:
                    continue
                source = root / path
                if source.resolve() != source or not source.is_file():
                    raise SystemExit(f"rwcheck: missing or unsafe {path}, run scripts/fetch-lean-sail")
                data = source.read_bytes()
                digest = hashlib.sha256(data).hexdigest()
                if pins.get(folder + name) != digest:
                    raise SystemExit(f"rwcheck: runtime pin mismatch for {path} at {self.ref}")
                key = "runtime:" + digest
                self.runtime[key] = data
                self.files[path] = key

    def blobs(self, oids):
        runtime = {o: self.runtime[o] for o in oids if o in self.runtime}
        oids = [o for o in oids if o not in runtime]
        data = git(self.repo, "cat-file", "--batch", stdin=("\n".join(oids) + "\n").encode(), text=False) if oids else b""
        out, pos = runtime, 0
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


def nonrfl_theorems(body):
    """Qualified names (namespace-tracked) of the theorems/lemmas in one module body whose proof is not `rfl`."""
    text, names, stack = strip_comments(body), set(), []
    starts = [m.start() for m in TOP.finditer(text)] + [len(text)]
    for a, b in zip(starts, starts[1:]):
        item = text[a:b]
        ns = re.match(r"(namespace|section|end)\b[ \t]*(\S*)", item)
        if ns:
            if ns.group(1) == "namespace":
                stack.append(ns.group(2))
            elif ns.group(1) == "section":
                stack.append("")
            elif stack:
                stack.pop()
            continue
        m = PROOF_DECL.match(item)
        if m and m.group(1) != "example" and not RFL_PROOF.search(item.rstrip()):
            words = item[m.end():].split()
            if words:
                names.add(".".join([x for x in stack if x] + [words[0].removeprefix("_root_.")]))
    return names


SHIPPED_ROOT = "IsaWitness.Release.Signed"   # D870 (Doug): the shipped product is this module's import cone ...


def shipped_cone(tree):
    """... plus the cone of every module with an `Export` name component (*.Export.*), D870. Returns the cone and the
    roots; generator-run modules are added by the caller where it matters (C14)."""
    roots = sorted(m for m in tree.modules if m == SHIPPED_ROOT or "Export" in m.split("."))
    cone = set(roots)
    for m in roots:
        cone |= import_closure(tree, m)
    return cone, roots


def import_closure(tree, m):
    seen, todo = set(), [m]
    while todo:
        for d, _ in tree.imports.get(todo.pop(), ()):
            if d in tree.modules and d not in seen:
                seen.add(d)
                todo.append(d)
    return seen


def nonrfl_refs(item, theorems):
    """Theorems (qualified names) an item refers to: a token equal to one, or a component-boundary suffix of one
    (as written under an open namespace). Tokens in declaration position (`name :`, `name :=`: binders, fields,
    field assignments) are names being declared, not references (modsys, 03:59Z)."""
    if not theorems:
        return []
    suffix = {}
    for q in theorems:
        parts = q.split(".")
        for i in range(len(parts)):
            suffix.setdefault(".".join(parts[i:]), q)
    out = []
    for mt in IDENT.finditer(item):
        if re.match(r"\s*:(?!:)", item[mt.end():]):
            continue
        q = suffix.get(mt.group(0))
        if q:
            out.append(mt.group(0))
    return sorted(set(out))


def proof_violations(body, nonrfl=frozenset()):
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
        elif DATA_DECL.match(item) and (used := [t for t in nonrfl_refs(item, nonrfl) if t != name]):
            bad.append(f"{name}: uses theorem(s) proved by more than rfl: {', '.join(used[:5])} (D589)")
        elif META_DECL.match(item):
            bad.append(f"{name}: macro/elab/syntax command in a foundational module")
    return bad


REEXPORT = "IsaWitness.ModelIface.Model"            # D592b: modsys's re-export namespace of the model's names
REEXPORTS = (REEXPORT, "IsaWitness.ModelIface.Core.Model")   # D605: it lives in ModelIface.Core
MODEL_DECL = re.compile(r"^(?:(namespace|section|end)\b[ \t]*(\S*)|(?:@\[[^\]]*\][ \t]*)*(?:(?:noncomputable|private|"
                        r"protected|partial|unsafe|nonrec)[ \t]+)*(?:def|abbrev|theorem|lemma|structure|inductive|class|"
                        r"instance|opaque|axiom)[ \t]+([^\s(:{\[]+))", re.M)
SCOPE = re.compile(r"(?<![A-Za-z0-9_.'])(open|export|namespace)\b([^\n]*?)(?=\bin\b|$|\n)", re.M)  # inline `open X in` too
LEMMA_SUFFIX = re.compile(r"\.(?:eq_\d+|eq_def|eq_unfold|match_\d+)$")


def model_suffixes(bodies):
    """D592: every declaration name of the vendored model (namespace-tracked from its text), as the set of all its
    suffixes at component boundaries: ArmFull.Functions.f gives f, Functions.f and ArmFull.Functions.f."""
    out = set()
    for body in bodies:
        stack = []
        for m in MODEL_DECL.finditer(body):
            if m.group(1) == "namespace":
                stack.append(m.group(2))
            elif m.group(1) == "section":
                stack.append("")
            elif m.group(1) == "end":
                if stack:
                    stack.pop()
            elif m.group(3):
                parts = ".".join([x for x in stack if x] + [m.group(3).removeprefix("_root_.")]).split(".")
                out.update(".".join(parts[i:]) for i in range(len(parts)))
    return out


MODEL_ROOTS = ("ArmFull", "Sail")
REEXPORT_FORMS = tuple(sorted({x for r in REEXPORTS for x in (r + ".", r.split(".", 1)[1] + ".")}
                             | {"Core.Model.", "Model."}, key=len, reverse=True))
REEXPORT_NAMES = {f[:-1] for f in REEXPORT_FORMS}


def model_hits(arg_text, suffixes):
    """Identifier tokens that name a model declaration in a module that cannot open the model (C9 bans every
    open/export/namespace that would make a bare name resolve to it): spelled with a model root (ArmFull..., Sail...),
    or through the re-export namespace (IsaWitness.ModelIface.Model.x, ModelIface.Model.x, Model.x, x a model name),
    equation lemmas (.eq_N, .eq_def, .eq_unfold, .match_N) included. A bare `map` or `run` is not a hit: the model
    declares 37k names, many of them common words, and a bare name cannot reach them here."""
    hits = []
    for tok in IDENT.findall(arg_text):
        t = LEMMA_SUFFIX.sub("", tok.removeprefix("_root_."))
        if t.split(".")[0] in MODEL_ROOTS:
            hits.append(tok)
            continue
        for pre in REEXPORT_FORMS:
            if t.startswith(pre) and t[len(pre):] in suffixes:
                hits.append(tok)
                break
    return hits


def model_rule_violations(body, suffixes, foundational):
    """C9 (D592), outside the model-interface namespace, in a comment-free module body: an unfold/delta, simp-family
    or rw-family argument that names a model declaration (model_hits); a model equation lemma used anywhere; an
    open/export of the model, or of the re-export namespace except in a foundational module."""
    text, bad = strip_comments(body), []
    line = lambda m: text.count("\n", 0, m.start()) + 1
    for regex, what in ((UNFOLD, "unfold/delta"), (SIMP, "simp"), (RW, "rw")):
        for m in regex.finditer(text):
            for name in model_hits(m.group(1), suffixes):
                bad.append(f"{what} names model declaration {name} (body line {line(m)})")
    for m in re.finditer(r"(?<![A-Za-z0-9_.'])[A-Za-z_][A-Za-z0-9_'.]*\.(?:eq_\d+|eq_def|eq_unfold|match_\d+)\b", text):
        if model_hits(m.group(0), suffixes):
            bad.append(f"uses model equation lemma {m.group(0)} (body line {line(m)})")
    for m in SCOPE.finditer(text):
        kind = m.group(1)
        for tok in IDENT.findall(m.group(2)):
            t = tok.removeprefix("_root_.")
            if t.split(".")[0] in MODEL_ROOTS:
                bad.append(f"{kind} of model namespace {tok} (body line {line(m)})")
            elif t in REEXPORT_NAMES or any(t.startswith(r + ".") for r in REEXPORTS):
                if kind != "open" or not foundational:
                    bad.append(f"{kind} of {tok}: the re-export namespace may only be opened, in a foundational "
                               f"module (body line {line(m)})")
            elif kind == "namespace" and (t == "IsaWitness.ModelIface" or t.startswith("IsaWitness.ModelIface.")):
                bad.append(f"namespace {tok} outside the model-interface modules (body line {line(m)})")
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


ONE_IDENT = re.compile(r"\s*(?:«[^»\n]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*)(?:\.(?:«[^»\n]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*|\d+))*\s*")


IDENT_INDENT = 8                                    # D616: the indentation an exempt identifier line may assume


def too_long(line):
    """C6: over 100 characters, unless the line is only indentation and one identifier token AND the identifier
    itself makes it too long (D615/D616: Lean cannot break an identifier; some vendored model names exceed 100
    characters): it would still exceed 100 at an indentation of 8. Deep indentation before a short name fails."""
    if len(line) <= LINE_MAX:
        return False
    return not (ONE_IDENT.fullmatch(line) and len(line.strip()) + IDENT_INDENT > LINE_MAX)


def static_checks(repo, ref, base, ns_text=None):
    """C1, C2, C2f, C3, C6-C10 and the git-only part of C11. Returns (violations, facts, tree)."""
    v, early = collections.defaultdict(list), {}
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
    code = {m for m in tree.modules if tree.kind(m) in {"code", "model-interface", TOOLING}}
    tooling = {m for m in code if tree.kind(m) == TOOLING}
    model_tools = model_tooling(tree, tooling)
    measure, nonrfl, suffixes = {}, None, None
    lengths = []
    for m in code:
        text = tree.source(m)
        rows = text.split("\n")
        measure[m] = (len(rows) - (rows[-1] == ""), sum(1 for c in text if not c.isspace()), len(DECL.findall(text)))
        long = [i + 1 for i, r in enumerate(rows) if too_long(r)]
        if long:
            lengths.append(f"{m}: {len(long)} line(s) over {LINE_MAX} characters, first at line {long[0]}")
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
                if row[2] not in {"model-interface", TOOLING}:
                    v["C2 namespace"].append(f"{m}: imports the vendored model ({d}) outside the model-interface namespace")
            elif d not in tree.modules:
                v["C2 namespace"].append(f"{m}: imports {d}, which does not exist")
            elif ns.export(d):
                if row[1] != RELEASE:
                    v["C8 export"].append(f"{m}: imports export module {d}; only the Release namespace may")
            elif d in tooling:
                if d in model_tools and row[2] not in {"model-interface", TOOLING}:
                    v["C2t tooling"].append(f"{m}: imports model tooling {d}; only model-interface and [T] modules may")
            elif row[2] == TOOLING and d not in found:
                v["C2t tooling"].append(f"{m}: [T] imports private module {d}; [T] imports only external, foundational, "
                                        f"[T] and vendored-model modules")
            elif mine_found and d not in found:
                v["C2 namespace"].append(f"{m}: foundational, imports non-foundational {d}")
            if ns.signed(d):
                v["C8 export"].append(f"{m}: imports {d}; the signed-statement module is a sink")
        body = tree.body[m].decode("utf-8", "replace")
        if mine_found:
            if nonrfl is None:
                nonrfl = {x: nonrfl_theorems(tree.body[x].decode("utf-8", "replace")) for x in code}
            reach = set().union(*[nonrfl[d] for d in import_closure(tree, m) | {m} if d in nonrfl])
            v["C7 foundational-rfl"] += [f"{m}: {x}" for x in proof_violations(body, reach)]
        if row[2] != "model-interface" and m not in model_tools:
            if suffixes is None:
                suffixes = model_suffixes(tree.body[x].decode("utf-8", "replace") for x in tree.modules
                                          if tree.kind(x) == "vendored-model")
            v["C9 model-rule"] += [f"{m}: {x}" for x in model_rule_violations(body, suffixes, mine_found)]
    if base:
        old_ns = Namespaces(ns_text if ns_text is not None else show(repo, base, NAMESPACES))
        v["C2f frozen"] += [f"{NAMESPACES} row removed or changed: {chr(9).join(r)}" for r in lost_rows(old_ns.rows, ns.rows)]
        old = Tree(repo, base, old_ns)
        old_found = old.foundational_set()
        for m, (path, oid) in sorted(old.modules.items()):
            if m in old_found and tree.modules.get(m, (None, None))[1] != oid:
                if m in tree.modules and tree.modules[m][0] == path:
                    why = additive_change(old.text[oid], tree.text[tree.modules[m][1]])
                    if why is None:
                        early.setdefault("additive [F] changes", []).append(m)
                        continue
                    add_why = why
                    why = signed_change(repo, ref, old, tree, m, path, oid)
                    why = why and f"not additive: {add_why}; not signed: {why}"
                    if why is None:
                        early.setdefault("signed [F] changes", []).append(m)
                        continue
                    v["C2f frozen"].append(f"{m}: committed foundational module changed ({why})")
                elif m not in tree.modules:
                    why = signed_change(repo, ref, old, tree, m, path, oid)
                    if why is None:
                        early.setdefault("signed [F] removals", []).append(m)
                        continue
                    v["C2f frozen"].append(f"{m}: committed foundational module removed ({why})")
                else:
                    v["C2f frozen"].append(f"{m}: committed foundational module moved")
    found &= code
    facts = {"modules": len(code), "vendored model modules": sum(1 for m in tree.modules if tree.kind(m) == "vendored-model"),
             "namespaces": len({r[1] for r in ns.rows if r[2] != "external"}), "foundational modules":
             f"{len(found)} ({100 * len(found) / max(len(code), 1):.2f}%), of which {sum(1 for m in found if ns.named_interface(m))} named Interface",
             "export modules": sum(1 for m in code if ns.export(m)),
             "tooling modules [T]": f"{len(tooling)}, of which {len(model_tools)} model tooling"}
    if early.get("signed [F] changes"):
        facts["signed [F] changes (C2f)"] = ", ".join(early["signed [F] changes"])
    if early.get("signed [F] removals"):
        facts["signed [F] removals (C2f, D932)"] = f"{len(early['signed [F] removals'])} module(s)"
    if early.get("additive [F] changes"):
        facts["additive [F] changes (C2f, D785)"] = ", ".join(early["additive [F] changes"])
    for i, name in enumerate(("lines", "non-whitespace characters", "declarations")):
        total, part = sum(measure[m][i] for m in code), sum(measure[m][i] for m in found)
        share = part / total if total else 0.0
        facts[f"foundational share of {name}"] = f"{100 * share:.2f}% ({part}/{total})"
        if share > THIN_MAX:
            v["C3 thin"].append(f"foundational is {100 * share:.2f}% of {name} ({part} of {total}); limit {100 * THIN_MAX:.0f}%")
    signed_check(repo, ref, tree, found, v, facts)
    instance_check(tree, ns, found, v, facts, lengths)
    facts["C6 line-length (report only, D2638)"] = (
        f"{len(lengths)} module(s) with long lines" + "".join(f"\n    {msg}" for msg in sorted(lengths)[:8])
        + ("\n    ..." if len(lengths) > 8 else ""))
    duplicate_names(tree, code, locals().get("old"), v, facts)
    reachability(repo, ref, tree, code, locals().get("old"), v, facts)
    banned_tactics(tree, code, v, facts)
    vacuity_lint(tree, code, v, facts)
    retired_names_check(tree, code, v, facts)
    boundary_check(tree, locals().get("old"), v, facts)
    generated_static(repo, ref, base, tree, v, facts)
    return v, facts, tree


NAMEMAP, SIGNED_SUMS = "docs/statements/NAMEMAP.tsv", "docs/statements/SHA256SUMS"
IDENT = re.compile(r"[A-Za-z_\u00c0-\u024f\u0370-\u03ff\u1d00-\u1dbf\u2100-\u214f][A-Za-z0-9_'!?\u00c0-\u024f\u0370-\u03ff"
                   r"\u1d00-\u1dbf\u2080-\u209c\u2100-\u214f]*(?:\.[A-Za-z_\u00c0-\u024f\u0370-\u03ff][A-Za-z0-9_'!?"
                   r"\u00c0-\u024f\u0370-\u03ff\u2080-\u209c]*)*")


SKIP_ITEM = re.compile(r"^(?:import|module|namespace|section|end|noncomputable\s+section|set_option)\b")
OPEN_LINE = re.compile(r"^open\b")


def signed_items(text):
    """The comparable items of a signed text (comments stripped): a theorem/lemma by its statement (up to `:=`),
    anything else (def, structure, instance, variable, open, ...) whole; layout items (import, namespace, section,
    end, set_option) are skipped."""
    text = strip_comments(text)
    starts = [m.start() for m in TOP.finditer(text)] + [len(text)]
    for a, b in zip(starts, starts[1:]):
        item = text[a:b].strip()
        if not item or SKIP_ITEM.match(item):
            continue
        yield item.split(":=", 1)[0] if PROOF_DECL.match(item) else item


def signed_check(repo, ref, tree, found, v, facts):
    """C10 (D591). SIGNED-REFSET.tsv rows: statement file (docs/statements/...), its sha256, and the module that
    states it (empty until it exists). The sha256 must match the row and the signed docs/statements/SHA256SUMS. For
    a row with a module, every item of the file (signed_items) must occur in a foundational, export or Release
    module after (1) whitespace normalization and (2) renaming whole identifier tokens through
    docs/statements/NAMEMAP.tsv (old, new, kind, source: name rows apply everywhere, open-ns rows only in open lines,
    where repeated namespaces then collapse; module rows are provenance only, since import lines are skipped). Nothing else may differ."""
    text = show(repo, ref, REFSET)
    if text is None:
        facts["signed refset"] = f"absent: C10 activates when {REFSET} is committed (l4-fidelity)"
        return
    names, opens = {}, {}
    for line in (show(repo, ref, NAMEMAP) or "").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        f = [x.strip() for x in line.split("\t")]
        if len(f) != 4 or f[2] not in ("module", "name", "open-ns") or not all(IDENT.fullmatch(x) for x in f[:2]):
            v["C10 signed"].append(f"{NAMEMAP}: bad row {line!r}")
            continue
        if f[2] == "module":
            continue                                  # module paths occur only in import lines, which C10 skips
        table = opens if f[2] == "open-ns" else names
        if table.get(f[0], f[1]) != f[1]:
            v["C10 signed"].append(f"{NAMEMAP}: {f[0]} mapped twice")
        table[f[0]] = f[1]
    sums = {}                                         # every signed set's manifest, relative to its directory
    for manifest in sorted(p for p in tree.files if p.startswith("docs/statements/") and p.endswith("/SHA256SUMS")):
        base_dir = manifest[: -len("SHA256SUMS")]
        for line in (show(repo, ref, manifest) or "").splitlines():
            f = line.split()
            if len(f) == 2:
                sums[base_dir + f[1].lstrip("*")] = f[0]
    norm = lambda t: " ".join(t.split())

    def rename(item):
        out = IDENT.sub(lambda m: names.get(m.group(0), m.group(0)), item)
        if OPEN_LINE.match(item):
            seen, toks = set(), []
            for t in IDENT.sub(lambda m: opens.get(m.group(0), m.group(0)), out).split():
                if t not in seen or not IDENT.fullmatch(t):
                    toks.append(t)
                seen.add(t)
            out = " ".join(toks)
        return norm(out)

    stating = [m for m in tree.modules if tree.ns.row(m) and (tree.ns.row(m)[1] == RELEASE or m in found
                                                             or tree.ns.export(m) or tree.kind(m) == TOOLING)]
    haystack = "\0".join(norm(strip_comments(tree.source(m))) for m in sorted(stating))
    rows = [l.split("\t") for l in text.splitlines() if l.strip() and not l.startswith("#")]
    checked = 0
    for r in rows:
        if len(r) != 3:
            v["C10 signed"].append(f"{REFSET}: bad row {chr(9).join(r)!r}")
            continue
        path, digest, module = r
        if path not in tree.files:
            v["C10 signed"].append(f"{path}: listed in {REFSET} but missing")
            continue
        blob = tree.blobs([tree.files[path]])[tree.files[path]]
        actual = hashlib.sha256(blob).hexdigest()
        signed = sums.get(path) or (sums.get(path[:-4]) if path.endswith(".lean.txt") else None)   # a .lean kept as .lean.txt
        if actual != digest or signed != actual:
            v["C10 signed"].append(f"{path}: sha256 differs from {REFSET} or its directory's SHA256SUMS")
        if not module:
            continue                                  # not stated yet: only the text and its checksum are pinned
        if module not in stating:
            v["C10 signed"].append(f"{path}: {module} is not a foundational, export, [T] or Release module")
            continue
        for item in signed_items(blob.decode("utf-8", "replace")):
            checked += 1
            if rename(item) not in haystack:
                v["C10 signed"].append(f"{path}: not stated as signed (modulo whitespace and {NAMEMAP}): "
                                       f"{norm(item)[:90]}")
    facts["signed refset"] = (f"{len(rows)} statement file(s), {checked} item(s) compared, "
                              f"{len(names)} name + {len(opens)} open-ns map row(s)")


# C12-instance (D602, Doug): an instance package is configuration. Textual, on comment-stripped bodies.
INST_LAYOUT = re.compile(r"^(?:namespace|section|end|open)\b")
INST_DATA = re.compile(r"^(?:@\[[^\]]*\][ \t]*)*(?:(?:noncomputable|protected)[ \t]+)*(def|abbrev|instance)\b")
INST_PROOF = re.compile(r"^(?:@\[[^\]]*\][ \t]*)*(theorem|example)\b")
INST_TOKEN = re.compile(r"\s+|(?P<num>-?(?:0x[0-9A-Fa-f_]+|0b[01_]+|0o[0-7_]+|\d[\d_]*(?:\.\d+)?)(?:#\d+)?)|(?P<str>\"(?:[^\"\\]|\\.)*\"|'(?:[^'\\]|\\.)')"
                        r"|(?P<id>[.]?(?:«[^»]*»|[A-Za-z_\u00c0-\u024f\u0370-\u03ff][A-Za-z0-9_'!?\u00c0-\u024f\u0370-\u03ff\u2080-\u209c]*)"
                        r"(?:\.(?:«[^»]*»|[A-Za-z_\u00c0-\u024f\u0370-\u03ff][A-Za-z0-9_'!?\u00c0-\u024f\u0370-\u03ff\u2080-\u209c]*|\d+))*)"
                        r"|(?P<p>:=|#\[|[{}\[\]()⟨⟩,:;])|(?P<bad>.)", re.S)
INST_KEYWORDS = {"by", "fun", "λ", "match", "if", "then", "else", "let", "do", "have", "show", "calc", "return", "from",
                 "at", "mut", "for", "unless", "deriving", "termination_by", "decreasing_by", "native_decide",
                 "Classical", "sorry", "private", "partial", "unsafe", "variable", "local", "open", "in"}
INST_PROOF_ATOM = re.compile(r"\(\s*by\s+(?:decide|rfl)\s*\)|\(\s*[A-Za-z_][\w'.]*\s*:=\s*(?:by\s+(?:decide|rfl)|rfl|decide|"
                             r"[\w'.#]+)\s*\)|[A-Za-z_][\w'.!?]*|-?\d[\w#]*|_")


def inst_tokens(text):
    """(kind, text) tokens of a data body; kind 'bad' for anything outside the literal-data grammar."""
    return [(k, mt.group(k)) for mt in INST_TOKEN.finditer(text) for k in ("num", "str", "id", "p", "bad")
            if mt.group(k) is not None]


def literal_data_violation(item):
    """Why a def/abbrev/instance item is not literal data, or None. Allowed: a header with no binders and a body of
    literals (numerals, bitvector `n#w`, strings, chars), names, structure/anonymous-constructor/list/array syntax,
    `where` fields and `with` updates; no keyword, operator or tactic."""
    head_end = min([i for i in (item.find(":="), _word_at(item, "where")) if i >= 0] or [len(item)])
    head = item[:head_end]
    if re.search(r"[({\[⦃]", head.split(":", 1)[0].split(None, 2)[-1] if len(head.split(None, 2)) > 2 else ""):
        return "has parameters: data is a constant, not a function"
    for kind, tok in inst_tokens(item[head_end:]):
        if kind == "bad" or (kind == "id" and tok.split(".")[0] in INST_KEYWORDS):
            return f"`{tok}` is not literal data"
    return None


def _word_at(text, word):
    m = re.search(rf"(?<![\w.]){word}(?![\w.])", text)
    return m.start() if m else -1


def instance_proof_violation(item):
    """Why a theorem/example's proof is not one of: decide, rfl, by decide, by rfl, or (by exact | term mode) a
    generic theorem applied to names, literals, `_`, (by decide), (by rfl) or named arguments of those."""
    if ":=" not in item:
        return "no `:=` proof"
    proof = " ".join(item.split(":=", 1)[1].split())
    if proof in ("decide", "rfl", "by decide", "by rfl"):
        return None
    proof = re.sub(r"^by exact ", "", proof)
    rest = re.match(r"[A-Za-z_][\w'.!?]*", proof)
    if not rest or rest.group(0) in INST_KEYWORDS:
        return f"proof `{proof[:40]}` is not decide/rfl or a generic theorem application"
    rest = proof[rest.end():].strip()
    while rest:
        m = INST_PROOF_ATOM.match(rest)
        if not m or m.group(0).split(".")[0] in INST_KEYWORDS:
            return f"argument `{rest[:40]}` is not a name, literal or (by decide)/(by rfl)"
        rest = rest[m.end():].strip()
    return None


IMPORT_LINE = re.compile(r"^(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]")
STRUCTURAL = re.compile(r"^(?:open|variable|set_option|namespace|section|end|universe|attribute|local|scoped|notation|"
                        r"infix|infixl|infixr|prefix|postfix|export|omit|include|module|noncomputable[ \t]+section|"
                        r"@\[[^\]]*\][ \t]*(?:open|variable))\b")


def additive_change(old_bytes, new_bytes):
    """C2f additive (D785, Doug): the candidate is the frozen module with insertions only. Whitespace is ignored
    (lines compared with runs of blanks collapsed, blank lines dropped). Every frozen line stays, in order; an
    insertion may sit only before a top-level command of the frozen text (or at its end), never inside a frozen
    declaration; an inserted chunk, comments removed, is either import lines in the header or new declarations
    (it starts with a declaration and contains no top-level open/variable/set_option/attribute/namespace/section/
    end... before the frozen text ends, since those would change how frozen declarations elaborate). Returns None
    when admitted, else the reason."""
    import difflib
    norm = lambda b: [" ".join(l.split()) for l in b.decode("utf-8", "replace").splitlines() if l.strip()]
    raw_old = [l for l in old_bytes.decode("utf-8", "replace").splitlines() if l.strip()]
    a, b = norm(old_bytes), norm(new_bytes)
    top = {i for i, l in enumerate(raw_old) if not l[:1].isspace()} | {len(a)}
    header_end = next((i for i, l in enumerate(a) if not (IMPORT_LINE.match(l) or l == "module" or l.startswith("--")
                                                            or l.startswith("/-"))), len(a))
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if tag == "equal":
            continue
        if tag != "insert":
            return f"frozen line {i1 + 1} changed or removed: {a[i1][:60]!r}" if i1 < len(a) else "frozen text changed"
        if i1 not in top:
            return f"insertion inside a frozen declaration (before frozen line {i1 + 1}: {a[i1][:50]!r})"
        chunk = re.sub(r"/-.*?-/", "", "\n".join(b[j1:j2]), flags=re.S)
        lines = [l for l in (x.split("--")[0].rstrip() for x in chunk.splitlines()) if l.strip()]
        if not lines:
            continue
        if all(IMPORT_LINE.match(l) for l in lines):
            if i1 > header_end:
                return f"import added after the header (before frozen line {i1 + 1})"
            continue
        if i1 < len(a) and not DECL.match(lines[0]):
            return f"inserted text before frozen line {i1 + 1} is not a new declaration: {lines[0][:60]!r}"
        if i1 < len(a):
            bad = [l for l in lines if STRUCTURAL.match(l)]
            if bad:
                return f"inserted command before frozen line {i1 + 1} changes how frozen declarations elaborate: {bad[0][:60]!r}"
    return None


def signed_change(repo, ref, old, tree, m, path, old_oid):
    """C2f (D657, Doug): a change to a committed foundational module is admitted iff this land adds a signed diff:
    a docs/statements/**/*.diff file absent at base, listed with its sha256 in its directory's SHA256SUMS and in
    SIGNED-REFSET.tsv (module column empty), whose hunks for `path`, applied to the frozen module, give the
    candidate module byte for byte. Returns None when admitted, else the reason."""
    refset = {}
    for l in (show(repo, ref, REFSET) or "").splitlines():
        f = l.split("\t")
        if l.strip() and not l.startswith("#") and len(f) == 3:
            refset[f[0]] = (f[1], f[2])
    want, tried = (None if m not in tree.modules else tree.text[tree.modules[m][1]]), 0
    for diff in sorted(p for p in tree.files if p.startswith("docs/statements/") and p.endswith(".diff")):
        if diff in old.files:
            continue                                   # an old signature does not cover a new change
        blob = tree.blobs([tree.files[diff]])[tree.files[diff]]
        if f"a/{path}".encode() not in blob:
            continue
        tried += 1
        digest = hashlib.sha256(blob).hexdigest()
        d, name = diff.rsplit("/", 1)
        sums = show(repo, ref, f"{d}/SHA256SUMS") or ""
        if not any(l.split() == [digest, name] or l.split() == [digest, "*" + name] for l in sums.splitlines()):
            continue
        if refset.get(diff) != (digest, ""):
            continue
        with tempfile.TemporaryDirectory(prefix="rwc2f-") as tmp:
            target = Path(tmp) / path
            target.parent.mkdir(parents=True)
            target.write_bytes(old.text[old_oid])
            (Path(tmp) / "s.diff").write_bytes(blob)
            run = subprocess.run(["git", "apply", "--unsafe-paths", f"--include={path}", "s.diff"], cwd=tmp,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.returncode == 0 and ((want is None and not target.exists()) or (want is not None and target.exists() and target.read_bytes() == want)):
                return None
    return ("no signed diff added by this land covers it" if not tried else
            "the signed diff, applied to the frozen module, does not give the candidate byte for byte "
            "(or it is not in its SHA256SUMS and SIGNED-REFSET.tsv)")


def model_tooling(tree, tooling):
    """C2t (D651): the [T] modules that step the model: those importing the vendored model or a model-interface
    module directly, and, to a fixed point, those importing model tooling."""
    out = {m for m in tooling if any(tree.kind(d) in {"vendored-model", "model-interface"}
                                     for d, _ in tree.imports.get(m, ()))}
    while True:
        more = {m for m in tooling - out if any(d in out for d, _ in tree.imports.get(m, ()))}
        if not more:
            return out
        out |= more


NAMED_DECL = re.compile(r"^(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec|"
                        r"scoped)[ \t]+)*(theorem|lemma|def|abbrev|structure|inductive|class|opaque|axiom|instance|"
                        r"shim_fact)[ \t]+([^\s:({\[]+)")
SCOPE = re.compile(r"^(namespace|section|end)(?:[ \t]+([^\s]+))?[ \t]*$")


def declared_names(text):
    """Fully qualified names a module declares, from a textual scan (D820): top-level (unindented) declarations
    with an explicit name, prefixed by the enclosing `namespace`s; `_root_.` resets the prefix; private
    declarations (module-local in Lean) and anonymous instances are skipped."""
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    scopes, out = [], set()
    for line in text.split("\n"):
        line = line.split("--")[0].rstrip()
        if not line or line[0].isspace():
            continue
        sc = SCOPE.match(line)
        if sc:
            kind, name = sc.groups()
            if kind == "namespace" and name:
                scopes.append(("ns", name.split(".")))
            elif kind == "section":
                scopes.append(("sec", []))
            elif scopes:
                scopes.pop()
            continue
        m = NAMED_DECL.match(line)
        if not m or "private" in re.sub(r"@\[[^\]]*\]", " ", line[:m.start(1)]).split():
            continue
        name = m.group(2)
        if m.group(1) == "instance" and (name.startswith(("(", "[", "{", ":")) or name in {"where", ":="}):
            continue
        if name.startswith("_root_."):
            out.add(name[len("_root_."):])
        else:
            out.add(".".join([c for kind, comps in scopes for c in comps] + [name]))
    return out


def duplicate_names(tree, code, old, v, facts):
    """C13 duplicate (D820, Doug): a module changed or added by the candidate may not declare a fully qualified name
    that another module of the tree also declares (two such modules fail together in one import closure).
    Duplicates only among modules unchanged since base are reported as a fact, not a violation."""
    t0 = time.monotonic()
    names = {m: declared_names(tree.source(m)) for m in code}
    owners = collections.defaultdict(set)
    for m, ns_ in names.items():
        for n in ns_:
            owners[n].add(m)
    changed = {m for m in code if old is None or old.modules.get(m, (None, None))[1] != tree.modules[m][1]}
    dups = {n: ms for n, ms in owners.items() if len(ms) > 1}
    bad = sorted((n, ms) for n, ms in dups.items() if ms & changed)
    for n, ms in bad[:50]:
        v["C13 duplicate"].append(f"{n}: declared in {', '.join(sorted(ms))}")
    if len(bad) > 50:
        v["C13 duplicate"].append(f"... {len(bad) - 50} more duplicated name(s)")
    facts["duplicate names (C13)"] = (f"{sum(len(x) for x in names.values())} names in {len(code)} modules, "
                                       f"{len(bad)} duplicated by changed modules, "
                                       f"{len(dups) - len(bad)} pre-existing among unchanged modules; "
                                       f"{time.monotonic() - t0:.2f} s")


def reachability(repo, ref, tree, code, old, v, facts):
    """C14 reachability (D870, Doug): every module the candidate adds or changes is in the shipped cone (the import
    closure of Release.Signed and of every *.Export.* module), so dead code is deleted, not parked. A module an active
    gen/GENERATORS.tsv regeneration command names (run, not imported) counts as reached. Unreached modules the candidate
    does not touch are reported as a fact (the D870 prune removes them)."""
    t0 = time.monotonic()
    cone, roots = shipped_cone(tree)
    if SHIPPED_ROOT not in tree.modules:
        facts["reachability (C14)"] = f"{SHIPPED_ROOT} not in the tree; not judged"
        return
    cmds = " ".join(r.get("regeneration_command", "") for r in active_generators(repo, ref)["active"])
    run = {m for m in code if m in cmds or tree.modules[m][0] in cmds}
    for m in sorted(run - cone):
        cone |= {m} | import_closure(tree, m)
    changed = {m for m in code if old is None or old.modules.get(m, (None, None))[1] != tree.modules[m][1]}
    bad = sorted(m for m in changed if m not in cone)
    for m in bad[:50]:
        v["C14 reachability"].append(f"{m}: imported by neither {SHIPPED_ROOT} nor any *.Export.* module "
                                     f"(wire it through an Export module, or delete it)")
    if len(bad) > 50:
        v["C14 reachability"].append(f"... {len(bad) - 50} more")
    dead = sorted(m for m in code if m not in cone)
    facts["reachability (C14)"] = (f"{len(roots)} roots, {len(cone & code)} of {len(code)} modules shipped, "
                                   f"{len(bad)} unreached changed, {len(dead) - len(bad)} unreached unchanged; "
                                   f"{time.monotonic() - t0:.2f} s")


BANNED_TOKEN = re.compile(r"(?<![\w.'])(sorry)(?![\w'!?])|(?<![\w'])(?:Lean\.)?(native_decide|bv_decide|ofReduceBool)(?![\w'!?])")


_C15_IDENT_CH = re.compile(r"[\w'.]")
_C15_CHAR_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|u\{[0-9a-fA-F]+\}|.)|[^\\'\n])'")
_C15_RAW_STR_RE = re.compile(r'r(#*)"')


def strip_comments_strings(text):
    """Lean source with comments (`--`, nested `/- -/`), char literals, raw strings `r#"..."#` and
    string literals blanked; `{...}` code inside interpolated strings (`s!"..."`) kept; newlines kept."""
    out, i, n, depth = [], 0, len(text), 0
    interp_braces = []
    in_str = False
    str_interp = False
    while i < n:
        c = text[i]
        if in_str:
            if c == "\\" and i + 1 < n:
                if text[i + 1] == "\n":
                    out.append("\n")
                i += 2
            elif str_interp and c == "{":
                if i + 1 < n and text[i + 1] == "{":
                    i += 2
                else:
                    interp_braces.append(0)
                    in_str = False
                    out.append(" ")
                    i += 1
            elif c == '"':
                in_str = False
                str_interp = False
                out.append(" ")
                i += 1
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
        elif depth:
            if text.startswith("/-", i):
                depth += 1; i += 2
            elif text.startswith("-/", i):
                depth -= 1; i += 2
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        elif text.startswith("/-", i):
            depth = 1; out.append(" "); i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif c == "'" and (i == 0 or not _C15_IDENT_CH.match(text[i - 1])):
            m = _C15_CHAR_RE.match(text, i)
            if m:
                out.append(" "); i = m.end()
            else:
                out.append(c); i += 1
        elif c == "r" and (i == 0 or not _C15_IDENT_CH.match(text[i - 1])):
            m = _C15_RAW_STR_RE.match(text, i)
            if m:
                close = '"' + m.group(1)
                j = text.find(close, m.end())
                end = n if j < 0 else j + len(close)
                out.append("\n" * text.count("\n", i, end) or " ")
                i = end
            else:
                out.append(c); i += 1
        elif c == '"':
            in_str = True
            str_interp = (i > 0 and text[i - 1] == "!")
            out.append(" "); i += 1
        elif interp_braces and c == "{":
            interp_braces[-1] += 1; out.append(c); i += 1
        elif interp_braces and c == "}":
            if interp_braces[-1] > 0:
                interp_braces[-1] -= 1; out.append(c); i += 1
            else:
                interp_braces.pop()
                in_str = True
                str_interp = True
                out.append(" "); i += 1
        else:
            out.append(c); i += 1
    return "".join(out)


def banned_tactics(tree, code, v, facts):
    """C15 banned-tactic (D874, Doug's hard rule): no module of our code uses `sorry`, `native_decide` or `bv_decide`,
    or names the axiom Lean.ofReduceBool, outside comments and string literals."""
    t0 = time.monotonic()
    hits = []
    for m in sorted(code):
        raw = tree.source(m)
        if not any(w in raw for w in ("sorry", "native_decide", "bv_decide", "ofReduceBool")):
            continue                                   # no candidate token at all: skip the strip (cost)
        body = strip_comments_strings(raw)
        for k, line in enumerate(body.splitlines(), 1):
            for x in BANNED_TOKEN.finditer(line):
                hits.append(f"{m}:{k}: {x.group(0)}")
    v["C15 banned-tactic"] += hits[:50] + ([f"... {len(hits) - 50} more"] if len(hits) > 50 else [])
    facts["banned tactics (C15)"] = f"{len(hits)} use(s) in {len(code)} modules; {time.monotonic() - t0:.2f} s"


C16_ALLOW = frozenset({
    "IsaWitness.Cycle.Interface.L6DataTrace: NoSveDataEvents (all-True Prop)",
    "IsaWitness.Cycle.Interface.L6DataTrace: L6DataTraceFacts.orderedCut_noSve (P->P field)",
    "IsaWitness.Cycle.Interface.L6Routes: L6RoutesFacts.zeroWalk_kept (P->P field)",
})
C16_DECL_SPLIT = re.compile(
    r"(?m)^(?=(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*"
    r"(?:def|abbrev|theorem|lemma|structure|inductive|class|instance|axiom|opaque|example|end|namespace)\b)"
)


def _c16_all_true(expr):
    e = expr.strip()
    if not e:
        return False
    while e.startswith("(") and e.endswith(")"):
        e = e[1:-1].strip()
    if e == "True":
        return True
    m = re.match(r"^(?:∀|forall\b)[^,]*,(.*)$", e, flags=re.S)
    if m:
        return _c16_all_true(m.group(1))
    if re.match(r"^match\b", e) and "with" in e:
        after = e.split("with", 1)[1]
        branches = re.split(r"(?m)^\s*\|\s*", after)
        arms = [b.split("=>", 1)[1] for b in branches if "=>" in b]
        if arms and all(_c16_all_true(a) for a in arms):
            return True
    m = re.match(r"^if\b.*?\bthen\b(.*?)\belse\b(.*)$", e, flags=re.S)
    if m:
        return _c16_all_true(m.group(1)) and _c16_all_true(m.group(2))
    if "∧" in e:
        parts = [x.strip() for x in e.split("∧")]
        if parts and all(_c16_all_true(x) for x in parts):
            return True
    return False


def _c16_p_to_p(ty):
    t = re.sub(r"\s+", " ", ty.strip())
    segs = [x.strip() for x in re.split(r"→|->", t)]
    if len(segs) < 2:
        return False
    concl = segs[-1].strip("() ")
    for hyp in segs[:-1]:
        h = hyp
        while True:
            m = re.match(r"^(?:∀|forall\b)[^,]*,(.*)$", h)
            if not m:
                break
            h = m.group(1).strip()
        hm = re.match(r"^\(\s*[A-Za-z0-9_']+\s*:\s*(.*)\)$", h)
        hb = hm.group(1).strip("() ") if hm else h.strip("() ")
        if hb and hb == concl:
            return True
    return False


def boundary_check(tree, old, v, facts):
    """C19 (Doug D2533/D2543/D2544/D2546): IsaWitness layering boundary check.
    Mandatory fail-closed check: compares true (mode, oid) pairs from git ls-tree -rz
    and passes exact exceptions + validated external word pins to iw_boundary.scan_entry."""
    t0 = time.monotonic()
    import importlib.util
    mod_path = Path(__file__).resolve().parent / "iw_boundary.py"
    if not mod_path.is_file():
        v["C19 boundary"].append("tools/checks/iw_boundary.py missing (fail-closed)")
        facts["layering boundary (C19)"] = f"MISSING CHECKER; {time.monotonic() - t0:.2f} s"
        return
    try:
        spec = importlib.util.spec_from_file_location("iw_boundary", mod_path)
        iw_b = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(iw_b)
        word_pins = iw_b.load_word_pins()
        exceptions = iw_b.load_exceptions()
    except Exception as exc:
        v["C19 boundary"].append(f"tools/checks/iw_boundary.py failed to load (fail-closed): {exc}")
        facts["layering boundary (C19)"] = f"LOAD ERROR; {time.monotonic() - t0:.2f} s"
        return

    cur_entries = iw_b.ls_tree_entries(tree.repo, tree.ref)
    if old is not None:
        old_entries = iw_b.ls_tree_entries(old.repo, old.ref)
        targets = [(p, m, o) for p, (m, o) in sorted(cur_entries.items()) if old_entries.get(p) != (m, o)]
    else:
        targets = [(p, m, o) for p, (m, o) in sorted(cur_entries.items())]

    oids = [o for _, _, o in targets]
    blobs = tree.blobs(oids) if oids else {}
    hits = 0
    for p, mode, oid in targets:
        data = blobs.get(oid, b"")
        issues = iw_b.scan_entry(p, data, mode, word_pins=word_pins, exceptions=exceptions)
        if issues:
            hits += 1
            v["C19 boundary"].append(f"{p}: {', '.join(issues)}")
    facts["layering boundary (C19)"] = f"{len(targets)} file(s) scanned, {hits} violation(s); {time.monotonic() - t0:.2f} s"


def retired_names_check(tree, code, v, facts, retired_text=None):
    """C18 (boss 20:21Z): retired names in tools/retired-names.txt may not be cited outside their
    defining module (checked on code with comments stripped: full/parent-qualified anywhere, and
    unqualified short name in any module that imports the defining module)."""
    t0 = time.monotonic()
    if retired_text is None:
        if "tools/retired-names.txt" not in tree.files or "tools/retired-names.txt" in tree.links:
            return
        retired_text = show(tree.repo, tree.ref, "tools/retired-names.txt")
    rows = []
    for ln in retired_text.splitlines():
        s = ln.strip()
        if not s or s.startswith("#"):
            continue
        c = [x.strip() for x in ln.split("\t")]
        if len(c) < 2:
            v["C18 retired-names"].append(f"tools/retired-names.txt: malformed row: {s[:120]}")
            continue
        fqn, allowed_mod = c[0], c[1]
        parts = fqn.split(".")
        short = parts[-1]
        parent_short = ".".join(parts[-2:]) if len(parts) >= 2 else fqn
        rows.append((
            fqn, allowed_mod, short.encode("utf-8"), short,
            re.compile(r"\b(?:" + re.escape(fqn) + r"|" + re.escape(parent_short) + r")\b"),
            re.compile(r"\b" + re.escape(short) + r"\b"),
        ))
    if not rows:
        return
    hits = 0
    for m in sorted(code):
        raw = tree.body.get(m, "")
        if not raw:
            continue
        if isinstance(raw, bytes):
            if not any(sb in raw for _, _, sb, _, _, _ in rows):
                continue
            body = strip_comments(raw.decode("utf-8", errors="ignore"))
        else:
            if not any(ss in raw for _, _, _, ss, _, _ in rows):
                continue
            body = strip_comments(raw)
        imps = {d for d, _ in tree.imports.get(m, ())}
        for fqn, allowed_mod, _, _, qual_pat, short_pat in rows:
            if m == allowed_mod:
                continue
            if qual_pat.search(body) or (allowed_mod in imps and short_pat.search(body)):
                v["C18 retired-names"].append(f"{m}: cites retired name {fqn} (only allowed in {allowed_mod})")
                hits += 1
    facts["retired names (C18)"] = f"{len(rows)} name(s) in {len(code)} modules, {hits} violation(s); {time.monotonic() - t0:.2f} s"


def vacuity_lint(tree, code, v, facts):
    """C16 vacuity (D1243/D1250): reject new all-True Prop defs and P->P class fields in
    Release.Export.* and *.Interface* modules (shrink-only allowlist of 3 legacy hits)."""
    t0 = time.monotonic()
    hits, scanned = [], 0
    for m in sorted(code):
        parts = m.split(".")
        if not (m.startswith("IsaWitness.Release.Export.") or "Interface" in parts):
            continue
        scanned += 1
        body = strip_comments_strings(tree.source(m))
        for ch in C16_DECL_SPLIT.split(body):
            cs = ch.strip()
            if not cs:
                continue
            dm = re.match(
                r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*"
                r"(?:def|abbrev)\s+([A-Za-z0-9_.']+)(.*?):=(.*)$",
                cs,
                flags=re.S,
            )
            if dm and re.search(r":\s*Prop\b", dm.group(2)) and _c16_all_true(dm.group(3)):
                hits.append(f"{m}: {dm.group(1)} (all-True Prop)")
            cm = re.match(
                r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|scoped|local)\s+)*"
                r"class\s+([A-Za-z0-9_.']+).*?\bwhere\b(.*)$",
                cs,
                flags=re.S,
            )
            if cm:
                cname, cbody = cm.group(1), cm.group(2)
                for fc in re.split(r"(?m)^  (?=[A-Za-z_][A-Za-z0-9_']*)", cbody):
                    fm = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(.*?):\s*(.*)$", fc.strip(), flags=re.S)
                    if fm and _c16_p_to_p(fm.group(3).split(":=", 1)[0]):
                        hits.append(f"{m}: {cname}.{fm.group(1)} (P->P field)")
    new_hits = [h for h in hits if h not in C16_ALLOW]
    allow_hits = [h for h in hits if h in C16_ALLOW]
    v["C16 vacuity"] += new_hits
    facts["vacuity lint (C16)"] = (
        f"{len(new_hits)} new, {len(allow_hits)} allowlisted in {scanned} modules; {time.monotonic() - t0:.2f} s"
    )


def instance_check(tree, ns, found, v, facts, lengths):
    """C12-instance (D602). Modules of `instance` rows: a `module` header, no import all; imports only
    <Release prefix>.Card, foundational modules and the package's own modules; items: layout (namespace, section,
    end, open of anything but the model), literal-data def/abbrev/instance, and theorem/example proved by decide/rfl
    or a generic theorem application; nothing else. No other module imports an instance module."""
    inst = {m for m in tree.modules if tree.kind(m) == "instance"}
    release = [r[0] for r in ns.rows if r[1] == RELEASE]
    card = {f"{p}.Card" for p in release}
    for m in sorted(tree.modules):
        if m not in inst:
            for d, _ in tree.imports.get(m, ()):
                if d in inst:
                    v["C12 instance"].append(f"{m}: imports instance module {d}; instance packages are sinks")
    items = 0
    for m in sorted(inst):
        row = ns.row(m)
        if not tree.is_module[m]:
            v["C12 instance"].append(f"{m}: no `module` header")
        for d, is_all in sorted(tree.imports[m]):
            drow = ns.row(d)
            if is_all:
                v["C12 instance"].append(f"{m}: import all {d}")
            if not (d in card or d in found or (drow and drow[0] == row[0])):
                v["C12 instance"].append(f"{m}: imports {d}; only Release.Card, [F] modules and its own package")
        text = strip_comments(tree.body[m].decode("utf-8", "replace"))
        long = [i + 1 for i, r in enumerate(tree.source(m).split("\n")) if too_long(r)]
        if long:
            lengths.append(f"{m}: {len(long)} line(s) over {LINE_MAX} characters, first at line {long[0]}")
        starts = [x.start() for x in TOP.finditer(text)] + [len(text)]
        for a, b in zip(starts, starts[1:]):
            item = text[a:b].strip()
            if not item:
                continue
            items += 1
            name = " ".join(item.split()[:3])[:50]
            if INST_LAYOUT.match(item):
                if item.startswith("open") and (re.search(r"(?<![\w.])in(?![\w.])", item) or any(
                        t.removeprefix("_root_.").split(".")[0] in MODEL_ROOTS for t in IDENT.findall(item[4:]))):
                    v["C12 instance"].append(f"{m}: `{item[:60]}`: open of the model or `open ... in`")
                continue
            if INST_DATA.match(item):
                why = literal_data_violation(item)
            elif INST_PROOF.match(item):
                why = instance_proof_violation(item)
            else:
                why = "only literal data, decide/rfl theorems and generic-theorem instantiations are allowed"
            if why:
                v["C12 instance"].append(f"{m}: {name}: {why}")
    facts["instance modules"] = f"{len(inst)} ({items} item(s))"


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
        if tree.kind(m) in {"code", "model-interface", TOOLING}:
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
    """C11 (land part): run every distinct regeneration command of the `active` rows once, with RW_GEN_OUT=<tmp>,
    and byte-compare each row's output. Rows sharing a command get the same run: the same command in the same
    environment writes the same files, so the verdict equals running it once per row (surge-stageb, 05:11Z)."""
    by_cmd = collections.defaultdict(list)
    for r in active_generators(worktree, "HEAD")["active"]:
        by_cmd[r["regeneration_command"]].append(r["generated_path"])
    for cmd, targets in by_cmd.items():
        with tempfile.TemporaryDirectory(prefix="rwgen-") as out:
            run = subprocess.run(cmd, shell=True, cwd=worktree, env={**os.environ, "RW_GEN_OUT": out},
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            for target in targets:
                produced = Path(out) / target
                if run.returncode != 0:
                    v["C11 generated"].append(f"{target}: generator failed (rc {run.returncode}): {run.stdout.strip()[-200:]}")
                elif not produced.is_file():
                    v["C11 generated"].append(f"{target}: generator did not write $RW_GEN_OUT/{target}")
                elif produced.read_bytes() != (Path(worktree) / target).read_bytes():
                    v["C11 generated"].append(f"{target}: committed file differs from its regeneration")
    return len(by_cmd)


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
    """cpu number -> CPU part, from /proc/cpuinfo; None on non-GB10 / non-Linux hosts (D2881: report-only)."""
    cpuinfo = Path("/proc/cpuinfo")
    if not cpuinfo.is_file():
        return None
    part, cur = {}, None
    for line in cpuinfo.read_text(errors="replace").splitlines():
        if line.startswith("processor"):
            cur = int(line.split(":")[1])
        elif line.startswith("CPU part") and cur is not None:
            part[cur] = line.split(":")[1].strip()
    kinds = collections.Counter(part.values())
    if kinds.get(A725_PART) != SLOW_CORES or kinds.get(X925_PART) != FAST_CORES:
        return None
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
                # A725 first (measured, not converted; D599); core 0 last among them (D689: it also runs the
                # land's own unpinned processes, and small lands serialized onto it at 1.5-2.7x)
                free.sort(key=lambda c: (parts[c] != A725_PART, c == LAST_CORE, c != now, c))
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


def land_build(worktree, sha, v, tree=None):
    """D5: land runs the build itself and records only the times in the log it wrote, converted to A725-seconds
    (D579): as measured if the module's Lean process was pinned to an A725 core, else x X925_TO_A725_WORST."""
    parts = core_parts()
    LAND_LOGS.mkdir(parents=True, exist_ok=True)
    log = LAND_LOGS / f"{sha}-{int(time.time())}.log"
    LAND_RUN["log"], LAND_RUN["parts"], LAND_RUN["placed"] = log, parts, {}
    # Doug D2588: build times are reported, never gated. Lake decides what to rebuild from its traces; nothing is
    # forced to rebuild only to be timed, and no D740 solo re-time runs. A module Lake did not rebuild keeps the time
    # stored for its build key (if any).
    t0, placed = time.monotonic(), LAND_RUN["placed"]
    with log.open("w") as w:
        for cmd in (["lake", "-d", "model", "build"], ["lake", "build"]):
            w.write(f"$ {' '.join(cmd)}\n")
            w.flush()
            env = {k: x for k, x in os.environ.items() if k != "LEAN_NUM_THREADS"}   # Lake's job pool = all cores;
            proc = subprocess.Popen(cmd, cwd=worktree, stdout=w, stderr=subprocess.STDOUT, env=env)  # lean gets -j1
            if parts is not None:
                pin_and_watch(proc, parts, placed, os.path.realpath(worktree))
            else:
                proc.wait()
            if proc.returncode != 0:
                v["BUILD lake"].append(f"`{' '.join(cmd)}` failed (rc {proc.returncode}); see {log}")
                break
    keys, times = trace_keys(worktree), log_times([log])
    on_a725 = 0
    if v["BUILD lake"]:                    # D794: a failed or killed build stores nothing (no D740 re-time ran, and a
        times = {}                         # kill can leave partial or skewed times); the next land re-measures
    if parts is None:
        return {"build": f"{time.monotonic() - t0:.1f} s wall, {len(times)} module(s) built "
                         f"(non-GB10 host: core pinning/A725 timing skipped), log {log.name}"}
    pending = LAND_RUN.setdefault("pending_rows", [])
    for module, t in sorted(times.items()):
        if module in keys:
            core = placed.get(module, -1)
            slow = parts.get(core) == A725_PART
            on_a725 += slow
            pending.append(f"{module}\t{keys[module]}\t{a725_seconds(t, slow):.3f}\t{CORE_TAG}\t{log.name}\t{core}\n")
    return {"build": f"{time.monotonic() - t0:.1f} s wall on 20 cores, {len(times)} module(s) built "
                     f"({on_a725} on A725, {len(times) - on_a725} converted x{X925_TO_A725_WORST}), log {log.name}"}


LAND_RUN = {}


def land_repair(worktree, tree):
    """D791 race repair: after the land's build, a module of the candidate with no Lake trace (its trace or outputs
    were changed by something else while the land ran) is rebuilt once inside the land, pinned like the build; the
    log gains the rebuild. A module still without a trace afterwards fails BUILD. Doug D2588: a module that has a
    trace but no stored time is NOT rebuilt (times are reported, not gated). Returns the repaired modules."""
    log, parts, placed = LAND_RUN["log"], LAND_RUN["parts"], LAND_RUN["placed"]
    keys = trace_keys(worktree)
    miss = sorted(m for m in tree.modules if m not in keys)
    if not miss or len(miss) > 200:
        return []
    for lake in [Path(worktree) / ".lake"] + [p / ".lake" for p in Path(worktree).iterdir() if p.is_dir()]:
        for m in miss:
            trace = lake / "build/lib/lean" / (m.replace(".", "/") + ".trace")
            if trace.is_file():
                trace.unlink()
    with log.open("a") as w:
        w.write(f"$ lake build {' '.join(miss)}   # D791 repair: no trace or no valid time after the build\n")
        w.flush()
        env = {k: x for k, x in os.environ.items() if k != "LEAN_NUM_THREADS"}
        proc = subprocess.Popen(["lake", "build", *miss], cwd=worktree, stdout=w, stderr=subprocess.STDOUT, env=env)
        if parts is not None:
            pin_and_watch(proc, parts, placed, os.path.realpath(worktree))
        else:
            proc.wait()
    keys, built = trace_keys(worktree), log_times([log])
    if parts is not None:
        pending = LAND_RUN.setdefault("pending_rows", [])
        for m in miss:
            if m in keys and m in built:
                core = placed.get(m, -1)
                pending.append(f"{m}\t{keys[m]}\t{a725_seconds(built[m], parts.get(core) == A725_PART):.3f}\t{CORE_TAG}\t"
                               f"{log.name}\t{core}\n")
    return miss


RETIME_CORES = (0, 1)        # D797 (boss): A725 cores 0-1 are reserved for the land's solo re-time


def idle_a725_core(parts, sample=1.0):
    """Of the reserved A725 re-time cores (D797), the one least busy over `sample` seconds (from /proc/stat)."""
    def busy():
        out = {}
        for line in Path("/proc/stat").read_text().splitlines():
            f = line.split()
            if f[0].startswith("cpu") and f[0][3:].isdigit():
                v = list(map(int, f[1:]))
                out[int(f[0][3:])] = (sum(v) - v[3] - v[4], sum(v))
        return out
    a, _ = busy(), time.sleep(sample)
    b = busy()
    load = {c: (b[c][0] - a[c][0]) / max(b[c][1] - a[c][1], 1) for c in RETIME_CORES if parts.get(c) == A725_PART and c in a}
    return min(load, key=lambda c: (round(load[c], 2), c)), load


def core_busy(core, sample=1.0):
    """Busy fraction [0, 1] of one CPU core over `sample` seconds (from /proc/stat)."""
    def read():
        tag = f"cpu{core}"
        for line in Path("/proc/stat").read_text().splitlines():
            f = line.split()
            if f and f[0] == tag:
                v = list(map(int, f[1:]))
                return sum(v) - v[3] - v[4], sum(v)
        return 0, 1
    a, _ = read(), time.sleep(sample)
    b = read()
    return (b[0] - a[0]) / max(b[1] - a[1], 1)


# D2447 (Doug YES, rule 4): a solo re-time that shared its core with another process is discarded and re-run (at most
# RETIME_MAX_ATTEMPTS runs; if every run was contended, the fastest is kept and the log says so). The contention test
# is the core's busy time during the run minus the CPU of our own lake/lean tree (wait4 rusage), as a share of wall.
# Lean's own run_delay can't serve: the leader thread idles while worker threads elaborate (its run_delay is ~0), and
# summed over its ~10 threads pinned to one core it is ~40% of wall on an IDLE core (self-queueing). The per-core
# run_delay is still logged on every re-time line, as Doug asked. Measured on GB10 (3.6 s lean on one core):
# idle 0.0-0.1%, nice-19 hog 26%, a 1 s unniced burst 21%.
RETIME_FOREIGN_MAX = 0.05
RETIME_MAX_ATTEMPTS = 3


def core_busy_s(core):
    """Seconds core `core` has spent non-idle since boot (/proc/stat user..steal, minus idle and iowait)."""
    for line in Path("/proc/stat").read_text().splitlines():
        f = line.split()
        if f and f[0] == f"cpu{core}":
            v = list(map(int, f[1:]))
            return (sum(v) - v[3] - v[4]) / os.sysconf("SC_CLK_TCK")
    return 0.0


def core_run_delay_s(core):
    """Total run-queue wait (s) of all tasks on `core` since boot, /proc/schedstat field 8 (run_delay)."""
    try:
        for line in Path("/proc/schedstat").read_text().splitlines():
            f = line.split()
            if f and f[0] == f"cpu{core}":
                return int(f[8]) / 1e9
    except (OSError, ValueError, IndexError):
        pass
    return 0.0


def solo_build(worktree, module, core, env, lake_dirs):
    """One solo `lake build module` pinned to `core` with its traces removed. Returns (output, wall s,
    foreign CPU share of wall, run_delay s on the core)."""
    for lake in lake_dirs:
        trace = lake / "build/lib/lean" / (module.replace(".", "/") + ".trace")
        if trace.is_file():
            trace.unlink()
    with tempfile.TemporaryFile("w+") as out:
        b0, d0, t0 = core_busy_s(core), core_run_delay_s(core), time.monotonic()
        p = subprocess.Popen(["lake", "build", module], cwd=worktree, stdout=out, stderr=subprocess.STDOUT,
                             text=True, env=env, preexec_fn=lambda c=core: os.sched_setaffinity(0, {c}))
        _, status, ru = os.wait4(p.pid, 0)       # rusage covers lake and every lean it reaped
        p.returncode = os.waitstatus_to_exitcode(status)
        dt = time.monotonic() - t0
        foreign = max(core_busy_s(core) - b0 - (ru.ru_utime + ru.ru_stime), 0.0) / max(dt, 1e-9)
        delay = core_run_delay_s(core) - d0
        out.seek(0)
        return out.read(), dt, foreign, delay


def retime_converted(worktree, log, parts, placed, tree=None):
    """D740 + D796 + D993: a module whose land time exceeds the C4 cap (converted from X925, or measured on an A725
    core under the full land load) is rebuilt solo on the reserved A725 cores 0-1 (D797) in parallel (one worker per
    core, respecting import order so concurrent lake builds never race on a shared dependency). Each rebuild appends
    atomically to the same land log so the stored row cites the solo run."""
    to_retime = [(m, t) for m, t in sorted(log_times([log]).items())
                 if a725_seconds(t, parts.get(placed.get(m, -1)) == A725_PART) > MODULE_MAX_S]
    if not to_retime:
        return []
    retime_set = {m for m, _ in to_retime}
    deps = {m: set() for m in retime_set}
    if tree is not None:
        # Transitive closure of retime_set dependencies via tree.imports so dependent modules never run together.
        memo = {}
        def anc(m):
            if m in memo:
                return memo[m]
            memo[m] = set()
            seen = set()
            for d, _ in tree.imports.get(m, ()):
                if d in retime_set:
                    seen.add(d)
                seen |= anc(d)
            memo[m] = seen
            return seen
        for m in retime_set:
            deps[m] = anc(m) - {m}
    avail = [c for c in RETIME_CORES if parts.get(c) == A725_PART] or [RETIME_CORES[0]]
    lake_dirs = [Path(worktree) / ".lake"] + [d / ".lake" for d in Path(worktree).iterdir() if d.is_dir()]
    pending = collections.OrderedDict(to_retime)
    done, results = set(), {}
    cond, log_lock = threading.Condition(), threading.Lock()
    env = {k: x for k, x in os.environ.items() if k != "LEAN_NUM_THREADS"}

    def worker(core):
        while True:
            with cond:
                while pending:
                    ready = next((m for m in pending if deps[m] <= done), None)
                    if ready is not None:
                        t = pending.pop(ready)
                        break
                    cond.wait()
                else:
                    return
            with log_lock:
                was = placed.get(ready)
            attempts = []                         # (output, wall, foreign share, run_delay, busy before)
            for _ in range(RETIME_MAX_ATTEMPTS):
                busy = 0.0
                for _ in range(30):
                    busy = core_busy(core)
                    if busy < 0.2:
                        break
                attempts.append(solo_build(worktree, ready, core, env, lake_dirs) + (busy,))
                if attempts[-1][2] <= RETIME_FOREIGN_MAX:
                    break
            clean = [a for a in attempts if a[2] <= RETIME_FOREIGN_MAX]
            def took(a):
                m = dict(BUILT.findall(a[0])).get(ready)
                return seconds(m) if m is not None else float("inf")
            keep = clean[0] if clean else min(attempts, key=took)
            out, dt, foreign, delay, busy = keep
            k = attempts.index(keep) + 1
            with log_lock:
                with log.open("a") as w:
                    for i, a in enumerate(attempts, 1):
                        if a is not keep:      # no build output for a discarded run, so log_times never sees it
                            w.write(f"$ lake build {ready}   # D2447 discarded solo re-time {i}/{len(attempts)} on "
                                    f"core {core}: foreign CPU {a[2]:.1%} of {a[1]:.1f} s wall, run_delay "
                                    f"{a[3]:.2f} s\n")
                    w.write(f"$ lake build {ready}   # D740/D796/D993 solo re-time on idle A725 core {core} "
                            f"(busy {busy:.0%}; was {t:.1f} s on core {was}; D2447 attempt {k}/{len(attempts)}, "
                            f"foreign CPU {foreign:.1%}, run_delay {delay:.2f} s"
                            # reviewer-2 LOW-1: retries run with a warm page cache, so show every attempt's wall time
                            f"{'' if len(attempts) == 1 else '; walls ' + '/'.join(f'{a[1]:.1f}' for a in attempts) + ' s'}"
                            f"{'' if clean else '; EVERY attempt contended, kept the fastest'})\n")
                    w.write(out)
                placed[ready] = core
                new = log_times([log]).get(ready)
                results[ready] = (f"{ready} {a725_seconds(t, parts.get(was) == A725_PART):.1f} -> "
                                  f"{new if new is None else f'{new:.1f}'} A725-s on core {core} ({dt:.1f} s"
                                  f"{'' if len(attempts) == 1 else f', attempt {k}/{len(attempts)}'}"
                                  f"{'' if clean else ', all contended'})")
            with cond:
                done.add(ready)
                cond.notify_all()

    threads = [threading.Thread(target=worker, args=(c,)) for c in avail]
    for th in threads:
        th.start()
    for th in threads:
        th.join()
    return [results[m] for m, _ in to_retime if m in results]


def a725_seconds(t, on_a725):
    return t if on_a725 else t * X925_TO_A725_WORST


def c5_seconds(t, on_a725):
    """D977(c): C5 uses each row's time as measured on its core (X925 rows enter the sim at X925_SPEEDUP_MIN,
    not pre-multiplied by X925_TO_A725_WORST which stays for C4 only)."""
    return t if on_a725 else t * X925_SPEEDUP_MIN


def stored_times(worktree, extra_rows=()):
    """(c4_times, c5_times, keys) for each module's CURRENT build key. A row counts only if it is tagged (D579),
    names a land log in the land-owned log dir, that log has this module's Built line, and the stored value is that
    time converted for the recorded core (review #1: the store cannot be fed by hand). D977(a): for C5, an unchanged
    build key takes the best (lowest) recorded row across times.tsv + current land; C4 keeps the latest row."""
    keys, out_c4, out_c5 = trace_keys(worktree), {}, {}
    parts = core_parts()
    if parts is None:
        return out_c4, out_c5, keys
    logs = {}
    all_lines = (TIMES.read_text().splitlines() if TIMES.is_file() else []) + [r.rstrip("\n") for r in extra_rows]
    for line in all_lines:
        f = line.split("\t")
        if len(f) != 6 or f[3] != CORE_TAG or keys.get(f[0]) != f[1]:
            continue
        path = LAND_LOGS / f[4]
        if f[4] not in logs:
            logs[f[4]] = log_times([path]) if path.is_file() and "/" not in f[4] else {}
        t = logs[f[4]].get(f[0])
        on_a725 = parts.get(int(f[5])) == A725_PART
        if t is not None and abs(a725_seconds(t, on_a725) - float(f[2])) < 0.002:
            out_c4[f[0]] = float(f[2])
            v5 = c5_seconds(t, on_a725)
            prev = out_c5.get(f[0])
            if prev is None or v5 < prev:
                out_c5[f[0]] = v5
    return out_c4, out_c5, keys


INST_TOOL = Path(__file__).resolve().parent / "inst_values.lean"
D2049_TOOL = Path(__file__).resolve().parent / "d2049_witness.lean"


def instance_values(worktree, tree, v, facts):
    """C12, Lean half (D604): after the build, every definition of an instance module must have a literal-data
    value (inst_values.lean: literals, constructor applications, literal encodings, names without value
    arguments). The textual half (instance_check) cannot tell a constructor from a function; this can."""
    inst = sorted(m for m in tree.modules if tree.kind(m) == "instance")
    if not inst:
        facts["instance values (Lean)"] = "no instance modules"
        return
    t0 = time.monotonic()
    r = subprocess.run(["lake", "env", "lean", "--run", str(INST_TOOL), *inst], cwd=worktree,
                       capture_output=True, text=True)
    lines = r.stdout.splitlines()
    for line in lines:
        f = line.split("\t")
        if len(f) == 3:
            v["C12 instance"].append(f"{f[0]}: {f[1]}: {f[2]}")
    done = [l for l in lines if l.startswith("ok ")]
    if not done:
        v["C12 instance"].append(f"inst_values.lean did not finish (rc {r.returncode}): {r.stderr.strip()[:200]}")
    facts["instance values (Lean)"] = (f"{done[0][3:] if done else '?'} definition(s) in {len(inst)} module(s), "
                                       f"{time.monotonic() - t0:.1f} s")



D2049_TIMEOUT_S = 120
# D2438(3) (Doug, rule 4): d2049_witness.lean's per-row result cache (see its D2438(3) block). The salt is the
# checker's own bytes and the toolchain, so a changed checker or toolchain never reads old entries.
D2049_CACHE = LAND_DIR / "c17-cache"
# reviewer-2 conditions on the cache, as boss D2445 set them (the directory is writable by every agent's uid, so a
# forged entry is possible): (a) every hit is re-checked until BOTH this instant has passed AND 10 lands with cache
# counts are in lands.log; (b) after that, an exact random sample of D2049_VERIFY_SAMPLE hits per C17 run (a fresh
# seed each run) is re-checked. A mismatch is a C17 FAIL either way. Changing these: rule 4.
D2049_FULL_VERIFY_UNTIL = "2026-12-19T12:00:00Z"
D2049_FULL_VERIFY_LANDS = 10
D2049_VERIFY_SAMPLE = 5
LANDS_LOG = LAND_DIR.parent / "lands.log"

def d2049_full_verify():
    if time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()) < D2049_FULL_VERIFY_UNTIL:
        return True
    try:
        n = sum(1 for l in LANDS_LOG.read_text(errors="ignore").splitlines() if "c17cache=" in l)
    except OSError:
        return True
    return n < D2049_FULL_VERIFY_LANDS

def d2049_cache_args(worktree):
    tc = Path(worktree) / "lean-toolchain"
    if not tc.exists():          # not a checkout (test plants): run uncached, write nothing to the land store
        return []
    salt = hashlib.sha256(D2049_TOOL.read_bytes() + tc.read_bytes()).hexdigest()
    if d2049_full_verify():
        verify = ["--cache-verify"]
    else:
        verify = ["--cache-verify-sample", str(D2049_VERIFY_SAMPLE), "--cache-seed", os.urandom(8).hex()]
    return ["--cache", str(D2049_CACHE), "--cache-salt", salt] + verify

def d2049_cache_stat(stderr):
    for l in stderr.splitlines():          # totals over every C17 run of this land, for lands.log column 9
        if l.startswith("CACHE\t"):
            for kv in l.split("\t")[1:]:
                k, _, n = kv.partition("=")
                if n.isdigit():
                    LAND_RUN.setdefault("c17cache", collections.Counter())[k] += int(n)
    return next((l.replace("CACHE\t", "cache ").replace("\t", " ") for l in stderr.splitlines() if l.startswith("CACHE\t")), "")
def d2049_cited_legacy_check(old_text, new_text):
    """Enforce shrink-only ratchet on tools/d2049-cited-legacy.txt (burn-5 LOW on D2274(4))."""
    def _rows(t):
        return {ln.strip() for ln in t.splitlines() if ln.strip() and not ln.strip().startswith('#')}
    added = sorted(_rows(new_text) - _rows(old_text))
    return [f"CITED_LEGACY_ERR\t{k}\ttools/d2049-cited-legacy.txt is shrink-only (cannot add rows)" for k in added]

def d2049_cited_mods_for_scan(changed_paths, cited_text, tree_modules):
    """When tools/d2049-cited-mods.txt, d2049-baseline.tsv, or d2049-cited-legacy.txt changes,
    return all cited modules in tree_modules so untouched cited debt is scanned (burn-5 C1)."""
    if not any(p in {'tools/d2049-cited-mods.txt', 'tools/d2049-baseline.tsv', 'tools/d2049-cited-legacy.txt'}
               for p in changed_paths):
        return set()
    return {ln.strip() for ln in cited_text.splitlines()
            if ln.strip() and not ln.strip().startswith('#') and ln.strip() in tree_modules}


# reviewer-2 MED on isaw 7f5b649c1 (D2157 branch coverage; boss gate change): the registry has one
# joint witness per claim, so a claim whose other branch also needs a witness lists it in
# tools/d2049-coverage.tsv (the registry's 5 columns: claim, witness, joint, note, D2305 kind).
# Each coverage row is checked exactly as a registry row, by d2049_witness.lean on a swapped
# registry: pass j is the registry with each covered claim's row replaced by its j-th coverage row.
D2049_COVERAGE_KINDS = {"synthesized", "recorded-EL0+contract-system", "replay"}


def d2049_coverage_passes(reg_text, cov_text):
    """(errors, passes, covered claims): passes are registry texts, one per coverage depth."""
    rows = [ln for ln in reg_text.splitlines() if ln.strip() and not ln.strip().startswith("#")]
    keys = [ln.split("\t")[0].strip() for ln in rows]
    errs, per = [], {}
    for ln in cov_text.splitlines():
        s = ln.strip()
        if not s or s.startswith("#"):
            continue
        c = [x.strip() for x in ln.split("\t")]
        if len(c) != 5 or c[2] != "joint" or c[4] not in D2049_COVERAGE_KINDS:
            errs.append(f"COVERAGE_ERR\tmalformed row (5 columns, joint, a D2305 kind)\t{s[:160]}")
            continue
        if c[0] not in keys:
            errs.append(f"COVERAGE_ERR\t{c[0]}\tclaim has no registry row")
            continue
        per.setdefault(c[0], []).append("\t".join(c))
    depth = max((len(x) for x in per.values()), default=0)
    passes = []
    for j in range(depth):
        out = [per[k][j] if k in per and j < len(per[k]) else r for k, r in zip(keys, rows)]
        passes.append("\n".join(out) + "\n")
    return errs, passes, sorted(per)


def d2049_witness_check(worktree, base, tree, v, facts):
    """C17, D2049 witness ratchet (Doug D2189): every changed Release/Export module (and every module
    referenced by a changed tools/d2049-witnesses.tsv or tools/d2049-baseline.tsv row) must have a
    verified joint witness for every hypothesis-bearing theorem (or exist in the shrink-only
    tools/d2049-baseline.tsv).

    OPEN items (burn-5-3007 final audit, tracked for follow-up):
      - S1: Changed-file trigger only (a change to a Release/TwoRun dependency re-exported by an
        unchanged Export module is not re-checked here; needs transitive-import trigger or nightly
        full scan).
      - S2: Scope is IsaWitness/Release/Export/* only (does not yet cover ModelIface/*/Export/* or
        Cycle.Interface.CallContractV2 imported directly by CertiFFI).
      - S3: Citation ingestion (M1): downstream cited instances (e.g. CertiFFI claims.tsv) are not
        yet auto-ingested, so a generic witness covers any cited instance unless registered.
    """
    wt = Path(worktree)
    reg = wt / "tools" / "d2049-witnesses.tsv"
    bas = wt / "tools" / "d2049-baseline.tsv"
    alw = wt / "tools" / "d2049-allowlist.txt"
    cit = wt / "tools" / "d2049-cited-mods.txt"
    cleg = wt / "tools" / "d2049-cited-legacy.txt"
    if not (D2049_TOOL.exists() and reg.exists() and bas.exists()):
        facts["D2049 witness (Lean)"] = "tables absent (pre-D2189)"
        return
    if base == "ROOT":
        changed_paths = []
    else:
        changed_paths = git(worktree, "diff", "--name-only", base, "HEAD").splitlines()
    mod_set = {
        p[:-5].replace("/", ".")
        for p in changed_paths
        if p.startswith("IsaWitness/Release/Export/") and p.endswith(".lean") and (wt / p).exists()
    }
    # T2: if registry, baseline, or allowlist changed, also check modules of all registered rows and
    # any removed baseline rows so registry-only lands cannot admit an unverified witness.
    tables_changed = any(
        p in {"tools/d2049-witnesses.tsv", "tools/d2049-baseline.tsv", "tools/d2049-allowlist.txt",
              "tools/d2049-cited-mods.txt", "tools/d2049-cited-legacy.txt"}
        for p in changed_paths
    )
    allowlist_changed = "tools/d2049-allowlist.txt" in changed_paths
    changed_keys = []
    if tables_changed:
        old_base_text = ""
        old_reg_lines = set()
        if base != "ROOT":
            try:
                old_base_text = git(worktree, "show", f"{base}:tools/d2049-baseline.tsv")
            except Exception:
                old_base_text = ""
            try:
                old_reg_lines = set(git(worktree, "show", f"{base}:tools/d2049-witnesses.tsv").splitlines())
            except Exception:
                old_reg_lines = set()
        claim_to_mod = {}
        for src_text in [bas.read_text(), old_base_text]:
            for ln in src_text.splitlines():
                s = ln.strip()
                if not s or s.startswith("#"):
                    continue
                cols = s.split("\t")
                if len(cols) >= 2 and cols[1].strip() in tree.modules:
                    claim_to_mod[cols[0].strip()] = cols[1].strip()
        export_text_cache = None
        def find_export_decl_mods(short_name):
            nonlocal export_text_cache
            if export_text_cache is None:
                export_text_cache = {}
                for mname, mobj in tree.modules.items():
                    if mname.startswith("IsaWitness.Release.Export."):
                        try:
                            export_text_cache[mname] = mobj.path.read_text(errors="ignore")
                        except Exception:
                            pass
            pat = re.compile(r"\b(?:theorem|lemma|def|abbrev)\s+" + re.escape(short_name) + r"\b")
            return [mname for mname, txt in export_text_cache.items() if pat.search(txt)]
        for ln in reg.read_text().splitlines():
            s = ln.strip()
            if not s or s.startswith("#"):
                continue
            if not allowlist_changed and ln in old_reg_lines:
                continue
            cols = s.split("\t")
            changed_keys.append(cols[0].strip())
            key0 = cols[0].split("@")[0].strip()
            if key0 in claim_to_mod:
                mod_set.add(claim_to_mod[key0])
            else:
                # Fallback for namespace-mismatched Export modules (e.g. IscSealWitnessStart)
                for mname in find_export_decl_mods(key0.rsplit(".", 1)[-1]):
                    mod_set.add(mname)
            for tok in cols[:2]:
                base_name = tok.split("@")[0].strip()
                parts = base_name.split(".")
                for k in range(len(parts), 0, -1):
                    cand = ".".join(parts[:k])
                    if cand in tree.modules:
                        mod_set.add(cand)
                        break
        if base != "ROOT" and "tools/d2049-baseline.tsv" in changed_paths:
            new_lines = set(bas.read_text().splitlines())
            for ln in old_base_text.splitlines():
                s = ln.strip()
                if not s or s.startswith("#") or ln in new_lines:
                    continue
                cols = s.split("\t")
                if len(cols) >= 2 and cols[1].strip() in tree.modules:
                    mod_set.add(cols[1].strip())
    if base != "ROOT" and "tools/d2049-cited-legacy.txt" in changed_paths and cleg.exists():
        try:
            old_cleg_text = git(worktree, "show", f"{base}:tools/d2049-cited-legacy.txt")
        except Exception:
            old_cleg_text = None
        if old_cleg_text is not None:
            v["C17 d2049-witness"].extend(d2049_cited_legacy_check(old_cleg_text, cleg.read_text()))
    if cit.exists():
        mod_set |= d2049_cited_mods_for_scan(changed_paths, cit.read_text(), tree.modules)
    # Always include all witness modules referenced in tools/d2049-witnesses.tsv whenever C17 runs
    # (handles re-exported / namespace-mismatched claims like SvebCardKit -> SvebKit4 without brittle text matching).
    if mod_set and reg.exists():
        for ln in reg.read_text().splitlines():
            s_ln = ln.strip()
            if not s_ln or s_ln.startswith("#"):
                continue
            cols = s_ln.split("\t")
            if len(cols) < 2:
                continue
            wbase = cols[1].split("@")[0].strip()
            wparts = wbase.split(".")
            for k in range(len(wparts), 0, -1):
                cand = ".".join(wparts[:k])
                if cand in tree.modules:
                    mod_set.add(cand)
                    break
    mods = sorted(mod_set)
    if not mods:
        facts["D2049 witness (Lean)"] = "no changed Release/Export or registry modules"
        d2049_coverage_check(worktree, wt, tree, changed_paths, mod_set, reg, bas, alw, v, facts)
        d2049_witgen_gates(worktree, v, facts)
        return
    allow = []
    if alw.exists():
        allow = [ln.strip() for ln in alw.read_text().splitlines() if ln.strip() and not ln.strip().startswith("#")]
    cmd = ["lake", "env", "lean", "--run", str(D2049_TOOL),
           "--registry", str(reg), "--baseline", str(bas)] + d2049_cache_args(worktree)
    if allowlist_changed:
        cmd += ["--check-all-rows"]
    elif changed_keys:
        cmd += ["--check-keys", ",".join(changed_keys)]
    if allow:
        cmd += ["--allowlist", ",".join(allow)]
    if cit.exists():
        cited_mods = [ln.strip() for ln in cit.read_text().splitlines()
                      if ln.strip() and not ln.strip().startswith("#")]
        if cited_mods:
            cmd += ["--cited-mods", ",".join(cited_mods)]
        if cleg.exists():
            cleg_rows = [ln.strip() for ln in cleg.read_text().splitlines()
                         if ln.strip() and not ln.strip().startswith("#")]
            if cleg_rows:
                cmd += ["--cited-legacy-allow", ",".join(cleg_rows)]
    cmd += mods
    t0 = time.monotonic()
    try:
        r = subprocess.run(cmd, cwd=worktree, capture_output=True, text=True, timeout=D2049_TIMEOUT_S)
    except subprocess.TimeoutExpired:
        v["C17 d2049-witness"].append(f"d2049_witness.lean did not finish (timed out after {D2049_TIMEOUT_S} s)")
        facts["D2049 witness (Lean)"] = f"TIMEOUT ({D2049_TIMEOUT_S} s) in {len(mods)} module(s)"
        return
    lines = r.stdout.splitlines()
    for line in lines:
        if line.startswith("FAIL\t") or line.startswith("REGISTRY_ERR\t") or line.startswith("BASELINE_ERR\t"):
            v["C17 d2049-witness"].append(line)
    summ = [l for l in lines if l.startswith("SUMMARY\t")]
    if not summ:
        v["C17 d2049-witness"].append(f"d2049_witness.lean did not finish (rc {r.returncode}): {r.stderr.strip()[:200]}")
    facts["D2049 witness (Lean)"] = (f"{summ[0] if summ else '?'} in {len(mods)} module(s), {time.monotonic() - t0:.1f} s"
                                     f"{'; ' + d2049_cache_stat(r.stderr) if d2049_cache_stat(r.stderr) else ''}")
    d2049_coverage_check(worktree, wt, tree, changed_paths, mod_set, reg, bas, alw, v, facts)
    d2049_witgen_gates(worktree, v, facts)


def _owning_module(tree, name):
    parts = name.split("@")[0].strip().split(".")
    for k in range(len(parts), 0, -1):
        cand = ".".join(parts[:k])
        if cand in tree.modules:
            return cand
    return None


def _declaring_modules(tree, claim):
    """The modules that declare `claim` (namespace prefix of the module name, and a `theorem`
    of its last component in the text): a claim's own module, not an umbrella that imports it."""
    name = claim.split("@")[0].strip()
    ns, short = name.rsplit(".", 1)
    pat = re.compile(r"\b(?:theorem|lemma|def|abbrev)\s+" + re.escape(short) + r"\b")
    out = []
    for mname, mobj in tree.modules.items():
        if mname == ns or mname.startswith(ns + "."):
            try:
                raw = tree.text.get(mobj[1], "") if isinstance(mobj, tuple) else mobj.path.read_text(errors="ignore")
                text = raw.decode("utf-8", errors="ignore") if isinstance(raw, bytes) else raw
                if pat.search(text):
                    out.append(mname)
            except Exception:
                pass
    return out


def d2049_coverage_check(worktree, wt, tree, changed_paths, mod_set, reg, bas, alw, v, facts):
    """C17 coverage passes (see d2049_coverage_passes). Runs when tools/d2049-coverage.tsv exists
    and C17 ran, the coverage table changed, or a module a coverage row names changed or was
    deleted."""
    cov = wt / "tools" / "d2049-coverage.tsv"
    if not cov.exists():
        return
    errs, passes, claims = d2049_coverage_passes(reg.read_text() if reg.exists() else "",
                                                 cov.read_text())
    named = set()
    for ln in cov.read_text().splitlines():
        c = ln.split("\t")
        if len(c) >= 2:
            for tok in c[:2]:
                parts = tok.split("@")[0].strip().split(".")
                named |= {".".join(parts[:k]) for k in range(1, len(parts) + 1)}
    touched = {p[:-5].replace("/", ".") for p in changed_paths if p.endswith(".lean")}
    if not (mod_set or "tools/d2049-coverage.tsv" in changed_paths or touched & named):
        facts["D2049 coverage (Lean)"] = "coverage table and its modules unchanged"
        return
    for e in errs:
        v["C17 d2049-coverage"].append(e)
    if not passes:
        facts["D2049 coverage (Lean)"] = f"no coverage rows ({len(errs)} error(s))"
        return
    mods, claim_mods = set(), set()
    for ln in cov.read_text().splitlines():
        c = ln.split("\t")
        if len(c) >= 2:
            dm = _declaring_modules(tree, c[0])
            if not dm:
                v["C17 d2049-coverage"].append(
                    f"COVERAGE_ERR\t{c[0].strip()}\tno module in the tree declares the claim")
            mods.update(dm)
            claim_mods.update(dm)
            m = _owning_module(tree, c[1])
            if m is None:
                v["C17 d2049-coverage"].append(
                    f"COVERAGE_ERR\t{c[1].strip()}\tno module in the tree")
            else:
                mods.add(m)
    # the checker scans every theorem of a claim module: load the registry witness of each claim
    # that lives in a covered claim module (else its row reads "witness constant not found")
    for ln in (reg.read_text() if reg.exists() else "").splitlines():
        c = ln.split("\t")
        if len(c) >= 2 and not ln.strip().startswith("#"):
            if set(_declaring_modules(tree, c[0])) & claim_mods:
                m = _owning_module(tree, c[1])
                if m is not None:
                    mods.add(m)
    allow = []
    if alw.exists():
        allow = [ln.strip() for ln in alw.read_text().splitlines()
                 if ln.strip() and not ln.strip().startswith("#")]
    t0, summs = time.monotonic(), []
    with tempfile.TemporaryDirectory() as td:
        for j, text in enumerate(passes):
            pj = Path(td) / f"coverage-pass{j}.tsv"
            pj.write_text(text)
            cmd = ["lake", "env", "lean", "--run", str(D2049_TOOL), "--registry", str(pj),
                   "--baseline", str(bas), "--check-keys", ",".join(claims)] + d2049_cache_args(worktree)
            if allow:
                cmd += ["--allowlist", ",".join(allow)]
            cmd += sorted(mods)
            try:
                r = subprocess.run(cmd, cwd=worktree, capture_output=True, text=True,
                                   timeout=D2049_TIMEOUT_S)
            except subprocess.TimeoutExpired:
                v["C17 d2049-coverage"].append(
                    f"coverage pass {j}: d2049_witness.lean did not finish "
                    f"(timed out after {D2049_TIMEOUT_S} s)")
                continue
            lines = r.stdout.splitlines()
            for line in lines:
                if line.startswith(("FAIL\t", "REGISTRY_ERR\t", "BASELINE_ERR\t")):
                    v["C17 d2049-coverage"].append(f"pass {j}\t{line}")
            summ = [l for l in lines if l.startswith("SUMMARY\t")]
            if not summ:
                v["C17 d2049-coverage"].append(
                    f"coverage pass {j}: d2049_witness.lean did not finish "
                    f"(rc {r.returncode}): {r.stderr.strip()[:200]}")
            elif r.returncode != 0 and not any(l.startswith("FAIL\t") for l in lines):
                # reviewer-2 LOW-1 on cbf36b37d: a non-zero exit is a FAIL even with a SUMMARY
                v["C17 d2049-coverage"].append(
                    f"coverage pass {j}: d2049_witness.lean exited rc {r.returncode} with no FAIL "
                    f"line: {r.stderr.strip()[:200]}")
            summs.append((summ[0] if summ else "?") + (f" ({d2049_cache_stat(r.stderr)})" if d2049_cache_stat(r.stderr) else ""))
    facts["D2049 coverage (Lean)"] = (f"{len(claims)} claim(s), {len(passes)} pass(es): "
                                      f"{' | '.join(summs)}, {time.monotonic() - t0:.1f} s")

def d2049_witgen_gates(worktree, v, facts):
    """D2389 (Doug, rule 4): enforce tools/witgen/gate.py lint --all and purpose on every land."""
    wt = Path(worktree)
    gate = wt / "tools" / "witgen" / "gate.py"
    if not gate.exists():
        return
    t0 = time.monotonic()
    parts = []
    r_lint = subprocess.run([sys.executable, str(gate), "lint", "--all", str(wt)],
                            cwd=worktree, capture_output=True, text=True, timeout=60)
    lint_lines = r_lint.stdout.splitlines()
    for ln in lint_lines:
        if ln.startswith(("FAIL\t", "STALE\t")):
            v["C17 d2049-witgen-lint"].append(ln)
    lint_summ = [ln for ln in lint_lines if ln.startswith("SUMMARY\t")]
    if r_lint.returncode != 0 and not v["C17 d2049-witgen-lint"]:
        v["C17 d2049-witgen-lint"].append(
            f"gate.py lint --all exited rc {r_lint.returncode}: {(r_lint.stderr or r_lint.stdout).strip()[:200]}")
    parts.append(lint_summ[0] if lint_summ else f"lint rc={r_lint.returncode}")
    reg = wt / "tools" / "d2049-witnesses.tsv"
    purp = wt / "tools" / "witgen" / "purpose.tsv"
    if reg.exists() and purp.exists():
        r_purp = subprocess.run([sys.executable, str(gate), "purpose", str(reg), str(purp)],
                                cwd=worktree, capture_output=True, text=True, timeout=60)
        purp_lines = r_purp.stdout.splitlines()
        for ln in purp_lines:
            if ln.startswith("FAIL\t"):
                v["C17 d2049-witgen-purpose"].append(ln)
        purp_summ = [ln for ln in purp_lines if ln.startswith("SUMMARY\t")]
        if r_purp.returncode != 0 and not v["C17 d2049-witgen-purpose"]:
            v["C17 d2049-witgen-purpose"].append(
                f"gate.py purpose exited rc {r_purp.returncode}: {(r_purp.stderr or r_purp.stdout).strip()[:200]}")
        parts.append(purp_summ[0] if purp_summ else f"purpose rc={r_purp.returncode}")
    # reviewer-2 A6 condition: generated witgen modules (e.g. HeapW's private copies extracted from
    # LineCertS3) must match a fresh regeneration, so a source change cannot leave stale copies.
    regen = wt / "tools" / "witgen" / "regen.sh"
    if regen.exists():
        r_rg = subprocess.run(["bash", str(regen), "--check"], cwd=worktree, capture_output=True,
                              text=True, timeout=120)
        for ln in r_rg.stdout.splitlines():
            if ln.startswith("STALE"):
                v["C17 d2049-witgen-regen"].append(ln)
        if r_rg.returncode != 0 and not v["C17 d2049-witgen-regen"]:
            v["C17 d2049-witgen-regen"].append(
                f"regen.sh --check exited rc {r_rg.returncode}: "
                f"{(r_rg.stderr or r_rg.stdout).strip()[:200]}")
        parts.append(f"regen rc={r_rg.returncode}")
    facts["D2049 witgen lint+purpose+regen (D2389)"] = (
        f"{' | '.join(parts)}, {time.monotonic() - t0:.2f} s")


# D814 / D951 / D979 (Doug, rule 4 yes): C5 calibrated to measured wall under R3.29 (D977) row rules. Source:
# the D951 cold re-measure of rewrite cdb9221ca4 (02:53Z 2026-12-14, log cdb9221ca4-1797216860.log, rows in
# land-store/times-cold-d951.tsv): lake build wall 960.6 s minus 231.3 s of solo re-times = 729.3 s, against
# this simulator's 605.49 s on the same cold times under R3.29 rules (model included) -> factor 729.3 / 605.49
# = 1.2045 (was 1.0737 under old x2.3 rules). Re-calibrate after every cold re-measure.
COLD_WALL_S, COLD_SIM_S = 729.3, 605.49
COLD_CAL = COLD_WALL_S / COLD_SIM_S


def longest_paths(mods, deps, cost):
    finish, state = {}, {}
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
                stack.pop()
    return finish


def fifo_schedule(mods, deps, cost):
    """The C5 list schedule: FIFO ready queue on 10 X925 (x1.5) + 10 A725 cores, fast cores first (D579)."""
    users, waiting = collections.defaultdict(list), {m: len(set(deps[m])) for m in mods}
    for m in mods:
        for d in set(deps[m]):
            users[d].append(m)
    ready = collections.deque(sorted(m for m in mods if waiting[m] == 0))
    running, now, makespan = [], 0.0, 0.0
    free = [X925_SPEEDUP_MIN] * FAST_CORES + [1.0] * SLOW_CORES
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
    return makespan


def witness_exclusion(tree, shipped, roots, v, reg_text=None, bas_text=None, cov_text=None):
    """D2355 (Doug, rule 4): identify witness-only leaf modules excluded from C5 and enforce that no
    non-excluded shipped module imports one (nor uses a path/symlink trick under a witness prefix).
    Any offending witness module fails the land AND counts in C5."""
    def _tree_text(rel):
        if rel in tree.files and rel not in tree.links:
            return show(tree.repo, tree.ref, rel)
        return ""

    if reg_text is None:
        reg_text = _tree_text("tools/d2049-witnesses.tsv")
    if bas_text is None:
        bas_text = _tree_text("tools/d2049-baseline.tsv")
    if cov_text is None:
        cov_text = _tree_text("tools/d2049-coverage.tsv")

    claim_mods, wit_reg_mods = set(), set()
    for ln in reg_text.splitlines():
        s = ln.strip()
        if not s or s.startswith("#"):
            continue
        c = s.split("\t")
        if len(c) >= 2:
            m0 = _owning_module(tree, c[0])
            m1 = _owning_module(tree, c[1])
            if m0:
                claim_mods.add(m0)
            if m1:
                wit_reg_mods.add(m1)
    for ln in bas_text.splitlines():
        s = ln.strip()
        if not s or s.startswith("#"):
            continue
        c = s.split("\t")
        if len(c) >= 2 and c[1].strip() in tree.modules:
            claim_mods.add(c[1].strip())
    for ln in cov_text.splitlines():
        s = ln.strip()
        if not s or s.startswith("#"):
            continue
        c = s.split("\t")
        if len(c) >= 2:
            m1 = _owning_module(tree, c[1])
            if m1:
                wit_reg_mods.add(m1)

    # Path-trick check (D2355): symlinks under witness-only directories/prefixes are forbidden.
    for lp in sorted(tree.links):
        if lp.startswith(("IsaWitness/Release/Export/D2049/", "IsaWitness/Release/Export/Syn")):
            v["C5w witness-leaf"].append(f"{lp}: symlink under witness-only path is forbidden (D2355)")

    importers = {m: set() for m in shipped}
    for m in shipped:
        for d, _ in tree.imports[m]:
            if d in shipped:
                importers[d].add(m)

    tainted = set()
    named_wit = set()
    for m in sorted(shipped):
        if not m.startswith(WITNESS_PREFIXES):
            continue
        path = tree.modules[m][0]
        canonical = m.replace(".", "/") + ".lean"
        if path != canonical or path in tree.links:
            v["C5w witness-leaf"].append(f"{m}: non-canonical path {path} under witness-only prefix (D2355)")
            tainted.add(m)
            continue
        if m == SHIPPED_ROOT or m in claim_mods:
            v["C5w witness-leaf"].append(f"{m}: claimed/non-witness export under witness-only prefix (D2355)")
            tainted.add(m)
            continue
        named_wit.add(m)

    # Pure witness-only leaves registered in d2049-witnesses/coverage (outside D2049.*/Syn*)
    # plus helper modules in shipped whose ONLY importers are witness-only modules.
    wit_set = set(named_wit)
    for m in shipped - wit_set - tainted:
        if m in wit_reg_mods and m not in claim_mods and not importers[m]:
            wit_set.add(m)
    changed = True
    while changed:
        changed = False
        for m in shipped - wit_set - tainted:
            if m in roots or m in claim_mods:
                continue
            imps = importers[m]
            if imps and imps.issubset(wit_set):
                wit_set.add(m)
                changed = True

    # Leaf invariant (D2355): no non-excluded shipped module may import an excluded witness module.
    for m in sorted(shipped - wit_set):
        for d, _ in tree.imports[m]:
            if d in wit_set:
                v["C5w witness-leaf"].append(
                    f"{m} imports witness-only module {d} (excluded modules must be leaves w.r.t. the shipped cone, D2355)")
                tainted.add(d)

    # Transitive closure: if a tainted witness module stays in C5, any witness module it imports
    # is now imported by a C5 module and therefore also counts in C5.
    stack = list(tainted)
    while stack:
        cur = stack.pop()
        for d, _ in tree.imports.get(cur, ()):
            if d in wit_set and d not in tainted:
                tainted.add(d)
                stack.append(d)

    return wit_set - tainted


AXIOM_TOOL = Path(__file__).resolve().parent / "axiom_closure.lean"


def axiom_closure(worktree, tree, v, facts):
    """H1 (Doug D2588, charter H1): axiom closure of the shipped cone (Release.Signed, every *.Export.* module and
    their import closure). axiom_closure.lean walks every constant's type and value; any constant reaching a name
    other than propext, Classical.choice, Quot.sound is a violation. Fails closed: a part that does not print its
    `ok` line is a violation. If two modules of the cone declare the same name, the roots cannot be imported
    together: the roots are split by which of the two modules their import closure contains, each part is checked
    in its own process (parts run in parallel), and the conflict is reported as a fact."""
    cone, roots = shipped_cone(tree)
    if not roots:
        facts["H1 axiom closure"] = "no shipped cone (no Release.Signed, no *.Export.* module)"
        return
    t0 = time.monotonic()
    closure = {r: import_closure(tree, r) | {r} for r in roots}
    conflict_re = re.compile(r"import (\S+) failed, environment already contains '[^']*' from (\S+)")
    pending, results, conflicts, procs = [sorted(roots)], [], [], []

    def start(part):
        fh = tempfile.NamedTemporaryFile("w", suffix=".txt", prefix="h1-roots-", delete=False)
        fh.write("\n".join(part) + "\n"); fh.close()
        p = subprocess.Popen(["lake", "env", "lean", "--run", str(AXIOM_TOOL), fh.name], cwd=worktree,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        return (part, fh.name, p)

    while pending or procs:
        while pending and len(procs) < 3:
            procs.append(start(pending.pop()))
        part, name, p = procs.pop(0)
        out, err = p.communicate()
        os.unlink(name)
        lines = out.splitlines()
        conf = [l for l in lines if l.startswith("CONFLICT\t")]
        if p.returncode == 3 and conf:
            m = conflict_re.search(conf[0])
            a, b = (m.group(1), m.group(2)) if m else (None, None)
            with_b = [r for r in part if b in closure[r]]
            rest = [r for r in part if b not in closure[r]]
            conflicts.append(conf[0][9:])
            if not m or not with_b or not rest:
                v["H1 axiom-closure"].append(f"cannot split the import conflict: {conf[0][9:300]}")
                continue
            pending += [with_b, rest]
            continue
        v["H1 axiom-closure"] += [l[4:].replace("\t", ": ", 1).replace("\t", " reaches ", 1)
                                  for l in lines if l.startswith("BAD\t")]
        done = [l for l in lines if l.startswith("ok ")]
        if not done:
            v["H1 axiom-closure"].append(f"axiom_closure.lean did not finish (rc {p.returncode}): {err.strip()[:300]}")
        elif p.returncode != 0 and not any(l.startswith("BAD\t") for l in lines):
            v["H1 axiom-closure"].append(f"axiom_closure.lean exited rc {p.returncode}: {done[0]}")
        else:
            results.append(done[0][3:].split(";")[0])
    v["H1 axiom-closure"] = list(dict.fromkeys(v["H1 axiom-closure"]))
    facts["H1 axiom closure"] = (f"{len(results)} part(s) [{' | '.join(results)}]; {len(roots)} root(s), "
                                 f"{time.monotonic() - t0:.1f} s")
    if conflicts:
        facts["H1 import conflicts (report only)"] = "; ".join(c[:200] for c in conflicts[:3])


def budget_report(tree, times, c5_times=None):
    """Doug D2588: the C4/C5/C5w computations as plain report lines (data, no verdict)."""
    rv = collections.defaultdict(list)
    facts = budget_checks(tree, times, rv, c5_times)
    over = rv.get("C4 module-time", [])
    timed = [x for x in over if "no recorded build time" not in x]
    untimed = len(over) - len(timed)
    facts["module times (report only, D2588)"] = (f"{len(timed)} module(s) over {MODULE_MAX_S:.0f} A725-s"
                                                  + (f": {'; '.join(timed[:5])}" if timed else "")
                                                  + f"; {untimed} module(s) without a stored time")
    for k in ("C5 cold-budget", "C5w witness-cold-budget", "C5w witness-leaf"):
        if rv.get(k):
            facts[f"{k} (report only, D2588)"] = f"{len(rv[k])} finding(s): " + "; ".join(rv[k][:3]) + (" ..." if len(rv[k]) > 3 else "")
    return facts


def budget_checks(tree, times, v, c5_times=None, reg_text=None, bas_text=None, cov_text=None):
    """C4 on every built module (code and vendored model). C5 (D814) on our code only: the vendored Sail model is a
    prebuilt dependency, so the schedule starts with its oleans built (its modules cost 0); the simulated schedule
    is scaled by COLD_CAL to predict real wall seconds. D870 (Doug): C5 schedules only the shipped cone (Release.Signed
    and every *.Export.* module, with their imports); C4 still covers every module. D2355/D2356 (Doug): C5 excludes
    witness-only leaf modules (Release.Export.D2049.*, Release.Export.Syn*, and pure witness-only leaves/helpers),
    which are capped separately at WITNESS_COLD_MAX_S (300 s, C5w) with the same scaling/calibration."""
    allmods = sorted(tree.modules)
    missing = [m for m in allmods if m not in times]
    v["C4 module-time"] += [f"{m}: no recorded build time for its current build key" for m in missing]
    v["C4 module-time"] += [f"{m}: {times[m]:.1f} s > {MODULE_MAX_S:.0f} s" for m in allmods if times.get(m, 0) > MODULE_MAX_S]
    shipped, roots = shipped_cone(tree)
    shipped_all = set(shipped) if SHIPPED_ROOT in tree.modules else set(allmods)
    excluded = witness_exclusion(tree, shipped_all, roots, v, reg_text=reg_text, bas_text=bas_text, cov_text=cov_text)
    mods = sorted(shipped_all - excluded)
    t5 = times if c5_times is None else c5_times
    unshipped = sum(t5.get(m, 0.0) for m in allmods if m not in shipped_all and tree.kind(m) != "vendored-model")
    mod_set = set(mods)
    deps = {m: [d for d, _ in tree.imports[m] if d in mod_set] for m in mods}
    cost = {m: t5.get(m, 0.0) for m in mods}
    model = {m for m in mods if tree.kind(m) == "vendored-model"}
    cost5 = {m: 0.0 if m in model else cost[m] for m in mods}
    finish = longest_paths(mods, deps, cost5)
    critical = max(finish.values(), default=0.0)
    total, model_total = sum(cost5.values()), sum(cost[m] for m in model)
    sim = fifo_schedule(mods, deps, cost5)
    makespan = sim * COLD_CAL
    capacity = FAST_CORES * X925_SPEEDUP_MIN + SLOW_CORES
    for name, value in (("critical path (A725)", critical), (f"total / {capacity:g} A725-equivalent cores", total / capacity),
                        (f"calibrated schedule on {FAST_CORES} X925 + {SLOW_CORES} A725 cores", makespan)):
        if value > COLD_MAX_S:
            v["C5 cold-budget"].append(f"{name} {value:.0f} s > {COLD_MAX_S:.0f} s")
    # C5w (D2356): separate cold-build cap on the witness-only cone excluded from C5.
    wmods = sorted(excluded)
    wdeps = {m: [d for d, _ in tree.imports[m] if d in excluded] for m in wmods}
    wcost = {m: t5.get(m, 0.0) for m in wmods}
    wfinish = longest_paths(wmods, wdeps, wcost)
    wcrit = max(wfinish.values(), default=0.0)
    wtotal = sum(wcost.values())
    wsim = fifo_schedule(wmods, wdeps, wcost)
    wmakespan = wsim * COLD_CAL
    for name, value in (("witness critical path (A725)", wcrit),
                        (f"witness total / {capacity:g} A725-equivalent cores", wtotal / capacity),
                        (f"witness calibrated schedule on {FAST_CORES} X925 + {SLOW_CORES} A725 cores", wmakespan)):
        if value > WITNESS_COLD_MAX_S:
            v["C5w witness-cold-budget"].append(f"{name} {value:.0f} s > {WITNESS_COLD_MAX_S:.0f} s")
    end = max(finish, key=finish.get) if finish else None
    chain = []
    while end:
        chain.append(end)
        end = max(deps[end], key=lambda d: finish[d], default=None)
    every = [times.get(m, 0.0) for m in allmods]
    return {"modules with a time": len(allmods) - len(missing),
            "modules over 60 s": sum(1 for x in every if x > MODULE_MAX_S),
            "slowest module": f"{max(every, default=0):.1f} s",
            "C5 scope (D870/D2355)": f"{len(mods)} of {len(allmods)} modules shipped (excl. {len(wmods)} witness-only leaf mod(s)); "
                                     f"{unshipped:.0f} A725 core-s of our code outside shipped",
            "total build time": f"{total:.0f} A725 core-s shipped (vendored model, prebuilt for C5: {model_total:.0f} more)",
            f"total / {capacity:g} A725-equivalent cores": f"{total / capacity:.0f} s",
            "critical path": f"{critical:.0f} A725-s over {len(chain)} modules",
            "simulated cold build": f"{makespan:.0f} s (schedule {sim:.0f} s x calibration {COLD_CAL:.4f}, D814)",
            "C5w witness cone (D2355/D2356)": f"{len(wmods)} mod(s), {wtotal:.0f} A725 core-s, crit {wcrit:.0f} s, "
                                              f"simulated cold {wmakespan:.0f} s / {WITNESS_COLD_MAX_S:.0f} s "
                                              f"(schedule {wsim:.0f} s x {COLD_CAL:.4f})",
            "upper bound (any greedy schedule)": f"{(total / capacity + critical) * COLD_CAL:.0f} s",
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
    runs = generated_land(a.worktree, v)
    t2 = time.monotonic()
    facts["static checks"] = f"{t1 - t0:.2f} s; generators {t2 - t1:.2f} s ({runs} distinct command(s))"
    # D2441 (6) (Doug, rule 4): violations are only ever added, so a static/generator violation already fixes the
    # verdict at REJECTED: stop here instead of building. The violation list then holds the static ones only.
    if any(v.values()):
        facts["fail-fast (D2441)"] = "static/generator violation(s): build, D791 repair, C12 and H1 not run"
        facts["phase times"] = f"static={t1 - t0:.1f} generators={t2 - t1:.1f}"
        return report(v, facts, t0, f"land {git(a.worktree, 'rev-parse', '--short', 'HEAD').strip()}")
    sha = git(a.worktree, "rev-parse", "--short", "HEAD").strip()
    facts.update(land_build(a.worktree, sha, v, tree))
    t3 = time.monotonic()
    if not v["BUILD lake"]:
        fixed = land_repair(a.worktree, tree)
        facts["re-built in land (D791 repair)"] = ", ".join(fixed) if fixed else "none needed"
    t4 = time.monotonic()
    instance_values(a.worktree, tree, v, facts)
    t5 = time.monotonic()
    keys = trace_keys(a.worktree)
    v["BUILD not-built"] += [f"{m}: not built (no Lake trace)" for m in sorted(tree.modules) if m not in keys][:50]
    if v["BUILD lake"]:
        facts["H1 axiom closure"] = "not run (build failed)"
    else:
        axiom_closure(a.worktree, tree, v, facts)
    t6 = time.monotonic()
    # Doug D2588: module times and the cold-build estimate are reported as data; they never reject a land.
    times, c5_times, _ = stored_times(a.worktree, LAND_RUN.get("pending_rows", ()))
    facts.update(budget_report(tree, times, c5_times))
    # D2438(1): wall seconds per land phase; land.sh copies this line into column 9 of lands.log. A measurement only.
    facts["phase times"] = (f"static={t1 - t0:.1f} generators={t2 - t1:.1f} build={t3 - t2:.1f} repair={t4 - t3:.1f} "
                            f"C12inst={t5 - t4:.1f} H1axioms={t6 - t5:.1f} report={time.monotonic() - t6:.1f}")
    rc = report(v, facts, t0, f"land {sha}")
    # D1326: measured rows are data; write them whenever the build succeeded.
    if LAND_RUN.get("pending_rows") and not v["BUILD lake"]:
        with TIMES.open("a") as w:
            w.writelines(LAND_RUN["pending_rows"])
    return rc


if __name__ == "__main__":
    sys.exit(main())
