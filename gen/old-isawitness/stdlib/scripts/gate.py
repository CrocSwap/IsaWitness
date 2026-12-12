#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Crocodile Labs Inc.
# SPDX-License-Identifier: Apache-2.0
"""Build and check IsaWitness Std against its pinned model."""

import argparse
import csv
from concurrent.futures import ThreadPoolExecutor
import io
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
from functools import lru_cache
from time import monotonic

import compiled_memory
from ledger import inventory_additions, inventory_forms, validate
from liftability import check_ledger as check_liftability_ledger
from liftability import save_text, scan as scan_liftability, write_receipts as write_liftability_receipts
from lean_source import mask_noncode
from memory_boundary import source_findings as memory_source_findings
from package_layout import (DEPENDENCIES, MANIFEST, artifact_dir, check_config,
                            check_import, read_owners)


ROOT = Path(__file__).resolve().parents[1]
MODEL_LINK = ROOT / ".model"
MODEL = MODEL_LINK.resolve()
LIBRARY = "IsaWitness.Std"
TEST_LIBRARY = "IsaWitness.Tests"
MODEL_META = {"ArmCert.BuildTools.ExposedRepr", "ArmCert.BuildTools.ExposedHashable"}
SCAN_LIMIT_SECONDS = 60
AUDIT_LIMIT_SECONDS = 60
DRAW_LEAK_PRIME_SECONDS = 140
AUDIT_WORKERS = 2
FORBIDDEN_NAME = re.compile(
    r"certiffi|armcert(?:v1|proof|foundation|ctx|any|\b)|"
    r"gb10|linux|darwin|windowskernel|(?:^|[_\.])(?:os|deployment|programtemplate)(?:$|[_\.])|"
    r"cortex[_-]?[axrm]?\d|neoverse|applem[1-9]|snapdragon|raspberrypi|"
    r"secp256k1|ecdsa_sign|ed25519|fe[_-]?square|mimalloc|tiny[_-]?t0|"
    r"burn[-_][1-9]|wmm[-_][1-9]|/home/|/users/|/fleet/",
    re.IGNORECASE,
)
FORBIDDEN_PROOF = re.compile(
    r"\b(?:axiom|sorry|admit|unsafe|native_decide|bv_decide|ofReduceBool|skipKernelTC|implemented_by)\b|"
    r"@\[\s*extern\b"
)
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")


def is_namespace(name, namespace):
    return name == namespace or name.startswith(namespace + ".")


def module_path(name, suffix):
    if not NAME.fullmatch(name):
        raise ValueError(f"unsupported module name {name!r}")
    return Path(*name.split(".")).with_suffix(suffix)


def verified_model():
    sources = {}
    for line in (ROOT / "model-sources.sha256").read_text().splitlines():
        digest, entry = line.split("  ", 1)
        path = Path(entry)
        target = MODEL / path
        if path.is_absolute() or ".." in path.parts or path in sources or target.resolve() != target:
            raise ValueError(f"invalid model pin {entry!r}")
        if not re.fullmatch("[a-f0-9]{64}", digest) or sha256(target.read_bytes()).hexdigest() != digest:
            raise ValueError(f"pinned model source changed: {entry}")
        sources[path] = digest
    optional_build_dirs = {".lake"}
    actual = {path.relative_to(MODEL) for path in MODEL.rglob("*.lean")
              if not optional_build_dirs.intersection(path.relative_to(MODEL).parts)}
    if actual != {path for path in sources if path.suffix == ".lean"}:
        raise ValueError("materialized model Lean source set differs from its pin")
    required = {module_path(name, ".lean") for name in MODEL_META | {"ArmFull", "Sail"}}
    if not required.issubset(actual):
        raise ValueError("required model modules are absent from the pin")
    return sources


def check_lake_config():
    check_config(ROOT, read_owners())


def package_sources():
    modules = {}
    tree = ROOT / "IsaWitness"
    paths = sorted(tree.rglob("*"))
    if tree.is_symlink() or any(path.is_symlink() for path in paths):
        raise ValueError("stdlib sources must not use symbolic links")
    for path in (path for path in paths if path.suffix == ".lean" and path.is_file()):
        relative = path.relative_to(ROOT)
        name = ".".join(relative.with_suffix("").parts)
        if path.resolve() != path or not (is_namespace(name, LIBRARY) or name.startswith(TEST_LIBRARY + ".")):
            raise ValueError(f"source is outside the standard-library module tree: {relative}")
        module_path(name, ".lean")
        modules[name] = path
    if LIBRARY not in modules:
        raise ValueError("missing standard-library root")
    owners = read_owners()
    if modules.keys() != owners.keys():
        missing = sorted(modules.keys() - owners.keys())
        stale = sorted(owners.keys() - modules.keys())
        raise ValueError(f"module ownership mismatch: missing {missing}, stale {stale}")
    return modules


def classify(name, modules, model_paths, core):
    if name in modules:
        return "stdlib"
    path = module_path(name, ".lean")
    if path in model_paths:
        if name in MODEL_META:
            return "model-meta"
        if any(is_namespace(name, family) for family in ("ArmFull", "Sail")):
            return "model"
    if any(is_namespace(name, family) for family in ("Init", "Lean", "Std")):
        if (core / module_path(name, ".olean")).is_file():
            return "core"
    raise ValueError(f"module lies outside the import boundary: {name}")


def lean_runtime(args):
    if args[:3] == ("lake", "env", "lean"):
        return ("lake", "env", sys.executable, "-B", "scripts/package_layout.py",
                "--lean", "--", *args[3:])
    return args


def command(*args, capture=False, timeout=None):
    return subprocess.run(lean_runtime(args), cwd=ROOT, check=True, text=True, env=BUILD_ENV,
                          stdout=subprocess.PIPE if capture else None, timeout=timeout).stdout


def source_check(modules, classify_module, timeout=None):
    owners = read_owners()
    imports = json.loads(command("lean", "-j1", "-M12288", "--deps-json",
                                 *modules.values(), capture=True, timeout=timeout))["imports"]
    if len(imports) != len(modules):
        raise ValueError("Lean did not return a header for every source file")
    for (name, path), header in zip(modules.items(), imports, strict=True):
        if header["errors"] or not header["result"]:
            raise ValueError(f"invalid import header in {name}: {header['errors']}")
        if not header["result"]["isModule"]:
            raise ValueError(f"{name} is missing its required module header")
        for item in header["result"]["imports"]:
            imported = item["module"]
            if is_namespace(name, LIBRARY) and is_namespace(imported, TEST_LIBRARY):
                raise ValueError(f"stdlib module imports a test: {name} -> {imported}")
            check_import(owners, name, imported)
            if classify_module(imported) == "model-meta":
                raise ValueError(f"{name} directly imports model build tooling")
        source = path.read_text()
        code = mask_noncode(source)
        if bad := FORBIDDEN_NAME.search(code):
            line = source.count("\n", 0, bad.start()) + 1
            raise ValueError(f"{path.relative_to(ROOT)}:{line}: forbidden name {bad.group(0)!r}")
        if bad := FORBIDDEN_PROOF.search(code):
            line = source.count("\n", 0, bad.start()) + 1
            raise ValueError(f"{path.relative_to(ROOT)}:{line}: forbidden proof construct {bad.group(0)!r}")


def compiled_check(rows, classify_module, core):
    owners = read_owners()
    providers = {
        "model": MODEL / ".lake/build/lib/lean",
        "model-meta": MODEL / ".lake/build/lib/lean",
        "core": core,
    }
    by_name = {row["module"]: row for row in rows}
    if not rows or len(rows) != len(by_name):
        raise ValueError("missing or duplicate compiled module records")
    for row in rows:
        name = row["module"]
        group = classify_module(name)
        if group == "stdlib" and not row["split"]:
            raise ValueError(f"{name} was compiled without the required module header")
        provider = ROOT / artifact_dir(owners[name]) if group == "stdlib" else providers[group]
        expected = provider / module_path(name, ".olean")
        actual = Path(row["path"])
        if not actual.is_absolute():
            actual = ROOT / actual
        if actual.resolve() != expected or not expected.is_file():
            raise ValueError(f"{name} resolves outside its pinned provider")
        for edge in row["imports"]:
            imported = edge["module"]
            if imported not in by_name:
                raise ValueError(f"missing compiled import {name} -> {imported}")
            if classify_module(imported) == "model-meta" and not (
                group == "model" and edge["meta"]
            ):
                raise ValueError(f"unapproved compiled model-tooling edge {name} -> {imported}")


def transparency_check(result, modules, declaration_count):
    if result["declarations"] != declaration_count:
        raise ValueError("TRANSPARENCY scope differs from the raw-body axiom scope")
    seen = set()
    failures = []
    for row in result["checked"]:
        name = row["name"]
        if row["module"] not in modules or name in seen:
            raise ValueError(f"TRANSPARENCY returned an out-of-scope or duplicate declaration: {name}")
        seen.add(name)
        if row["error"]:
            failures.append(f"{name}: {row['error']}")
        if row["offending_constants"]:
            failures.append(f"{name}: {', '.join(row['offending_constants'])}")
    if failures:
        raise ValueError("TRANSPARENCY check failed\n" + "\n".join(failures))
    return len(seen)


def audit_scope(base, modules, theorems):
    if base is None:
        return None
    prefix = command("git", "rev-parse", "--show-prefix", capture=True).strip()
    head = command("git", "rev-parse", "HEAD", capture=True).strip()
    command("git", "merge-base", "--is-ancestor", base, head)
    paths = command("git", "diff", "--name-only", "--no-renames", "-z", base, head,
                    "--", ".", capture=True).split("\0")
    changed = {name.removeprefix(prefix) for name in paths if name.startswith(prefix)}
    if (changed & {"model-sources.sha256", "lean-toolchain", "lakefile.lean", MANIFEST}
            or any(path.startswith("packages/") for path in changed)):
        return None
    old = command("git", "show", f"{base}:{prefix}forms.tsv", capture=True)
    previous = {row["form"]: row for row in csv.DictReader(io.StringIO(old), delimiter="\t")}
    current = list(csv.DictReader((ROOT / "forms.tsv").open(), delimiter="\t"))
    changed_links = {row["theorem"] for row in current if row["theorem"] in theorems
                     and any(row.get(field) != previous.get(row["form"], {}).get(field)
                             for field in ("theorem", "status", "residual"))}
    edited_modules = {name for name, path in modules.items() if str(path.relative_to(ROOT)) in changed}
    return edited_modules, changed_links


def write_names(path, names):
    path.write_text("".join(name + "\n" for name in sorted(names)))


def module_cache_keys(closure, modules, model, scripts=("Inspect.lean", "Transparency.lean")):
    rows = {row["module"]: row for row in closure}
    policy = sha256()
    for script in scripts:
        policy.update((ROOT / "scripts" / script).read_bytes())
    for path, digest in sorted(model.items()):
        policy.update(str(path).encode())
        policy.update(digest.encode())
    policy.update((ROOT / "lean-toolchain").read_bytes())
    policy_digest = policy.hexdigest()

    @lru_cache(maxsize=None)
    def fingerprint(name):
        if name not in modules:
            return policy_digest
        node = rows[name]
        path = (ROOT / node["path"]).resolve()
        value = sha256()
        value.update(policy_digest.encode())
        value.update(name.encode())
        for suffix in ("", ".server", ".private"):
            artifact = Path(str(path) + suffix)
            if artifact.is_file():
                with artifact.open("rb") as stream:
                    while block := stream.read(1024 * 1024):
                        value.update(block)
        for imported in sorted({edge["module"] for edge in node["imports"]}):
            value.update(imported.encode())
            value.update(fingerprint(imported).encode())
        return value.hexdigest()

    return {name: fingerprint(name) for name in modules}


def cached_results(directory, keys):
    passed = {}
    for name, key in keys.items():
        try:
            data = json.loads((directory / f"{key}.json").read_text())
        except (OSError, ValueError):
            continue
        if isinstance(data, dict) and data.get("module") == name and data.get("key") == key and data.get("status") == "PASS":
            passed[name] = data
    return passed


def write_cache(directory, keys, declaration_counts, transparent):
    directory.mkdir(parents=True, exist_ok=True)
    count = {}
    for entry in transparent.get("checked", []):
        count[entry["module"]] = count.get(entry["module"], 0) + 1
    for name, declarations in declaration_counts.items():
        key = keys[name]
        data = {"module": name, "key": key, "status": "PASS",
                "declarations": declarations, "form_specs": count.get(name, 0)}
        with tempfile.NamedTemporaryFile(mode="w", dir=directory, delete=False) as temp:
            json.dump(data, temp, separators=(",", ":"))
            saved = Path(temp.name)
        saved.replace(directory / f"{key}.json")


def stable_artifacts(closure):
    snapshots = {}
    for row in closure:
        path = ROOT / row["path"]
        for suffix in ("", ".server", ".private"):
            artifact = Path(str(path) + suffix)
            try:
                stat = artifact.stat()
            except FileNotFoundError:
                if not suffix:
                    raise
                continue
            snapshots[artifact] = (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)
    return snapshots


def shard_modules(assessed, closure):
    sizes = {row["module"]: (ROOT / row["path"]).stat().st_size
             for row in closure if row["module"] in assessed}
    workers = min(AUDIT_WORKERS, len(assessed))
    batches = [[] for _ in range(workers)]
    loads = [0] * workers
    for name in sorted(assessed, key=lambda name: (-sizes[name], name)):
        index = loads.index(min(loads))
        batches[index].append(name)
        loads[index] += max(1, sizes[name])
    return batches


def reject_axioms(result):
    rejected = set(result["rejected"])
    if rejected:
        raise ValueError(f"raw declaration bodies reach forbidden axioms: {', '.join(sorted(rejected))}")


def audit_command(*args, timeout):
    with subprocess.Popen(lean_runtime(args), cwd=ROOT, env=BUILD_ENV, start_new_session=True) as process:
        try:
            status = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            raise
        if status:
            raise subprocess.CalledProcessError(status, args)


def run_audit(directory, names, forms_file, theorems, pending, changed_links, closure, modules,
              scope, inventory=None):
    started = monotonic()
    deadline = started + AUDIT_LIMIT_SECONDS

    def remaining():
        seconds = deadline - monotonic()
        if seconds <= 0:
            raise ValueError(f"stdlib proof audit exceeded {AUDIT_LIMIT_SECONDS} seconds")
        return seconds

    ledger = directory / "audit-ledger"
    if inventory is None:
        write_names(ledger, theorems)
        report = directory / "audit-inventory.json"
        audit_command("lake", "env", "lean", "-j1", "-M12288", "--run", "scripts/Inspect.lean",
                "audit-inventory", names, forms_file, ledger, report, timeout=remaining())
        inventory = json.loads(report.read_text())
        reject_axioms(inventory)
        if inventory["missing_forms"]:
            raise ValueError(f"decode roots missing from compiled model: {inventory['missing_forms']}")
        owners = inventory["ledger_owners"]
        missing = theorems.keys() - owners.keys()
        if missing or not set(owners.values()).issubset(modules):
            raise ValueError(f"ledger theorem ownership mismatch; absent: {', '.join(sorted(missing))}")
    assessed = pending | {inventory["ledger_owners"][name] for name in changed_links}

    def audit_shard(entry):
        index, batch = entry
        roots = directory / f"audit-roots-{index}"
        report = directory / f"audit-rows-{index}.json"
        write_names(roots, batch)
        audit_command("lake", "env", "lean", "-j1", "-M12288", "--run", "scripts/Inspect.lean",
                "audit-shard", roots, report, timeout=remaining())
        result = json.loads(report.read_text())
        reject_axioms(result)
        counts = result["counts"]
        if set(counts) != set(batch) or any(type(count) is not int or count < 0 for count in counts.values()):
            raise ValueError("raw-body audit omitted or miscounted a submitted module")
        return counts

    def audit_transparency():
        assessed_file = directory / "audit-transparency-modules"
        write_names(assessed_file, assessed)
        report = directory / "audit-transparency.json"
        audit_command("lake", "env", "lean", "-j1", "-M12288", "--run",
                      "scripts/Transparency.lean", assessed_file, report, timeout=remaining())
        return json.loads(report.read_text())

    counts = {}
    transparent = {"checked": []}
    batches = shard_modules(assessed, closure)
    if batches:
        with ThreadPoolExecutor(max_workers=AUDIT_WORKERS) as pool:
            transparency_task = None
            if LIBRARY + ".Schema" in modules:
                transparency_task = pool.submit(audit_transparency)
            for result in pool.map(audit_shard, enumerate(batches)):
                counts.update(result)
            if transparency_task is not None:
                transparent = transparency_task.result()
                checked = transparency_check(transparent, assessed, sum(counts.values()))
                print(f"TRANSPARENCY gate passed on {checked} audited FormSpec declaration(s).", flush=True)
    remaining()
    label = "Scoped" if scope is not None else "Full"
    print(f"{label} proof audit covered {len(assessed)} modules in {monotonic() - started:.2f}s.", flush=True)
    return counts, transparent, inventory


def compiled_model_key(closure):
    rows = {row["module"]: row for row in closure}
    pending = ["ArmFull"]
    visited = set()
    provider = []
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        node = rows[name]
        pending.extend(edge["module"] for edge in node["imports"])
        path = (ROOT / node["path"]).resolve()
        if not path.is_relative_to(MODEL):
            continue
        for suffix in ("", ".server", ".private"):
            file = Path(str(path) + suffix)
            if file.is_file():
                with file.open("rb") as stream:
                    digest = file_digest(stream, "sha256").hexdigest()
                provider.append((str(file.relative_to(MODEL)), digest))
    if not provider:
        raise ValueError("no compiled ArmFull model providers")
    manifest = (ROOT / "model-sources.sha256").read_bytes()
    toolchain = (ROOT / "lean-toolchain").read_bytes()
    return sha256(json.dumps(sorted(provider)).encode() + b"\0" + manifest + b"\0" + toolchain).hexdigest()


def draw_leak_key(model_key):
    paths = ("scripts/draw_leak_gate.py", "scripts/draw-leak-allow.tsv",
             "tools/census/DrawLeakScan.lean", "tools/census/draw_leak_summary.py")
    policy = [(name, sha256((ROOT / name).read_bytes()).hexdigest()) for name in paths]
    return sha256(json.dumps([model_key, policy]).encode()).hexdigest()


def valid_draw_leak_verdict(verdict):
    return (isinstance(verdict, dict) and verdict.get("status") == "PASS"
            and type(verdict.get("new_groups")) is int and verdict["new_groups"] == 0
            and all(type(verdict.get(field)) is int and verdict[field] >= 0
                    for field in ("named_groups", "collapsed_groups"))
            and all(isinstance(verdict.get(field), str) and re.fullmatch("[0-9a-f]{64}", verdict[field])
                    for field in ("scan_sha256", "summary_sha256")))


def draw_leak_verdict_digest(verdict):
    return sha256(json.dumps(verdict, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def load_draw_leak_receipt(cache, key):
    path = cache / "draw-leak" / (key + ".json")
    try:
        receipt = json.loads(path.read_text())
    except (OSError, ValueError):
        return None
    if not isinstance(receipt, dict) or receipt.get("key") != key:
        return None
    verdict = receipt.get("verdict")
    if not valid_draw_leak_verdict(verdict) or receipt.get("sha256") != draw_leak_verdict_digest(verdict):
        return None
    return verdict


def check_draw_leak_receipt(model_key, cache):
    key = draw_leak_key(model_key)
    verdict = load_draw_leak_receipt(cache, key)
    if verdict is None:
        raise ValueError(f"missing exact DRAW-LEAK receipt {key}; prime the frozen model with "
                         f"scripts/gate.py --prime-draw-leak-cache --audit-cache {cache}")
    print(f"DRAW-LEAK cached PASS ({verdict['named_groups']} named groups, "
          f"{verdict['collapsed_groups']} collapsed warnings).", flush=True)


def prime_draw_leak(closure, directory, cache):
    key = draw_leak_key(compiled_model_key(closure))
    if load_draw_leak_receipt(cache, key) is not None:
        print(f"DRAW-LEAK receipt {key} already matches the frozen model.", flush=True)
        return
    before = stable_artifacts(closure)
    report = directory / "draw-leak-verdict.json"
    audit_command("python3", "-B", "scripts/draw_leak_gate.py",
                  "--scan", directory / "draw-leak.tsv", "--summary", directory / "summary.tsv",
                  "--progress-log", directory / "draw-leak.log", "--verdict", report,
                  timeout=DRAW_LEAK_PRIME_SECONDS)
    verdict = json.loads(report.read_text())
    if not valid_draw_leak_verdict(verdict):
        raise ValueError("DRAW-LEAK returned an invalid or failing verdict")
    if stable_artifacts(closure) != before or draw_leak_key(compiled_model_key(closure)) != key:
        raise ValueError("pinned model or DRAW-LEAK inputs changed during the scan")
    path = cache / "draw-leak" / (key + ".json")
    path.parent.mkdir(parents=True, exist_ok=True)
    receipt = {"key": key, "verdict": verdict, "sha256": draw_leak_verdict_digest(verdict)}
    save_text(path, lambda stream: json.dump(receipt, stream))
    print(f"Recorded exact DRAW-LEAK receipt {key}.", flush=True)


def query_draw_graph(directory, model_key, cache, timeout):
    graph = directory / "query-draw-model.tsv"
    script = ROOT / "scripts" / "QueryDraw.lean"
    key = sha256(model_key.encode() + b"\0" + script.read_bytes()).hexdigest()
    path = cache / "model" / (key + ".json") if cache is not None else None
    if path is not None:
        try:
            receipt = json.loads(path.read_text())
        except (OSError, ValueError):
            receipt = None
        if isinstance(receipt, dict) and receipt.get("key") == key and isinstance(receipt.get("graph"), str):
            content = receipt["graph"]
            if sha256(content.encode()).hexdigest() == receipt.get("sha256"):
                graph.write_text(content)
                return graph, None
    audit_command("lake", "env", "lean", "-j1", "-M12288", "--run", script,
                  "--write-model-graph", graph, timeout=timeout())
    if path is None:
        return graph, None
    content = graph.read_text()
    receipt = {"key": key, "graph": content, "sha256": sha256(content.encode()).hexdigest()}
    return graph, (path, receipt)


def query_draw_check(directory, closure, modules, cache, fingerprints, timeout, model_key=None):
    cached = cached_results(cache, fingerprints)
    pending = set(modules) - cached.keys()
    if not pending:
        print(f"QUERY-DRAW gate passed ({len(cached)} exact module receipts).", flush=True)
        return {}, None
    names, report = (directory / name for name in ("query-draw-modules", "query-draw.tsv"))
    if model_key is None:
        model_key = compiled_model_key(closure)
    graph, graph_receipt = query_draw_graph(directory, model_key, cache, timeout)
    write_names(names, pending)
    audit_command("lake", "env", "lean", "-j1", "-M12288", "--run", ROOT / "scripts" / "QueryDraw.lean",
                  "--compiled-roots", names, ROOT / "scripts" / "query-draw-allow.tsv",
                  report, graph, timeout=timeout())
    with report.open() as stream:
        rows = csv.DictReader(stream, delimiter="\t")
        if rows.fieldnames != ["decl", "module", "where", "predicate", "modelFn", "drawsDirect", "verdict"]:
            raise ValueError("QUERY-DRAW returned an invalid report header")
        for row in rows:
            if (None in row or any(value in (None, "") for value in row.values())
                    or row["module"] not in pending
                    or row["where"] not in {"hyp", "concl"}
                    or row["verdict"] not in {"ok-proved", "ok-allowlisted"}):
                raise ValueError(f"QUERY-DRAW returned an invalid or failing row: {row}")
    print(f"QUERY-DRAW audited {len(pending)} stale module roots and reused {len(cached)} receipts.", flush=True)
    keys = {name: fingerprints[name] for name in pending} if cache is not None else {}
    return keys, graph_receipt


def check_memory_sources(modules, selected):
    errors = []
    for module in selected:
        path = modules[module]
        for line, symbol in memory_source_findings(path):
            errors.append(f"{path.relative_to(ROOT)}:{line}: sequential memory reference {symbol}")
    if errors:
        raise ValueError("FORM MEMORY BOUNDARY failed\n" + "\n".join(errors))


def digest_sources(modules):
    return {name: sha256(path.read_bytes()).hexdigest() for name, path in modules.items()}


# Exclude environment-driven search-path overrides. Lake supplies the approved paths.
BUILD_ENV = {name: value for name, value in os.environ.items()
             if name not in {"LEAN_PATH", "LEAN_SRC_PATH", "LAKE_ARTIFACT_CACHE"}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    build_mode = parser.add_mutually_exclusive_group()
    build_mode.add_argument("--fresh", action="store_true", help="clean only stdlib outputs before building")
    build_mode.add_argument("--check-layout", action="store_true",
                            help="check source ownership and package imports without building")
    build_mode.add_argument("--audit-base", help="audit changed declarations relative to the verified integration tip")
    build_mode.add_argument("--prime-audit-cache", action="store_true",
                            help="preflight the release audit in bounded batches before normal land runs")
    build_mode.add_argument("--prime-draw-leak-cache", action="store_true",
                            help="verify and cache the frozen model's DRAW-LEAK result without a Std build")
    parser.add_argument("--audit-cache", type=Path)
    build_mode.add_argument("--refresh-liftability", action="store_true",
                            help="write the compiled liftability column into forms.tsv")
    args = parser.parse_args()
    if (args.audit_base or args.prime_audit_cache or args.prime_draw_leak_cache) and args.audit_cache is None:
        parser.error("incremental audit and receipt priming require --audit-cache")
    try:
        check_lake_config()
        model = verified_model()
        if args.check_layout:
            sources = package_sources()
            core = Path(command("lean", "--print-prefix", capture=True).strip()).resolve() / "lib/lean"
            source_check(sources, lambda name: classify(name, sources, model, core),
                         timeout=SCAN_LIMIT_SECONDS)
            print(f"Package ownership and import boundaries passed for {len(sources)} sources.")
            return 0
        if args.prime_draw_leak_cache:
            core = Path(command("lean", "--print-prefix", capture=True).strip()).resolve() / "lib/lean"
            command("lake", "--no-build", "build", "IsaWitnessModel/ArmFull", "IsaWitnessModel/Sail")
            with tempfile.TemporaryDirectory(prefix="isawitness-draw-leak-") as scratch:
                directory = Path(scratch)
                roots, report = directory / "roots", directory / "closure.json"
                write_names(roots, ("ArmFull",))
                command("lake", "env", "lean", "-j1", "-M12288", "--run", "scripts/Inspect.lean",
                        "closure", roots, report, timeout=SCAN_LIMIT_SECONDS)
                closure = json.loads(report.read_text())
                compiled_check(closure, lambda name: classify(name, {}, model, core), core)
                prime_draw_leak(closure, directory, args.audit_cache)
            return 0
        forms = inventory_forms(MODEL / "instruction-inventory.json",
                                model[Path("instruction-inventory.json")])
        forms += inventory_additions(ROOT / "inventory-additions.tsv", forms)
        command("python3", "-B", "tools/gen_inventory.py", "--verify")
        ledger = ROOT / "forms.tsv"
        ledger_digest = sha256(ledger.read_bytes()).hexdigest()
        theorems = validate(ledger, forms, allow_missing_liftability=args.refresh_liftability)
        sources = package_sources()
        source_digests = digest_sources(sources)
        modules = {name: path for name, path in sources.items() if is_namespace(name, LIBRARY)}
        scope = audit_scope(args.audit_base, modules, theorems)
        if args.prime_audit_cache:
            scope = (set(), set())
        core = Path(command("lean", "--print-prefix", capture=True).strip()).resolve() / "lib/lean"
        def classify_module(name):
            return classify(name, modules, model, core)

        scan_started = monotonic()
        source_check(sources, lambda name: classify(name, sources, model, core), timeout=SCAN_LIMIT_SECONDS)
        form_space = {name for name in modules if is_namespace(name, LIBRARY + ".Forms")}
        check_memory_sources(modules, sorted(form_space))
        source_seconds = monotonic() - scan_started
        print(f"Boundary source scan passed on {len(sources)} module(s) in {source_seconds:.2f}s.", flush=True)
        command("lake", "update")
        command("lake", "--no-build", "build", "IsaWitnessModel/ArmFull", "IsaWitnessModel/Sail")
        if args.fresh:
            for package in ("IsaWitnessStd", *(f"IsaWitnessStd{owner}" for owner in DEPENDENCIES)):
                command("lake", "clean", package)
        started = monotonic()
        command("lake", "build")
        build_seconds = monotonic() - started
        scan_deadline = monotonic() + SCAN_LIMIT_SECONDS - source_seconds

        def scan_remaining():
            remaining = scan_deadline - monotonic()
            if remaining <= 0:
                raise ValueError(f"stdlib scan exceeded {SCAN_LIMIT_SECONDS} seconds")
            return remaining

        def scan_mark(stage):
            remaining = scan_deadline - monotonic()
            elapsed = SCAN_LIMIT_SECONDS - remaining
            print(f"Boundary {stage}: {elapsed:.2f}s elapsed, {max(0, remaining):.2f}s remaining.",
                  flush=True)

        with tempfile.TemporaryDirectory(prefix="isawitness-gate-") as scratch:
            directory = Path(scratch)
            names, forms_file, report = (directory / name for name in ("modules", "forms", "report.json"))
            names.write_text("\n".join(modules) + "\n")
            forms_file.write_text("".join("ArmFull.Functions." + form + "\n" for form in forms))

            def inspect(*inputs):
                command("lake", "env", "lean", "-j1", "-M12288", "--run",
                        "scripts/Inspect.lean", *inputs, report, timeout=scan_remaining())
                return json.loads(report.read_text())

            closure = inspect("closure", names)
            compiled_check(closure, classify_module, core)
            artifacts = stable_artifacts(closure)
            scan_mark("provider closure")
            query_cache = args.audit_cache / "query-draw" if args.audit_cache is not None else None
            lift_cache = args.audit_cache / "liftability" if args.audit_cache is not None else None
            memory_cache = args.audit_cache / "compiled-memory" if args.audit_cache is not None else None
            query_policy = ("QueryDraw.lean", "query-draw-allow.tsv")
            fingerprints = (module_cache_keys(closure, modules, model, query_policy)
                            if query_cache is not None else {})
            scan_mark("compiled fingerprints")
            selected_forms, memory_receipts = compiled_memory.check(
                directory, modules, theorems, ROOT, audit_command, scan_remaining, memory_cache, fingerprints)
            if not form_space.issubset(selected_forms) or not selected_forms.issubset(modules):
                raise ValueError("compiled form ownership inventory disagreement")
            check_memory_sources(modules, sorted(selected_forms - form_space))
            scan_mark("compiled memory")
            model_key = compiled_model_key(closure) if args.audit_base is not None else None
            if model_key is not None:
                scan_mark("compiled model identity")
            query_keys, graph_receipt = query_draw_check(
                directory, closure, modules, query_cache, fingerprints, scan_remaining, model_key)
            scan_mark("QueryDraw")
            if args.audit_base is not None:
                check_draw_leak_receipt(model_key, args.audit_cache)
                scan_mark("DRAW-LEAK")
            liftability, lift_receipts = scan_liftability(
                directory, modules, theorems, ROOT, audit_command, scan_remaining, lift_cache, fingerprints,
                check_projections=not args.refresh_liftability)
            scan_mark("liftability")
            if (stable_artifacts(closure) != artifacts or digest_sources(package_sources()) != source_digests
                    or MODEL_LINK.resolve() != MODEL or sha256(ledger.read_bytes()).hexdigest() != ledger_digest):
                raise ValueError("sources, ledger, or artifacts changed during the liftability scan")
            new_links = scope[1] if scope is not None else set(theorems)
            report = ROOT / ".lake" / "form-liftability.json"
            projection_hidden = [
                "Agreement on the upper bits of Z0 through Z31 beyond UserView.vlow",
                "Agreement on execution level and ELR cells outside the active PC projection",
                "Agreement on SPSR cells outside the active NZCV projection",
            ]
            save_text(report, lambda stream: json.dump(
                {"projection_agreement_beyond_user_view": projection_hidden, "forms": liftability},
                stream, indent=2))
            scan_remaining()
            check_liftability_ledger(ledger, liftability, new_links, refresh=args.refresh_liftability)
            if args.refresh_liftability:
                return 0
            if scope is None:
                batches = [set(modules)]
                changed_links = set()
            else:
                edited, changed_links = scope
                keys = module_cache_keys(closure, modules, model)
                cached = cached_results(args.audit_cache, keys)
                stale = sorted(set(modules) - cached.keys())
                batches = [set(stale) | edited]
                if args.prime_audit_cache:
                    batch_size = 72
                    batches = [set(stale[offset:offset + batch_size])
                               for offset in range(0, len(stale), batch_size)] or [set()]
            scan_remaining()
            count = 0
            inventory = None
            for batch in batches:
                counts, transparent, inventory = run_audit(
                    directory, names, forms_file, theorems, batch, changed_links,
                    closure, modules, scope, inventory)
                count += sum(counts.values())
                if stable_artifacts(closure) != artifacts:
                    raise ValueError("compiled providers changed during the proof audit")
                if digest_sources(package_sources()) != source_digests or MODEL_LINK.resolve() != MODEL:
                    raise ValueError("provider or sources changed during the proof audit")
                if scope is not None:
                    write_cache(args.audit_cache, keys, counts, transparent)
            if graph_receipt is not None:
                path, receipt = graph_receipt
                path.parent.mkdir(parents=True, exist_ok=True)
                save_text(path, lambda stream: json.dump(receipt, stream, separators=(",", ":")))
            if query_keys:
                write_cache(query_cache, query_keys, dict.fromkeys(query_keys, 0), {"checked": []})
            if memory_cache is not None:
                compiled_memory.write_receipts(memory_cache, memory_receipts)
            if lift_cache is not None:
                write_liftability_receipts(lift_cache, lift_receipts)
            if scope is not None:
                refreshed = cached_results(args.audit_cache, keys)
                if set(refreshed) != set(modules):
                    raise ValueError("scoped audit left modules without matching compiled receipts")
                paid_modules = sum(len(batch) for batch in batches)
                reuse = max(0, len(refreshed) - paid_modules)
                print(f"Exact audit receipts cover {len(refreshed)} modules, including {reuse} previously cached.")

        if digest_sources(package_sources()) != source_digests or sha256(ledger.read_bytes()).hexdigest() != ledger_digest:
            raise ValueError("stdlib sources or forms ledger changed during the gate")
        if MODEL_LINK.resolve() != MODEL:
            raise ValueError("model provider changed during the gate")
        print(f"PASS: {len(modules)} stdlib modules, {len(closure)} compiled providers, "
              f"{count} raw declaration bodies, {len(forms)} forms, {len(theorems)} theorem links.")
        print(f"{'Fresh stdlib' if args.fresh else 'Incremental'} Lake build: {build_seconds:.2f} s")
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError, subprocess.TimeoutExpired) as error:
        print(f"gate: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
