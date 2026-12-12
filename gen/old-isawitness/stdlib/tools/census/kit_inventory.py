#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Reconcile canonical Kit commands with the outputs of a compiled Std and Chip build."""

import argparse
from collections import Counter, defaultdict
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

STDLIB = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(STDLIB / "scripts"))
from lean_source import mask_noncode


command_names = (
    "drive_spec", "drive_interface", "pure_interface", "skeleton_interface",
    "derive_model_interface", "derive_model_view", "derive_interface_guards",
    "derive_interface_updates", "derive_memory_leaf_interfaces",
    "source_success_projection_frame", "source_projection_frame", "source_footprint_frame",
    "source_no_return", "source_no_user", "exception_tail_frame", "exception_tail_success_frame",
    "exception_no_user", "read_congr", "expose_walk_loops",
    "#prop_gen", "#prop_gen_slice", "#prop_gen_stage", "#cs_gen", "#cs_gen_slice", "#cs_gen_stage", "#mk_gen", "#btt_gen", "#btt_gen_stage",
)
commands = re.compile(
    r"(?m)^([ \t]*)(?:(?:set_option[^\n]*\bin)[ \t]+)*("
    + "|".join(map(re.escape, sorted(command_names, key=len, reverse=True)))
    + r")[ \t]+([^\n]*)"
)


def source_inventory(repo):
    with (repo / "stdlib/module-owners.tsv").open() as f:
        owners = {r["module"]: r["package"] for r in csv.DictReader(f, delimiter="\t")}
    rows = []
    for package_dir in ("stdlib", "chip"):
        for path in sorted((repo / package_dir / "IsaWitness").rglob("*.lean")):
            module = ".".join(path.relative_to(repo / package_dir).with_suffix("").parts)
            if package_dir == "stdlib" and module not in owners:
                continue
            source = mask_noncode(path.read_text())
            for match in commands.finditer(source):
                if match[3].lstrip().startswith("$"):
                    continue  # An antiquotation in a command macro, not an invocation.
                rows.append((owners.get(module, "Chip"), module, source.count("\n", 0, match.start()) + 1,
                             match[2], match[3].strip()))
    return [dict(zip(("package", "module", "line", "command", "arguments"), row)) for row in rows]


# The file containing the syntax registration. Local closure aliases expand
# into the canonical calculus in Kit.Closure.Core.
REGISTRATIONS = {
    "#btt_gen": "UserView.BttKeep",
    "#btt_gen_stage": "UserView.BttKeep",
    "#cs_gen": "Kit.Closure.CSKeep",
    "#cs_gen_slice": "Kit.Closure.CSKeep",
    "#cs_gen_stage": "Kit.Closure.CSKeep",
    "#mk_gen": "Kit.Closure.MKKeep",
    "#prop_gen": "Kit.Closure.Core",
    "#prop_gen_slice": "Kit.Closure.Core",
    "#prop_gen_stage": "Kit.Closure.Core",
    "drive_interface": "Kit.Pilot.Driver",
    "drive_spec": "Kit.Pilot.Driver",
    "exception_no_user": "Kit.Tools.NoUser",
    "exception_tail_frame": "Kit.Tools.ProjectionFrame",
    "exception_tail_success_frame": "Kit.Tools.ProjectionFrame",
    "expose_walk_loops": "Kit.Tools.WalkLoops",
    "read_congr": "Kit.Tools.ReadCongr",
    "source_footprint_frame": "Kit.Tools.FootprintProjection",
    "source_no_return": "Kit.Tools.NoReturn",
    "source_no_user": "Kit.Tools.NoUser",
    "source_projection_frame": "Kit.Tools.ProjectionFrame",
    "source_success_projection_frame": "Kit.Tools.ProjectionFrame",
}

def check_registrations(repo, commands):
    # Match a syntax declaration on one line or with its grammar on the next.
    tokens = "|".join(re.escape(command) for command in sorted(commands, key=len, reverse=True))
    pattern = re.compile(
        r'(?m)^[ \t]*(?:(?:scoped|local|private|public)[ \t]+)*(?:macro|syntax|elab)\b'
        r'[^"\n]*(?:\n[ \t]+)?"(' + tokens + r')[ \t]+"'
    )
    evidence = defaultdict(set)
    std = repo / "stdlib/IsaWitness/Std"
    for source in std.rglob("*.lean"):
        module = ".".join(source.relative_to(std).with_suffix("").parts)
        for match in pattern.finditer(source.read_text()):
            evidence[match[1]].add(module)
    unrecognized = commands - REGISTRATIONS.keys()
    if unrecognized:
        raise ValueError(f"Kit commands without registered audit coverage: {sorted(unrecognized)}")
    records = []
    for command in sorted(commands):
        expected = REGISTRATIONS[command]
        if evidence[command] != {expected}:
            raise ValueError(f"{command}: expected {expected}, found {sorted(evidence[command])}")
        records.append((command, "IsaWitness.Std." + expected))
    return dict(records)


csv.field_size_limit(16 * 1024 * 1024)
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
CS_PREFIX = "IsaWitness.Std.Kit.Closure.CS.CsAuto."
CS_PROPERTY = "IsaWitness.Std.Kit.Closure.CS.CsKeep"
MK_PREFIX = "IsaWitness.Std.Kit.Closure.MK.MkAuto"
MK_PROPERTY = "IsaWitness.Std.Kit.Closure.MK.MemKeep"
BTT_PREFIX = "IsaWitness.Std.UserView.Btt.BttAuto"
BTT_PROPERTY = "IsaWitness.Std.UserView.Btt.BttKeep"
BTT_MODULE = "IsaWitness.Std.UserView.BttKeep"
BTT_REPLACEMENTS = {
    "Hint_Branch": "hint_Branch",
    "BranchTo": "branchTo",
    "BranchToAddr": "branchToAddr",
    "BXWritePC": "bxWritePC",
    "BranchWritePC": "branchWritePC",
    "execute_aarch64_instrs_branch_unconditional_immediate": "branchImm",
    "execute_aarch64_instrs_branch_unconditional_register": "branchReg",
}
IDENT = re.compile(r"[^\s,():]+")
PROBE = re.compile(
    r"^info: ([^:]+\.lean):(\d+):\d+: #prop_gen(?:_stage)? (.+): proved (\d+); failed (\d+)$",
    re.M,
)

def read(path):
    with Path(path).open(newline="") as source:
        return list(csv.DictReader(source, delimiter="\t"))

def user_name(name):
    return re.sub(r"^_private\..+?\.\d+\.", "", name)

def name_matches(full, query):
    actual = user_name(full)
    query = user_name(query)
    return actual == query or actual.endswith("." + query)

def axioms_ok(row):
    return set(filter(None, row["checked_axioms"].split(","))) <= STANDARD

def refs(row, field="type_references"):
    return set(row[field].split(","))

def module_of(log_path):
    p = log_path.split("/")
    return ".".join(p[len(p)-1-p[::-1].index("IsaWitness"):])[:-len(".lean")]

def closure_diagnostics(path):
    seen = defaultdict(set)
    for source, line, label, proved, failed in PROBE.findall(Path(path).read_text()):
        seen[(module_of(source), int(line))].add((label, int(proved), int(failed)))
    return seen

def row_for_output(by_module, module, name, kind):
    matches = [row for row in by_module[module]
               if row["kind"] == kind and name_matches(row["declaration"], name)]
    if len(matches) != 1:
        raise ValueError(f"{name} ({kind}) has {len(matches)} native matches")
    return matches[0]

def require_used(proof, *lnames, field="conclusion_references"):
    used = refs(proof, field)
    for name in lnames:
        if not any(name_matches(n, name) for n in used):
            raise ValueError(f"{proof['declaration']} does not refer to {name}")

def verify_stages(native, expected):
    got = defaultdict(list)
    for r in native:
        if r["module"].startswith("IsaWitness.Std.Choice.Kept.S") and r["declaration"].startswith(CS_PREFIX):
            got[r["declaration"].removeprefix(CS_PREFIX)].append(r)
    want = {r["model"]: (int(r["stage"]), int(r["part"])) for r in expected}
    assert len(want) == len(expected)
    if got.keys() != want.keys():
        raise ValueError(f"stage declarations differ: {len(want.keys() - got.keys())} missing, "
                         f"{len(got.keys() - want.keys())} extra")
    counts = Counter()
    for model, (stage, part) in want.items():
        [r] = got[model]
        module = f"IsaWitness.Std.Choice.Kept.S{stage:02d}P{part:02d}"
        assert r["module"] == module and r["kind"] == "theorem" and axioms_ok(r), (model, r)
        require_used(r, model, CS_PROPERTY)
        counts[(stage, part)] += 1
    return counts

def verify_closure_totals(source, native, diagnostics):
    reported = Counter()
    for row in source:
        module, line, command, arguments = (row[x] for x in ("module", "line", "command", "arguments"))
        if row["package"] == "Tests" or command not in {"#prop_gen", "#prop_gen_slice", "#cs_gen", "#cs_gen_slice", "#mk_gen", "#btt_gen", "#btt_gen_stage"}:
            continue
        words = IDENT.findall(arguments)
        if command in {"#cs_gen", "#cs_gen_slice"}:
            prefix = CS_PREFIX.removesuffix(".")
            property_name = CS_PROPERTY
        elif command == "#mk_gen":
            prefix, property_name = MK_PREFIX, MK_PROPERTY
        elif command.startswith("#btt_gen"):
            prefix, property_name = BTT_PREFIX, BTT_PROPERTY
        else:
            property_name, prefix = words[1:3]
        [(_, proved, _)] = diagnostics[(module, int(line))]
        reported[(module, property_name, prefix)] += proved
    actual = Counter()
    by_module = defaultdict(list)
    for row in native:
        if row["kind"] == "theorem":
            by_module[row["module"]].append(row)
    substitutes = []
    for (module, property_name, prefix), count in reported.items():
        marker = f".{prefix}."
        for row in by_module[module]:
            qualified = "." + user_name(row["declaration"])
            if marker not in qualified:
                continue
            original = qualified.split(marker, 1)[1]
            if not original.startswith("ArmFull.Functions."):
                continue
            if not axioms_ok(row):
                raise ValueError(f"unchecked closure proof {row['declaration']}")
            if (module, prefix, refs(row)) == (BTT_MODULE, BTT_PREFIX, {"True"}):
                leaf = original.removeprefix("ArmFull.Functions.")
                replacement = "IsaWitness.Std.UserView.Btt.BP." + BTT_REPLACEMENTS[leaf]
                witness = row_for_output(by_module, module, replacement, "theorem")
                if not axioms_ok(witness):
                    raise ValueError(f"unchecked conditional proof {replacement}")
                require_used(witness, original, property_name)
                require_used(witness, "Ne", "BranchType_RESET", field="premise_references")
                substitutes.append((original, row["declaration"], replacement))
                continue
            require_used(row, original, property_name)
            actual[(module, property_name, prefix)] += 1
        recorded = actual[(module, property_name, prefix)]
        if recorded != count:
            raise ValueError(f"{module}/{prefix}: {count} reported, {recorded} kernel proofs")
    if len(substitutes) != len(BTT_REPLACEMENTS):
        raise ValueError("the BTI skip sentinels differ from the checked conditional witnesses")
    return sum(actual.values()), sorted(substitutes)


def verify_invocation(row, by_module, stages, diagnostics):
    module, line, command, body = (row[x] for x in ("module", "line", "command", "arguments"))
    line = int(line)
    words = IDENT.findall(body)
    if command.startswith("#"):
        matches = diagnostics.get((module, line), ())
        if len(matches) != 1:
            raise ValueError(f"expected one compiled generator diagnostic, got {len(matches)}")
        [(label, proved, failed)] = matches
        if failed or label.split()[0] != words[0]:
            raise ValueError(f"unexpected diagnostic {label} with {failed} failed")
        if command == "#cs_gen_stage":
            shard = tuple(map(int, words[-2:]))
            if proved != stages.get(shard) or not module.endswith(f"S{shard[0]:02d}P{shard[1]:02d}"):
                raise ValueError(f"stage {shard} count {proved} disagrees with compiled ownership")
        return [f"{label}: {proved} proved"], proved

    def theorem(name):
        r = row_for_output(by_module, module, name, "theorem")
        if not axioms_ok(r):
            raise ValueError(f"{r['declaration']} has unchecked axioms: {r['checked_axioms']}")
        return r

    if command in {"drive_spec", "drive_interface"}:
        defn = row_for_output(by_module, module, words[0], "definition")
        eq = theorem(words[1])
        require_used(eq, "Eq", defn["declaration"])
        thms = [eq]
        if command == "drive_interface":
            thms.append(theorem(words[2]))
        return [r["declaration"] for r in thms], len(thms)
    if command == "expose_walk_loops":
        (model, alias, stem) = words
        assert alias == "as"
        r = theorem(stem + "_source")
        require_used(r, "Eq", model)
        return [r["declaration"]], 1

    r = theorem(words[0])
    expected = {
        "source_projection_frame": "ObservationFrame.Preserves",
        "source_footprint_frame": "ObservationFrame.Preserves",
        "source_success_projection_frame": "SuccessFrame.Preserves",
        "exception_tail_success_frame": "SuccessFrame.Preserves",
        "exception_tail_frame": "ObservationFrame.Preserves",
        "source_no_return": "NeverReturns",
    }
    if command in expected:
        require_used(r, expected[command])
    elif command in {"source_no_user", "exception_no_user"}:
        property_name = "NoUserBut" if "allowing" in words else "NoUser"
        if not any(name_matches(name, prop) for name in refs(r, "conclusion_references")
                   for prop in (property_name, property_name + "E")):
            raise ValueError(f"{r['declaration']} has no compiled no-user property")
    elif command == "read_congr":
        require_used(r, "OkCongr")
        if "writes" in words:
            val = theorem(words[0] + "_val")
            require_used(val, "Eq")
            return [r["declaration"], val["declaration"]], 2
    return [r["declaration"]], 1


def module_artifacts(root, rows):
    view = root / "stdlib/.lake/std-artifacts"
    chip = root / "chip/.lake/build/lib/lean"
    modules = {row["module"]: row["package"] for row in rows}
    for module, package in sorted(modules.items()):
        olean = (chip if package == "Chip" else view) / Path(*module.split(".")).with_suffix(".olean")
        if not olean.is_file():
            raise ValueError(f"missing native artifact {olean}")
        parts = [olean, Path(str(olean) + ".server"), Path(str(olean) + ".private")]
        yield [module, *(str(p) for p in parts if p.is_file())]


def shard_dependencies(root, log, stage_counts):
    planned = {
        (int(stage), int(part)): {tuple(map(int, link.split("."))) for link in entries.split()}
        for stage, part, entries in re.findall(r"^shard (\d+) (\d+):([ .\d]*)$", log, re.M)
    }
    if planned.keys() != stage_counts.keys():
        raise ValueError("dependency plan does not cover the compiled shards")
    view = root / "stdlib/.lake/std-artifacts/IsaWitness/Std/Choice/Kept"
    shard_name = re.compile(r"IsaWitness\.Std\.Choice\.Kept\.S(\d+)P(\d+)")
    for (stage, part), dependencies in planned.items():
        artifact = view / f"S{stage:02d}P{part:02d}.ilean"
        imports = json.loads(artifact.read_text())["directImports"]
        actual = {
            tuple(map(int, match.groups())) for name, *_ in imports
            if (match := shard_name.fullmatch(name))
        }
        if actual != dependencies:
            raise ValueError(f"compiled imports disagree with stage plan in {artifact.stem}")


def run_lean(root, artifacts, path, args=(), env=None):
    command = ["lean", "-M12288", "-j1"]
    if args:
        command.append("--run")
    result = subprocess.run([*command, str(path), *map(str, args)], cwd=root / "chip",
                            env={**os.environ, "LEAN_PATH": artifacts, **(env or {})},
                            capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(f"{path.name} failed:\n{result.stdout}{result.stderr}")
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="path for the native coverage ledger")
    args = parser.parse_args()
    root = STDLIB.parent
    audited = [row for row in source_inventory(root) if row["package"] != "Tests"]
    commands = {row["command"] for row in audited}
    if not commands:
        raise ValueError("no canonical Kit commands were found")
    registrations = check_registrations(root, commands)
    tools = Path(__file__).parent
    lake_env = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=root / "chip", text=True)
    artifacts = os.pathsep.join((str(STDLIB / ".lake/std-artifacts"), lake_env.strip()))
    with tempfile.TemporaryDirectory(prefix="kit-inventory-") as tmp:
        scratch = Path(tmp)
        manifest = scratch / "modules.tsv"
        with manifest.open("w", newline="") as source:
            csv.writer(source, delimiter="\t", lineterminator="\n").writerows(module_artifacts(root, audited))
        replay = scratch / "lake-replay.log"
        with replay.open("w") as log:
            result = subprocess.run(["lake", "--no-ansi", "--no-build", "-v", "--log-level=info",
                                     "build", "@IsaWitnessStd", "@IsaWitnessChip"],
                                    cwd=root / "chip", stdout=log, stderr=subprocess.STDOUT)
        if result.returncode:
            tail = "\n".join(replay.read_text().splitlines()[-12:])
            raise RuntimeError(f"default artifacts are stale or unavailable:\n{tail}")
        native = scratch / "native.tsv"
        print(run_lean(root, artifacts, tools / "KitNativeInventory.lean", (manifest, native)).strip())
        stages = scratch / "stages.tsv"
        stage_log = run_lean(root, artifacts, tools / "KitStageInventory.lean",
                             env={"ISAW_KIT_STAGE_INVENTORY": str(stages)})
        declarations = read(native)
        by_module = defaultdict(list)
        for row in declarations:
            by_module[row["module"]].append(row)
        plan = verify_stages(declarations, read(stages))
        shard_dependencies(root, stage_log, plan)
        diagnostics = closure_diagnostics(replay)
        closure_proofs, substitutes = verify_closure_totals(audited, declarations, diagnostics)
        coverage = []
        tally = Counter()
        failures = []
        for row in audited:
            package, module, line, command = (row[field] for field in ("package", "module", "line", "command"))
            producer = registrations[command]
            try:
                evidence, count = verify_invocation(row, by_module, plan, diagnostics)
            except ValueError as exc:
                coverage.append((package, module, line, command, producer, "review", 0, str(exc)))
                failures.append(f"{module}:{line}: {exc}")
            else:
                coverage.append((package, module, line, command, producer, "checked", count, ", ".join(evidence)))
                tally[command] += count
        for model, marker, witness in substitutes:
            evidence = f"{model} uses {witness}; {marker} marks the conditional root"
            coverage.append(("UserView", BTT_MODULE, "", "conditional branch proof",
                             "IsaWitness.Std.UserView.BttKeep", "conditional", 1, evidence))
        if failures:
            raise ValueError("native Kit coverage gaps:\n" + "\n".join(failures))
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="kit-ledger-", dir=args.output.parent) as temp:
            destination = Path(temp) / args.output.name
            with destination.open("w", newline="") as output:
                writer = csv.writer(output, delimiter="\t", lineterminator="\n")
                writer.writerow(("package", "module", "line", "command", "producer", "status", "checked", "evidence"))
                writer.writerows(coverage)
            destination.replace(args.output)
        print(f"{len(audited)} commands, {len(registrations)} producer registrations, "
              f"{sum(tally.values())} emitted proofs and {len(substitutes)} conditional witnesses")
        print(f"{sum(plan.values())} staged proofs in {len(plan)} modules and "
              f"{closure_proofs} additional closure proofs")


if __name__ == "__main__":
    main()
