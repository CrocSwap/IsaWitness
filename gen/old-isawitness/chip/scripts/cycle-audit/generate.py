#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate and check GB10 reached-Safe pairs and global-Safe controls."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

SCRIPT = Path(__file__).resolve().parent
CHIP = SCRIPT.parents[1]
STD = CHIP.parent / "stdlib"
sys.path.insert(0, str(STD / "tools"))

from gen_cycle_pure_control import matches_group, release_witnesses
from gen_cycle_scalar_fp_lookup import ARITH, RULES, premise

LEAK = STD / "IsaWitness/Std/Leak"
PURE_GROUPS = ("integer", "vector", "special", "float-move", "conditional")
AUDITED = ("pureEntryGuardOnly", "branchControl")
IDLE_ENTRY = "fun _ s1 _ => Register.SPESampleInFlight.get s1.regs = false"

def namespace_imports(witnesses):
    """Find the bundle and implementation modules that define each witness namespace."""
    directory = STD / "IsaWitness/Std/Forms"
    imports = {witness.rsplit(".", 1)[0]: set() for witness in witnesses}
    for path in directory.rglob("*.lean"):
        parts = []
        tokens = re.findall(r"^(namespace|end)\s+([\w.]+)\s*$", path.read_text(), re.M)
        mod = ".".join(path.relative_to(STD).with_suffix("").parts)
        for command, name in tokens:
            names = name.split(".")
            if command == "namespace":
                parts.extend(names)
                scope = ".".join(parts)
                if scope in imports:
                    imports[scope].add(mod)
            elif parts[-len(names):] == names:
                del parts[-len(names):]
    for scope, modules in imports.items():
        if (STD / (scope.replace(".", "/") + ".lean")).exists():
            modules.add(scope)
        if not modules:
            raise ValueError(f"no implementation module found for {scope}")
    return imports


def branch_entries():
    source = (LEAK / "CycleBranchRelease.lean").read_text()
    pattern = (r"theorem Branch_(\w+)_formStepSoundOn .*?\n"
               r"    FormStepSoundOn .*?\n      \((.*?)\) := by")
    entries = {}
    for name, entry in re.findall(pattern, source, re.S):
        terms = " ".join(entry.split())
        entries[name] = re.sub(r"\b(Compare|Indirect|BitTest)\.", r"Forms.Branch.\1.", terms)
    if len(entries) != 10:
        raise ValueError("the branch audit expects ten release entries")
    return entries


def fields(namespace):
    name = namespace.split(".")[-1]
    if name in {"AddpScalar", "CmgeZeroScalar", "DupVector", "DupScalar", "DupGeneral",
                "InsVector", "InsGeneral", "Umov", "Smov", "UshrScalar"}:
        field = ("size := 3" if name in {"AddpScalar", "CmgeZeroScalar"}
                 else "immh := 8" if name == "UshrScalar" else "imm5 := 1")
        return [f"  let base : {namespace}.Fields := by sample_fields",
                f"  exact {{base with {field}}}"]
    if name == "Cntd":
        return ["  exact ⟨0#4, 31#5, 0#5⟩"]
    if name == "Movi":
        return [f"  refine (⟨by sample_fields, ?_⟩ : {namespace}.Fields)",
                f"  unfold {namespace}.avoidsBic", "  decide +kernel"]
    if name in {"ShlVector", "Shrn", "Sshll", "Ushll", "UshrVector"}:
        return [f"  refine (⟨⟨0, 1, 0, 0, 0⟩, ?_⟩ : {namespace}.Fields)",
                f"  unfold {namespace}.Raw.encode", "  decide +kernel"]
    if name == "Fcvt":
        return [f"  exact (⟨⟨0, 1, 0, 1⟩, by unfold {namespace}.reservedFree; decide +kernel⟩ : {namespace}.Fields)"]
    return ["  sample_fields"]


def check_execution(checker, namespace, index):
    name = namespace.split(".")[-1]
    proof = []
    if name in ARITH:
        proof = [f"change {checker} (BtiStep.decodePrefix {namespace}.form.seeIndex []",
                 f"  (EodCases.eodW true ({namespace}.exec.total.prog Rat (show {namespace}.Fields from fields{index:03}))))",
                 "  (vheWitness (-1)) = true",
                 f"rw [{namespace}.exec.total_prog]"]
    if name in {"Fcvt", "Fcvtzs", "Fcvtzu", "Scvtf", "Ucvtf", "FmovGen"}:
        proof = [f"change {checker} (BtiStep.decodePrefix {namespace}.form.seeIndex []",
                 f"  ({namespace}.body Rat true (show {namespace}.Fields from fields{index:03}))) (vheWitness (-1)) = true",
                 f"rw [{namespace}.body, Case.ofLawful_prog]"]
    proof.append("decide +kernel")
    return ["    · " + proof[0], *("      " + line for line in proof[1:])]


def pair_receipt(index, witness, classification, branch):
    namespace = witness.rsplit(".", 1)[0]
    name = namespace.split(".")[-1]
    if name == "Udf":
        return (SCRIPT / "Udf.lean.in").read_text().rstrip().splitlines()

    if classification == "branchControl":
        entry = branch[name]
        parameter = " (profile : ProfileCallPairSound)"
        certified = f"Branch_{name}_formStepSoundOn profile"
    elif ".ScalarFP." in witness and name in RULES:
        entry = premise(name)
        parameter = ""
        certified = (f"ScalarFP_{name}" if name in ARITH else name.lower()) + "_formStepSoundOn"
    else:
        group, = (group for group in PURE_GROUPS if matches_group(witness, group))
        ident = "_".join(witness.split(".")[3:-1])
        entry = IDLE_ENTRY
        parameter = ""
        suffix = "formStepSoundOn_idle" if group == "conditional" else "formStepSound.on"
        certified = f"{ident}_{suffix}"

    fixture = " cntdFixture" if name == "Cntd" else ""
    low = "lowReflexive cntdFixture" if fixture else "sampleLow"
    ready = ("  · exact cntdFixtureReady" if fixture
             else "  · exact sampleReady _ (by decide +kernel) (by decide +kernel)")
    if fixture:
        reach = [
            "  · obtain ⟨t, ran, _, _⟩ := cntdFixtureRun",
            f"    have checked := cntdCasesUndefSafe c (List.getElem_mem (n := 1) _) Rat fields{index:03}",
            "    exact ⟨t, ProgSafeOn.of_ok checked ran, ran, fun _ _ h => h, rfl, rfl, rfl⟩",
        ]
    else:
        reach = ["  · refine safeRun ?_ ?_", *check_execution("succeeds", namespace, index),
                 *check_execution("acceptsRun", namespace, index)]
    return [
        f"theorem rule{index:03}{parameter} :",
        f"    FormStepSoundOn (classifyForm {witness}) {witness} ({entry}) :=",
        f"  {certified}", "",
        f"private def fields{index:03} : {witness}.spec.Fields := by",
        *fields(namespace),
        f"theorem fit{index:03} : ScopedPair {witness} fields{index:03} ({entry}){fixture} := by",
        f"  let c := {witness}.spec.cases[1]'(by decide +kernel)",
        f"  refine ⟨c, List.getElem_mem (n := 1) _, ?_, ?_, ?_, {low}, ?_⟩",
        "  · intro atom present",
        "    have one : atom = .feature .FEAT_BTI true := by",
        "      change atom ∈ [Atom.feature .FEAT_BTI true] at present",
        "      exact List.mem_singleton.mp present",
        "    subst atom",
        "    rfl",
        ready,
        "  · sample_entry",
        *reach,
    ]


def negative_receipt(index, witness):
    namespace = witness.rsplit(".", 1)[0]
    name = namespace.split(".")[-1]
    proof = [
        f"theorem auditRow{index:03} : NoGlobalProbe {witness} := by",
        "  intro real _ _ c inCases x s bti holds",
        "  first",
        "  | exact rejectBtiSpec _ _ _ c inCases x s bti holds",
        "  | exact rejectRealSpec _ _ _ c inCases x s bti holds",
        "  | exact rejectGuardedSpec _ _ _ _ c inCases x s bti holds",
        "  | exact rejectFieldSpec _ _ _ c inCases x s bti holds",
    ]
    if name == "Cntd":
        proof.extend([
            "  | refine rejectEodSpec _ _ _ ?_ c inCases x s bti holds",
            "    intro fields",
            f"    unfold {namespace}.body IsaWitness.Std.SimdAccess.testRegs",
            "    exact rejectsTest (rejectsBti _) (rejectsBti _)",
        ])
    exceptions = {"BTI", "Udf", "Fmov", "FmovGen", "FmovImm", "Fcsel", "Ccmp"}
    if name in RULES or name in exceptions:
        proof.extend([
            "  | refine rejectEodSpec _ _ _ ?_ c inCases x s bti holds",
            "    intro x",
            f"    first | exact rejectsBti _ | (unfold {namespace}.body; exact rejectsSetRegs (rejectsBti _))",
            "  | refine rejectRealEodSpec _ _ ?_ c inCases x s bti holds",
            "    intro x",
            f"    change {namespace}.Fields at x",
            f"    unfold {namespace}.body",
            "    classical",
            "    try simp only [Case.ofLawful_prog]",
            f"    try unfold {namespace}.tail",
        ])
        if name in {"Fcvtzs", "Fcvtzu", "Scvtf", "Ucvtf", "FmovGen"}:
            proof.append(f"    apply rejectsBumps {namespace}.sites")
        proof.extend([
            "    repeat' first",
            "      | exact rejectsBti _",
            "      | exact rejectsTest (rejectsBti _) (rejectsBti _)",
            "      | exact rejectsTest (rejectsBumps _ (rejectsBti _)) (rejectsBti _)",
            "      | exact rejectsBumps _ (rejectsBti _)",
            "      | split",
        ])
    if name == "Udf":
        proof.extend([
            "",
            "theorem udfTerminalGlobalUnsafe (real : Type) [SailReal real] :",
            "    ¬ ((Forms.System.Udf.witness.spec.cases[1]'(by decide +kernel)).prog real ⟨0⟩).Safe := by",
            "  intro safe",
            "  cases safe with",
            "  | setRegs tail => exact bti_globalSafe_impossible _ tail",
        ])
    return proof


def generate(output):
    output.mkdir(parents=True, exist_ok=True)
    with (STD / "scripts/form-class.tsv").open() as manifest:
        classes = {row["form"]: row["eventShape"] for row in csv.DictReader(manifest, delimiter="\t")}
    rows = [(form, witness, classes[form]) for form, witness in release_witnesses(STD).items()
            if classes[form] in AUDITED]
    if tuple(sum(row[2] == shape for row in rows) for shape in AUDITED) != (131, 10):
        raise ValueError("release audit inventory differs from the expected 131 pure and 10 branch rows")
    imports = namespace_imports(witness for _, witness, _ in rows)
    branch = branch_entries()
    templates = {kind: (SCRIPT / f"{kind}.lean.in").read_text().split("open Sail", 1)
                 for kind in ("GlobalSafe", "ReachedSafe")}
    with (output / "inventory.tsv").open("w") as inventory:
        writer = csv.writer(inventory, delimiter="\t", lineterminator="\n")
        writer.writerow(("index", "form", "witness", "class", "fixture"))
        for index, (form, witness, shape) in enumerate(rows):
            fixture = "terminal" if witness.endswith(".Udf.witness") else "returning"
            writer.writerow((index, form, witness, shape, fixture))

    files = []
    for start in range(0, len(rows), 20):
        batch = rows[start:start + 20]
        modules = sorted(set().union(*(imports[witness.rsplit(".", 1)[0]]
                                       for _, witness, _ in batch)))
        extra = "\n".join(f"import all {name}" for name in modules)
        for kind, (before, after) in templates.items():
            extra_imports = extra
            if kind == "ReachedSafe" and any(witness.endswith(".Sve.Cntd.witness") for _, witness, _ in batch):
                extra_imports += (
                    "\nimport all IsaWitness.Chip.GB10.SveCntdFixture"
                    "\nimport IsaWitness.Std.Leak.CycleSveUndefSafe"
                )
            lines = [before + extra_imports + "\n\nopen Sail" + after]
            for index, (_, witness, shape) in enumerate(batch, start):
                receipt = (negative_receipt(index, witness) if kind == "GlobalSafe"
                           else pair_receipt(index, witness, shape, branch))
                lines.extend(("", *receipt))
            path = output / f"{kind}{start // 20:02}.lean"
            path.write_text("\n".join(lines) + "\n")
            files.append(path)
    return files


def check(files, output):
    subprocess.run([sys.executable, "-B", str(STD / "scripts/package_layout.py"), "--artifacts"],
                   cwd=STD, check=True)
    with TemporaryDirectory(prefix="cycle-audit-lean-path-") as directory:
        prefix = Path(directory) / "IsaWitness"
        prefix.mkdir()
        for root, pattern in ((CHIP / ".lake/build/lib/lean/IsaWitness", "Chip*"),
                              (STD / ".lake/std-artifacts/IsaWitness", "Std*")):
            for artifact in root.glob(pattern):
                (prefix / artifact.name).symlink_to(artifact)
        if not (prefix / "Chip.olean").is_file() or not (prefix / "Std.olean").is_file():
            raise FileNotFoundError("build the Std and Chip Lake packages before checking the audit")
        def check_shard(path):
            command = 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean -M12288 -j1 -EhasSorry "$@"'
            with path.with_suffix(".log").open("w") as log:
                result = subprocess.run(
                    ["lake", "env", "bash", "-c", command, "bash", directory, str(path)],
                    cwd=CHIP, stdout=log, stderr=subprocess.STDOUT, check=False)
            print(f"{path.stem} {'passed' if result.returncode == 0 else 'failed'}", flush=True)
            return path.stem if result.returncode else None

        with ThreadPoolExecutor(max_workers=2) as executor:
            failures = [failed for failed in executor.map(check_shard, files) if failed]
        if failures:
            raise SystemExit(f"failed audit shards in {output}: {', '.join(failures)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory for generated Lean sources and logs")
    parser.add_argument("--check", action="store_true", help="check every generated source with Lean")
    args = parser.parse_args()
    output = args.output.resolve()
    files = generate(output)
    if args.check:
        check(files, output)


if __name__ == "__main__":
    main()
