#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Crocodile Labs Inc.
# SPDX-License-Identifier: Apache-2.0
"""Enumerate elaborated shadow-definition evidence from both library packages."""

import argparse
import csv
from collections import defaultdict
from functools import cache
import os
import subprocess
import sys
import tempfile
from pathlib import Path
import re


def modules(package, namespace):
    return sorted(
        ".".join(path.relative_to(package).with_suffix("").parts)
        for path in (package / "IsaWitness").rglob("*.lean")
        if ".".join(path.relative_to(package).with_suffix("").parts).split(".")[:2]
        == ["IsaWitness", namespace]
    )


@cache
def source_lines(root, module):
    path = root.joinpath(*module.split(".")).with_suffix(".lean")
    return path.read_text().splitlines()


def preceding_doc(lines, declaration_line):
    """Find the immediately attached declaration doc, allowing attributes."""
    before = list(lines[:declaration_line - 1])
    while before and (not before[-1].strip() or before[-1].lstrip().startswith("@[")):
        before.pop()
    if not before or not before[-1].rstrip().endswith("-/"):
        return ""
    comment = []
    for line in reversed(before):
        comment.append(line)
        if "/--" in line:
            return "\n".join(reversed(comment)).rsplit("/--", 1)[1]
        if "/-" in line or (len(comment) > 1 and "-/" in line):
            break
    return ""


def false_matches(path):
    """Load explicit review decisions for named-provider collisions."""
    if not path.exists():
        return {}
    decisions = {}
    with path.open(newline="") as source:
        for row in csv.DictReader(source, delimiter="\t"):
            name, provider, reason = row["definition"], row["provider"], row["reason"]
            if not name or not provider or not reason.strip() or name in decisions:
                raise ValueError(f"invalid or duplicate shadow decision for {name}")
            decisions[name] = (provider, reason)
    return decisions


def enrich(report, output, stdlib, chip):
    """Attach the exact Sail names mentioned in declaration documentation."""
    model_names = set(report.with_suffix(".tsv.models").read_text().splitlines())
    by_leaf = defaultdict(set)
    for model in model_names:
        by_leaf[model.rsplit(".", 1)[-1]].add(model)
    csv.field_size_limit(8 * 1024 * 1024)
    decisions = false_matches(stdlib / "census/shadow-false-matches.tsv")
    with report.open(newline="") as source, output.open("w", newline="") as destination:
        reader = csv.DictReader(source, delimiter="\t")
        fields = reader.fieldnames + ["documentedSail", "reviewReason"]
        writer = csv.DictWriter(destination, fields, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for row in reader:
            matches = set()
            if row["line"]:
                module = row["module"]
                root = chip if module.startswith("IsaWitness.Chip") else stdlib
                doc = preceding_doc(source_lines(root, module), int(row["line"]))
                for token in re.findall(r"`([A-Za-z_][A-Za-z0-9_.]*)`", doc):
                    if token in model_names:
                        matches.add(token)
                    elif token.endswith(".get") and token[:-4] in model_names:
                        matches.add(token[:-4])
                    elif "." not in token:
                        matches.update(by_leaf.get(token, ()))
            if matches and row["status"] in ("STATE_PROVIDER_UNIDENTIFIED", "NO_MODEL_ENDPOINT_FOUND", "RELATED_ONLY"):
                row["status"] = "NEEDS_EQUIVALENCE_REVIEW"
            row["documentedSail"] = ",".join(sorted(matches)) or "-"
            row["reviewReason"] = "-"
            if decision := decisions.pop(row["definition"], None):
                provider, reason = decision
                providers = set(filter(None, row["SailEndpoints"].split(","))) | matches
                if row["status"] != "NEEDS_EQUIVALENCE_REVIEW" or providers != set(provider.split(",")):
                    raise ValueError(f"stale shadow decision for {row['definition']}: {row['status']}, {sorted(providers)}")
                row["status"] = "DISCARDED_FALSE_MATCH"
                row["reviewReason"] = reason
            elif row["status"] == "NEEDS_EQUIVALENCE_REVIEW" and not matches:
                exact = row["exactNameChecks"].split(",")
                mismatched = len(exact) == 1 and exact[0].endswith("=differentType")
                if mismatched and row["projection"] == "true":
                    row["status"] = "DISCARDED_FALSE_MATCH"
                    row["reviewReason"] = "Generated projection of a library record. The same-named Sail provider has a different type."
                elif mismatched and row["resultKind"] == "Type":
                    row["status"] = "DISCARDED_FALSE_MATCH"
                    row["reviewReason"] = "Library type declaration. The same-named Sail provider has a different type."
            if row["scopeStatus"] and row["status"] not in ("PROVED", "DISCARDED_FALSE_MATCH"):
                row["status"] = row["scopeStatus"]
                row["reviewReason"] = row["scopeReason"]
            if (row["status"] == "NEEDS_EQUIVALENCE_REVIEW" and
                    row["resultKind"] == "Prop" and row["predicateProofs"]):
                row["status"] = "PROVED_SCOPE"
                row["reviewReason"] = "The named theorem establishes the predicate under its stated execution scope."
            writer.writerow(row)
    if decisions:
        raise ValueError(f"shadow decisions for missing declarations: {', '.join(sorted(decisions))}")


def main():
    stdlib = Path(__file__).resolve().parents[2]
    repo = stdlib.parent
    chip = repo / "chip"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=stdlib / "census/shadow-definitions.tsv")
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)

    sys.path.insert(0, str(repo / "tools/layer-boundary"))
    from package_gate import artifacts, merged_module_path

    # The Std umbrella build joins all eight native package artifact trees here.
    package_roots = [stdlib / ".lake/std-artifacts", artifacts(chip)]
    lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=chip, text=True
    ).strip()
    lean_path = os.pathsep.join(dict.fromkeys([*(str(root) for root in package_roots),
                                              *lean_path.split(os.pathsep)]))
    inventory = (stdlib / "tools/census/ShadowInventory.lean").read_text()
    header = "".join(f"import {name}\n"
                     for name in modules(stdlib, "Std") + modules(chip, "Chip"))
    source = inventory.replace("import Lean\n", f"import Lean\n{header}", 1)
    with tempfile.TemporaryDirectory(prefix=".shadow-inventory-", dir=chip) as name:
        scratch = Path(name)
        input_file = scratch / "Inventory.lean"
        input_file.write_text(source + "\n#shadow_inventory\n")
        report = scratch / "shadow-definitions.tsv"
        context = {**os.environ, "ISAW_SHADOW_INVENTORY_OUT": str(report),
                   "LEAN_PATH": merged_module_path(lean_path, package_roots, scratch / "lean")}
        baseline = stdlib / "census/shadow-definitions.tsv"
        review = scratch / "review-names"
        with baseline.open(newline="") as prior:
            rows = csv.DictReader(prior, delimiter="\t")
            review.write_text("".join(
                row["definition"] + "\n" for row in rows
                if row["status"] in {"NEEDS_EQUIVALENCE_REVIEW", "PROVED_SCOPE", "MARKED_PREMISE"}
                or row.get("exactNameChecks")
            ))
        context["ISAW_SHADOW_REVIEW_NAMES"] = str(review)
        scope = stdlib / "census/shadow-scopes.tsv"
        if scope.exists():
            context["ISAW_SHADOW_SCOPES"] = str(scope)
        subprocess.run(
            ["lean", "-M12288", "-j1", str(input_file.relative_to(chip))],
            cwd=chip,
            env=context,
            check=True,
        )
        with tempfile.NamedTemporaryFile(dir=args.output.parent, delete=False) as staging:
            destination = Path(staging.name)
        try:
            enrich(report, destination, stdlib, chip)
            destination.replace(args.output)
        finally:
            destination.unlink(missing_ok=True)


if __name__ == "__main__":
    main()
