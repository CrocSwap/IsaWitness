#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Read the authoritative L1 obligation inventories."""

import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from lean_source import mask_noncode

STDLIB = Path(__file__).resolve().parents[1]
TIERS = ("A", "B", "C", "D")
ITEMS = (
    ("forms", "Per-form step theorems"),
    ("kit", "Kit"),
    ("cycle", "Cycle"),
    ("memory", "Memory"),
    ("translation", "Translate"),
    ("exception", "Exception"),
    ("choice", "Choice, undefined values and model errors"),
    ("debug", "Debug, profiling and halt frames"),
    ("userView", "UserView"),
    ("shadows", "Shadow definitions"),
)
FORM_STATUSES = {"proved", "residual", "pending"}
PROJECTED_THEOREM = re.compile(r"(?m)^theorem\s+(IsaWitness\.Std\.[A-Za-z0-9_.']+\.projStep)\s*:")


def tsv(root, path):
    with (root / path).open(newline="") as stream:
        rows = csv.DictReader((line for line in stream if not line.startswith("#")), delimiter="\t")
        return list(rows)


def by_key(rows, key):
    result = {}
    for row in rows:
        value = row[key]
        if not value or value in result:
            raise ValueError(f"missing or repeated {key}: {value!r}")
        result[value] = row
    return result


def forms_and_projections(root):
    form_rows = by_key(tsv(root, "forms.tsv"), "form")
    priorities = by_key(tsv(root, "forms-priority.tsv"), "form")
    if form_rows.keys() != priorities.keys():
        missing = sorted(form_rows.keys() - priorities.keys())
        extra = sorted(priorities.keys() - form_rows.keys())
        raise ValueError(f"form priorities disagree with ledger: missing {missing}, extra {extra}")
    generated = Counter()
    for path in sorted((root / "IsaWitness/Std/UserView/Projected").rglob("*.lean")):
        generated.update(PROJECTED_THEOREM.findall(mask_noncode(path.read_text())))
    duplicates = sorted(name for name, count in generated.items() if count != 1)
    if duplicates:
        raise ValueError(f"duplicate projected step declarations: {duplicates}")
    counts = {tier: Counter() for tier in TIERS}
    projections = defaultdict(list)
    proved_forms = defaultdict(list)
    residual_forms = defaultdict(list)
    open_forms = defaultdict(list)
    open_proj = defaultdict(list)
    expected = set()
    generated_unmapped = set(generated)
    for name, row in form_rows.items():
        tier, status = priorities[name]["tier"], row["status"]
        if tier not in counts or status not in FORM_STATUSES:
            raise ValueError(f"invalid tier or form status for {name}: {tier}, {status}")
        if status == "residual" and not row["residual"].strip():
            raise ValueError(f"missing residual for {name}")
        counts[tier][status] += 1
        theorem = row["theorem"]
        if status == "proved":
            if not theorem:
                raise ValueError(f"proved form lacks a theorem: {name}")
            proved_forms[tier].append((name, theorem))
        elif status == "residual":
            residual_forms[tier].append((name, row["residual"]))
        else:
            open_forms[tier].append(name)
        projection = theorem.rsplit(".", 1)[0] + ".projStep" if "." in theorem else ""
        if projection in generated:
            generated_unmapped.discard(projection)
            projections[tier].append((name, projection))
        else:
            open_proj[tier].append(name)
        if row["liftable given agreement on V"] == "yes":
            if not projection:
                raise ValueError(f"liftable form lacks a step theorem: {name}")
            expected.add(projection)
    return {
        "form_counts": {tier: {s: counts[tier][s] for s in sorted(FORM_STATUSES)} for tier in TIERS},
        "proved_forms": {tier: proved_forms[tier] for tier in TIERS},
        "residual_forms": {tier: residual_forms[tier] for tier in TIERS},
        "open_forms": {tier: open_forms[tier] for tier in TIERS},
        "projected": {tier: projections[tier] for tier in TIERS},
        "open_projected": {tier: open_proj[tier] for tier in TIERS},
        "missing_liftable_projection": sorted(expected - generated.keys()),
        "unmapped_projections": sorted(generated_unmapped),
    }


def census(root):
    groups = defaultdict(Counter)
    release_needed = defaultdict(list)
    for row in by_key(tsv(root, "census/verify-triage.tsv"), "id").values():
        group, release, classification = row["group"], row["release"], row["class"]
        groups[group][f"{release}/{classification}"] += 1
        if release == "release-needed":
            release_needed[group].append(row["id"])
    return {
        "groups": {group: dict(counts) for group, counts in sorted(groups.items())},
        "release_needed": dict(sorted(release_needed.items())),
    }


def shadows(root):
    rows = [row for row in tsv(root, "census/shadow-definitions.tsv")
            if (row["module"] == "IsaWitness.Std" or row["module"].startswith("IsaWitness.Std."))]
    counts = Counter(row["status"] for row in rows)
    review = {"RELATED_ONLY", "STATE_PROVIDER_UNIDENTIFIED", "NEEDS_EQUIVALENCE_REVIEW",
              "MARKED_PREMISE"}
    audited = by_key(tsv(root, "census/shadow-h5-gaps.tsv"), "definition")
    scopes = by_key(tsv(root, "census/shadow-scopes.tsv"), "definition")
    open_gaps = []
    for name, row in audited.items():
        if row["closure"] != "PROVED_SCOPE":
            open_gaps.append(name)
            continue
        scope = scopes.get(name)
        if not scope or scope["status"] != "PROVED_SCOPE" or scope["theorem"] != row["witness"]:
            raise ValueError(f"H5 closure has no matching scope witness: {name}")
    return {
        "statuses": dict(sorted(counts.items())),
        "needs_review": [row["definition"] for row in rows if row["status"] in review],
        "audited": audited,
        "open_gaps": open_gaps,
    }


def kit_coverage(root):
    rows = tsv(root, "census/kit-producers.tsv")
    if not rows:
        raise ValueError("the canonical Kit producer ledger has no rows")
    generated = [row for row in rows if row["status"] == "checked"]
    conditional = [row for row in rows if row["status"] == "conditional"]
    return {
        "commands": len(rows) - len(conditional),
        "emitted_proofs": sum(int(row["checked"]) for row in generated),
        "conditional_witnesses": len(conditional),
        "needs_review": [row for row in rows if row["status"] not in {"checked", "conditional"}],
    }


def snapshot(root=STDLIB):
    return {**forms_and_projections(root), "census": census(root),
            "shadows": shadows(root), "kit": kit_coverage(root)}


def run_card(root, script, artifacts):
    lake_env = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=root, text=True)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join((str(artifacts), lake_env.strip()))}
    output = subprocess.check_output(
        ["lean", "-j1", "-M12288", "--run", f"scripts/{script}"], cwd=root, env=env, text=True
    )
    return json.loads(output)


def check_card(card):
    if card.keys() != {key for key, _ in ITEMS}:
        raise ValueError("the compiled card fields disagree with the completion items")
    for field, rows in card.items():
        keys = [key for key, _ in rows]
        if len(keys) != len(set(keys)) or not all(keys):
            raise ValueError(f"missing or repeated obligation key in {field}")


def typed_card(root):
    artifacts = root / ".lake/std-artifacts"
    if not (artifacts / "IsaWitness/Std/UserView/L1Card.olean").is_file():
        raise FileNotFoundError("L1Card.olean is missing. Build the default Std target with Lake first.")
    compiled = run_card(root, "L1Card.lean", artifacts)
    card = compiled["items"]
    check_card(card)
    required = compiled["release_required"]
    if len(required) != len({tuple(row) for row in required}):
        raise ValueError("a release proof obligation was repeated")
    for item, key in required:
        if key not in dict(card[item]):
            raise ValueError(f"release proof obligation is missing from card item {item}: {key}")
    return card, compiled["call_classes"], required, compiled["release_premise_keys"]


def gb10_release_card(root, generic):
    std = root / ".lake/std-artifacts/IsaWitness"
    chip = root.parent / "chip/.lake/build/lib/lean/IsaWitness"
    for module in ("GB10/L1ExceptionEntry.olean", "GB10/ReleaseDecodeReceipts.olean"):
        if not (chip / "Chip" / module).is_file():
            raise FileNotFoundError(f"{module} is missing. Build the default Chip target with Lake first.")
    # Lean resolves packages through the first matching namespace directory.
    # Project Std and Chip into one search root with links to the built artifacts.
    with TemporaryDirectory(prefix="l1-release-card-") as overlay:
        namespace = Path(overlay) / "IsaWitness"
        namespace.mkdir()
        for artifacts in (std, chip):
            for entry in artifacts.iterdir():
                (namespace / entry.name).symlink_to(entry)
        compiled = run_card(root, "L1ReleaseCard.lean", overlay)

    card = compiled["items"]
    check_card(card)
    forms = compiled["decoder_forms"]
    release_forms = {r["form"] for r in tsv(root, "forms-priority.tsv") if r["tier"] in ("A", "B", "C")}
    if len(forms) != len(set(forms)):
        raise ValueError("the GB10 card repeats a decoder receipt")
    unexpected = sorted(set(forms) - release_forms)
    if unexpected:
        raise ValueError(f"the GB10 card has receipts outside the release form inventory: {unexpected}")
    projections = compiled["projected_forms"]
    if len(projections) != len(release_forms) or set(projections) != release_forms:
        raise ValueError("the GB10 concrete projection certificates disagree with the release form inventory")
    branch_forms = release_forms.intersection(compiled["branch_decoder_forms"])
    pending_outcomes = compiled["pending_outcome_forms"]
    if len(pending_outcomes) != len(set(pending_outcomes)) or not set(pending_outcomes) <= release_forms:
        raise ValueError("the GB10 pending outcome forms disagree with the release form inventory")
    form_status = dict(card["forms"])
    for form in forms:
        if form_status.get(f"NoME: {form}") is not True:
            raise ValueError(f"the GB10 card is missing the NoME proof row for {form}")
    rows = []
    for number, (key, _) in enumerate(ITEMS, 1):
        std_status = dict(generic[key])
        chip_status = dict(card[key])
        for obligation in dict.fromkeys((*std_status, *chip_status)):
            rows.append({"item": number, "obligation": obligation,
                         "std_proved": std_status.get(obligation), "proved": chip_status.get(obligation)})
    return {
        "rows": rows,
        "decoder_receipts": {"proved": len(forms), "total": len(release_forms)},
        "missing_decoder_receipts": sorted(release_forms - set(forms)),
        "branch_decoder_receipts": {"proved": len(branch_forms), "total": len(release_forms)},
        "outcome_receipts": {"proved": len(release_forms) - len(pending_outcomes), "total": len(release_forms)},
        "missing_outcome_receipts": sorted(pending_outcomes),
        "projection_receipts": {"proved": len(projections), "total": len(release_forms)},
    }


def release_premises(root, keys):
    path = "premises/APPROVALS.tsv"
    columns = {"premise", "decl", "module", "statement_sha256", "approved_by", "approved_at", "scope", "revisit"}
    approvals = by_key(tsv(root, path), "premise")
    if len(keys) != len(set(keys)) or approvals.keys() != set(keys):
        raise ValueError("H2 approvals disagree with release-card premise keys")
    premises = []
    declarations = set()
    for premise, row in approvals.items():
        if set(row) != columns or not all(row.values()):
            raise ValueError(f"incomplete H2 approval for {premise}")
        decl = row["decl"]
        if decl in declarations:
            raise ValueError(f"repeated H2 declaration: {decl}")
        declarations.add(decl)
        module = row["module"]
        lean_name = r"IsaWitness[.](Std|Chip)([.][A-Za-z_][A-Za-z0-9_']*)+"
        if not re.fullmatch(lean_name, decl):
            raise ValueError(f"invalid H2 declaration {decl}")
        if not re.fullmatch(lean_name, module) or module.split(".")[1] != decl.split(".")[1]:
            raise ValueError(f"invalid H2 module {module} for {decl}")
        package = root.parent / "chip" if module.startswith("IsaWitness.Chip.") else root
        source_file = package.joinpath(*module.split(".")).with_suffix(".lean")
        source = source_file.read_text()
        name = decl.rsplit(".", 1)[1]
        statement = re.search(
            rf"(?m)^/--(?:(?!-/)[\s\S])*?-/\ndef {re.escape(name)}(?=\s)[\s\S]+?(?=\n\n|\Z)",
            source,
        )
        if statement is None:
            raise ValueError(f"missing documented statement for H2 declaration {decl}")
        text = statement.group() + "\n"
        digest = hashlib.sha256(text.encode()).hexdigest()
        if digest != row["statement_sha256"]:
            raise ValueError(f"H2 statement hash disagrees with approval for {decl}: {digest}")
        authority = re.search(r"(?ms)^Authority:[ \t]*(.+?)\s*-/\n", text)
        if authority is None:
            raise ValueError(f"missing authority for H2 declaration {decl}")
        premises.append({**row, "authority": " ".join(authority.group(1).split()),
                         "source": str(source_file.relative_to(root.parent))})
    return premises


def report(root=STDLIB, gb10=False):
    data = snapshot(root)
    card, data["call_classes"], required, premises = typed_card(root)
    data["release_premises"] = release_premises(root, premises)
    if gb10:
        data["gb10_release"] = gb10_release_card(root, card)
    data["release_required"] = [
        {"item": item, "obligation": key, "proved": dict(card[item])[key]}
        for item, key in required
    ]
    data["release_blockers"] = [
        row["obligation"] for row in data["release_required"] if not row["proved"]
    ]
    checked = {witness for witness, present in card["shadows"] if present}
    for name, row in data["shadows"]["audited"].items():
        if row["closure"] == "PROVED_SCOPE" and row["witness"] not in checked:
            raise ValueError(f"H5 closure is missing its Lean card proof: {name}")
    inventory = {
        "forms": sum(map(len, data["open_forms"].values())),
        "kit": len(data["kit"]["needs_review"]),
        "choice": sum(map(len, data["census"]["release_needed"].values()))
                  + sum(s in {"pending", "finding"} for s in data["call_classes"].values()),
        "userView": sum(map(len, data["open_projected"].values())),
        "shadows": len(data["shadows"]["open_gaps"]),
    }
    data["items"] = []
    for i, (key, label) in enumerate(ITEMS, 1):
        proved = [name for name, present in card[key] if present]
        open_goals = [name for name, present in card[key] if not present]
        inventory_open = inventory.get(key, 0)
        data["items"].append({
            "item": i, "key": key, "label": label, "proved": proved, "open": open_goals,
            "inventory_open": inventory_open, "open_count": len(open_goals) + inventory_open,
            "status": "open" if open_goals or inventory_open else "inhabited",
        })
    return data


def proof_status(value):
    return {True: "proved", False: "open", None: "—"}[value]


def markdown(data):
    for line in (
        "| Item | Completion obligation | Status | Lean proofs | Open |",
        "| --- | --- | --- | ---: | ---: |",
    ):
        yield line
    for item in data["items"]:
        yield (f"| {item['item']} | {item['label']} | {item['status']} | "
               f"{len(item['proved'])} | {item['open_count']} |")
    if "gb10_release" in data:
        release = data["gb10_release"]
        receipts = release["decoder_receipts"]
        yield ""
        yield "### GB10 release card"
        yield ""
        yield f"Typed A/B/C decoder receipts **{receipts['proved']}/{receipts['total']}**."
        if release["missing_decoder_receipts"]:
            pending = ", ".join(f"`{form}`" for form in release["missing_decoder_receipts"])
            yield f"Open decoder receipts for {pending}."
        branches = release["branch_decoder_receipts"]
        projections = release["projection_receipts"]
        outcomes = release["outcome_receipts"]
        yield f"Typed hDec receipts **{branches['proved']}/{branches['total']}**."
        yield f"Typed SError and cycle-readiness receipts **{outcomes['proved']}/{outcomes['total']}**."
        if release["missing_outcome_receipts"]:
            pending = ", ".join(f"`{form}`" for form in release["missing_outcome_receipts"])
            yield f"Open SError and cycle-readiness receipts for {pending}."
        yield f"Concrete UserView projections **{projections['proved']}/{projections['total']}**."
        yield ""
        yield "| Item | Obligation | Generic Std | GB10 release |"
        yield "| --- | --- | --- | --- |"
        for row in release["rows"]:
            yield (f"| {row['item']} | {row['obligation']} | "
                   f"{proof_status(row['std_proved'])} | {proof_status(row['proved'])} |")
    yield ""
    yield "| Tier | Form proved | Named residual | Form pending | Projected | Projection open |"
    yield "| --- | ---: | ---: | ---: | ---: | ---: |"
    for tier in TIERS:
        counts = data["form_counts"][tier]
        yield (f"| {tier} | {counts['proved']} | {counts['residual']} | {counts['pending']} | "
               f"{len(data['projected'][tier])} | {len(data['open_projected'][tier])} |")
    yield ""
    yield "### Approved release premises"
    yield ""
    for premise in data["release_premises"]:
        yield (f"- `{premise['decl']}` ({premise['scope']}, approved by {premise['approved_by']} "
               f"on {premise['approved_at']}). {premise['authority']}")
    yield ""
    yield f"Missing projections for liftable rows: {len(data['missing_liftable_projection'])}."
    yield ""
    yield "| Census group | Release flag | Class | Rows |"
    yield "| --- | --- | --- | ---: |"
    for group, counts in data["census"]["groups"].items():
        for status, count in sorted(counts.items()):
            release, classification = status.split("/", 1)
            yield f"| {group} | {release} | {classification} | {count} |"
    yield ""
    calls = ", ".join(f"{key}={status}" for key, status in sorted(data["call_classes"].items()))
    shadows = ", ".join(f"{status}={count}" for status, count in data["shadows"]["statuses"].items())
    yield f"CallClass.l1 records {calls}."
    yield f"The shadow inventory records {shadows}."
    kit = data["kit"]
    yield (f"The Kit audit covers {kit['commands']} generator commands, "
           f"{kit['emitted_proofs']} emitted proofs, and {kit['conditional_witnesses']} conditional witnesses.")
    yield ""
    yield "| Cycle hook | Status |"
    yield "| --- | --- |"
    cycle = next(item for item in data["items"] if item["key"] == "cycle")
    for key, status in (("proved", "proved under stated premises"), ("open", "open")):
        for name in cycle[key]:
            yield f"| {name} | {status} |"
    yield ""
    yield "Named open obligations"
    for item in data["items"]:
        for name in item["open"]:
            yield f"- {item['item']}. {name}"
    yield ""
    yield "The Lean proofs column counts named card receipts. Open counts named gaps plus applicable inventory rows."
    yield "Census classifications describe review status. Release-needed rows require typed discharge."
    if "gb10_release" in data:
        yield ""
        yield "### Generic Std release-required rows"
        yield ""
    for row in data["release_required"]:
        status = "proved" if row["proved"] else "open, blocks release"
        yield f"- {row['obligation']} ({status})"
    audited = data["shadows"]["audited"]
    left = data["shadows"]["open_gaps"]
    candidates = data["shadows"]["needs_review"]
    yield f"The H5 ledger records {len(audited)} audited gaps and {len(left)} open."
    yield f"The stock shadow inventory records {len(candidates)} review candidates."
    yield "The translation row covers the TLB-off scope of the release."


def main():
    parser = argparse.ArgumentParser(description="Report the ten L1 completion obligations.")
    parser.add_argument("--json", action="store_true", help="include individual inventory rows")
    parser.add_argument("--gb10", action="store_true", help="include the compiled GB10 release card")
    args = parser.parse_args()
    data = report(gb10=args.gb10)
    if args.json:
        print(json.dumps(data, indent=2, sort_keys=True))
    else:
        print("\n".join(markdown(data)))


if __name__ == "__main__":
    main()
