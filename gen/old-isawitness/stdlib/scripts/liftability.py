# SPDX-FileCopyrightText: 2026 Crocodile Labs Inc.
# SPDX-License-Identifier: Apache-2.0
"""Compare the form ledger with the compiled UserView liftability report."""

from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import tempfile

from ledger import FIELDS, LEGACY_FIELDS, LIFTABILITY_FIELD


def save_text(path, write):
    with tempfile.NamedTemporaryFile(
        mode="w", dir=path.parent, encoding="utf-8", newline="", delete=False
    ) as stream:
        staging = Path(stream.name)
        write(stream)
    if path.exists():
        staging.chmod(path.stat().st_mode & 0o777)
    staging.replace(path)


def receipt_path(directory, form, theorem):
    identity = json.dumps([form, theorem], separators=(",", ":")).encode()
    return directory / (sha256(identity).hexdigest() + ".json")


def string_list(value):
    return isinstance(value, list) and all(isinstance(item, str) for item in value)


def valid_row(row, form, theorem):
    if not isinstance(row, dict) or row.get("theorem") != theorem or row.get("form") != form:
        return False
    verdict = row.get(LIFTABILITY_FIELD)
    if (verdict not in ("yes", "no", "finding") or not isinstance(row.get("evidence"), str)
            or not isinstance(row.get("V_non_user_witness_finding"), str)
            or not {"external_reads", "V_non_user", "out_of_profile", "witness_module"}.issubset(row)):
        return False
    witness_module = row["witness_module"]
    if verdict == "finding":
        if witness_module is not None:
            return False
    elif not isinstance(witness_module, str) or not witness_module:
        return False
    reads, agreement = row["external_reads"], row["V_non_user"]
    if not (string_list(reads) and string_list(agreement)
            or verdict == "finding" and reads is None and agreement is None):
        return False
    diagnostics = row["out_of_profile"]
    if verdict == "no":
        return (isinstance(diagnostics, dict) and diagnostics.keys() == {"reads", "writes", "calls"}
                and all(string_list(values) for values in diagnostics.values()))
    return diagnostics is None


def receipt_digest(entry):
    raw = json.dumps(entry, sort_keys=True, separators=(",", ":")).encode()
    return sha256(raw).hexdigest()


def valid_receipt(entry, form, theorem):
    if not isinstance(entry, dict):
        return False
    key = entry.get("key")
    return (isinstance(key, list) and len(key) >= 7 and key[:2] == [form, theorem]
            and all(isinstance(field, str) for field in key)
            and valid_row(entry.get("row"), form, theorem))


def read_receipts(directory, links):
    for form, theorem in links:
        try:
            entry = json.loads(receipt_path(directory, form, theorem).read_text())
        except (OSError, ValueError):
            continue
        if valid_receipt(entry, form, theorem):
            receipt = {"key": entry["key"], "row": entry["row"]}
            if entry.get("receipt_sha256") == receipt_digest(receipt):
                yield receipt


def write_receipts(directory, entries):
    if not entries:
        return
    directory.mkdir(parents=True, exist_ok=True)
    for entry in entries:
        form, theorem = entry["key"][:2]
        path = receipt_path(directory, form, theorem)
        receipt = {**entry, "receipt_sha256": receipt_digest(entry)}
        save_text(path, lambda stream: json.dump(receipt, stream, separators=(",", ":")))


def scan(directory, modules, theorems, root, run, timeout, cache, fingerprints, *, check_projections=True):
    report = directory / "liftability.json"
    linked = directory / "liftability-links.tsv"
    inputs = directory / "liftability-input.json"
    receipts = directory / "liftability-receipts.json"
    script = directory / "LiftLedgerRun.lean"
    links = sorted((form, name) for name, form in theorems.items())
    with linked.open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerows(links)
    imports = "".join(f"import {name}\n" for name in sorted(modules))
    body = (root / "scripts" / "LiftLedger.lean").read_text()
    policy = sha256(body.encode() + b"\0" + Path(__file__).read_bytes()).hexdigest()
    previous = list(read_receipts(cache, links)) if cache is not None else []
    inputs.write_text(json.dumps({"policy": policy, "modules": sorted(fingerprints.items()),
                                  "previous": previous, "checkProjections": check_projections},
                                 separators=(",", ":")))
    arguments = " ".join(json.dumps(str(path)) for path in (linked, inputs, report, receipts))
    script.write_text(imports + body + "\nset_option maxHeartbeats 0 in\n"
                      + f"#audit_liftability_cached {arguments}\n")
    run("lake", "env", "lean", "-j1", "-M12288", script, timeout=timeout())
    rows = json.loads(report.read_text())
    if not isinstance(rows, list) or len(rows) != len(theorems):
        raise ValueError("liftability report does not cover the exact linked theorem ledger")
    by_theorem = {}
    for row, (form, theorem) in zip(rows, links, strict=True):
        if not valid_row(row, form, theorem):
            raise ValueError(f"invalid compiled liftability report row for {form}")
        by_theorem[theorem] = row
    entries = json.loads(receipts.read_text())
    if not isinstance(entries, list):
        raise ValueError("invalid liftability receipts")
    checked = set()
    for entry in entries:
        row = entry.get("row") if isinstance(entry, dict) else None
        theorem = row.get("theorem") if isinstance(row, dict) else None
        if (not isinstance(theorem, str) or theorem not in theorems or theorem in checked
                or not valid_receipt(entry, theorems[theorem], theorem)
                or row != by_theorem[theorem]):
            raise ValueError("invalid or duplicate liftability receipt")
        checked.add(theorem)
    return rows, entries


def check_ledger(path, report, new_links, *, refresh):
    status = {row["form"]: row[LIFTABILITY_FIELD] for row in report}
    counts = Counter(status.values())
    print(f"LIFTABILITY {counts['yes']} yes, {counts['no']} no, {counts['finding']} findings", flush=True)
    for row in report:
        verdict = row[LIFTABILITY_FIELD]
        if verdict == "no" or (verdict == "finding" and row["theorem"] in new_links):
            details = row["out_of_profile"] if verdict == "no" else row["evidence"]
            print(f"LIFTABILITY {verdict} {row['form']} {details}", flush=True)

    with path.open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t", strict=True)
        header = tuple(reader.fieldnames or ())
        ledger_rows = list(reader)
    if refresh:
        if header not in (LEGACY_FIELDS, FIELDS):
            raise ValueError("cannot refresh unexpected forms ledger columns")
        for row in ledger_rows:
            row[LIFTABILITY_FIELD] = status.get(row["form"], "")
        def write(stream):
            writer = csv.DictWriter(stream, FIELDS, delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(ledger_rows)
        save_text(path, write)
        return

    if header != FIELDS:
        raise ValueError("forms ledger needs the compiled liftability column")
    stale = [row["form"] for row in ledger_rows if row[LIFTABILITY_FIELD] != status.get(row["form"], "")]
    if stale:
        raise ValueError(f"compiled liftability differs for {', '.join(stale)}; refresh the ledger from its build")
    missing = [row["form"] for row in ledger_rows
               if row["status"] == "proved" and status.get(row["form"]) == "finding"]
    if missing:
        raise ValueError(f"proved forms lack exact effect witnesses: {', '.join(missing)}")
    rejected = [row["form"] for row in report if row["theorem"] in new_links and row[LIFTABILITY_FIELD] == "no"]
    if rejected:
        raise ValueError(f"new linked forms exceed the v1 liftability profile: {', '.join(rejected)}")
