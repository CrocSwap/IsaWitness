#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Crocodile Labs Inc.
# SPDX-License-Identifier: Apache-2.0
"""Generate or validate the standard library's instruction form ledger."""

import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import re
import sys


LEGACY_FIELDS = ("form", "theorem", "status", "residual")
LIFTABILITY_FIELD = "liftable given agreement on V"
FIELDS = (*LEGACY_FIELDS, LIFTABILITY_FIELD)
FORM_COUNT = 771
STDLIB_THEOREM = re.compile(r"IsaWitness\.Std(?:\.[A-Za-z_][A-Za-z_0-9']*)+")


def inventory_forms(path, expected_digest):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected_digest:
        raise ValueError("instruction inventory digest differs from the lock")
    data = json.loads(raw)
    forms = [row["decode_root"] for row in data["forms"]]
    if data["count"] != FORM_COUNT or len(forms) != FORM_COUNT or len(set(forms)) != len(forms):
        raise ValueError(f"expected exactly {FORM_COUNT} distinct instruction forms")
    if any(not re.fullmatch(r"decode_[a-zA-Z0-9_]+", form) for form in forms):
        raise ValueError("unexpected instruction form identifier")
    return forms


def inventory_additions(path, base):
    if path is None:
        return []
    with path.open(encoding="utf-8", newline="") as stream:
        reader = csv.reader(stream, delimiter="\t", strict=True)
        if tuple(next(reader, ())) != ("form", "tier", "occurrences"):
            raise ValueError("inventory additions require form, tier and occurrences columns")
        rows = list(reader)
    if not rows or any(len(row) != 3 for row in rows):
        raise ValueError("inventory additions must have nonempty three-column rows")
    names = [row[0] for row in rows]
    if sorted(set(names)) != names or set(names).intersection(base):
        raise ValueError("inventory additions must be unique, sorted, and absent from the base")
    for form, tier, occurrences in rows:
        scalar_fp = re.fullmatch(r"decode_\w+_aarch64_instrs_float_\w+", form)
        if not scalar_fp and form != "decode_CNTD_R_S__":
            raise ValueError(f"unapproved inventory addition: {form}")
        if tier not in {"A", "B", "C", "D"} or re.fullmatch(r"0|[1-9][0-9]*", occurrences) is None:
            raise ValueError(f"invalid tier or occurrence count for {form}")
        if (tier == "D") != (occurrences == "0"):
            raise ValueError(f"tier and occurrence count disagree for {form}")
    return names


def validate(path, forms, *, allow_missing_liftability=False):
    stream = io.StringIO(path.read_text(encoding="utf-8"), newline="")
    reader = csv.reader(stream, delimiter="\t", strict=True)
    header = tuple(next(reader, ()))
    if header not in (LEGACY_FIELDS, FIELDS):
        raise ValueError("expected ledger columns " + ", ".join(FIELDS))
    rows = list(reader)
    if any(len(row) != len(header) for row in rows) or [row[0] for row in rows] != forms:
        raise ValueError("ledger rows must match the pinned instruction inventory in order")
    theorems = {}
    for row in rows:
        form, theorem, status, residual = row[:4]
        liftable = row[4] if header == FIELDS else None
        if status == "pending" and not theorem and not residual and not liftable:
            continue
        if liftable is not None and liftable not in {"yes", "no", "finding"}:
            if liftable != "" or not allow_missing_liftability:
                raise ValueError(f"invalid or absent liftability classification for {form}")
        if (status == "proved" and not residual) or (status == "residual" and residual.strip()):
            if STDLIB_THEOREM.fullmatch(theorem) and theorem not in theorems:
                theorems[theorem] = form
                continue
        raise ValueError(f"inconsistent or duplicate ledger proof for {form}")
    return theorems


def generate(path, forms):
    with path.open("x", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(FIELDS)
        writer.writerows((form, "", "pending", "", "") for form in forms)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("init", "check"))
    parser.add_argument("inventory", type=Path)
    parser.add_argument("sha256")
    parser.add_argument("ledger", type=Path)
    parser.add_argument("--additions", type=Path, help="use the additive stdlib form inventory")
    args = parser.parse_args()
    try:
        forms = inventory_forms(args.inventory, args.sha256)
        forms += inventory_additions(args.additions, forms)
        if args.mode == "init":
            generate(args.ledger, forms)
        theorems = validate(args.ledger, forms)
        print(f"{len(forms)} forms, {len(theorems)} theorem links")
    except (OSError, ValueError, KeyError, csv.Error) as error:
        print(f"ledger: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
