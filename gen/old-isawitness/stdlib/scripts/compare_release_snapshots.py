#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare snapshots produced by Inspect.lean release-snapshot."""

import argparse
import json
from pathlib import Path


def load(path):
    rows = {}
    with path.open() as stream:
        for line in stream:
            module, name, levels, statement, axioms = json.loads(line)
            key = (module, name)
            if key in rows:
                raise ValueError(f"{path}: duplicate theorem {module}: {name}")
            rows[key] = (levels, statement, tuple(sorted(axioms)))
    if not rows:
        raise ValueError(f"{path}: empty release snapshot")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    before, after = load(args.baseline), load(args.candidate)
    failed = False
    for key in sorted(before.keys() | after.keys()):
        label = ": ".join(key)
        if key not in before:
            print(f"Added theorem {label}")
        elif key not in after:
            print(f"Removed theorem {label}")
        elif before[key] != after[key]:
            if before[key][:2] != after[key][:2]:
                print(f"Changed statement {label}")
            if before[key][2] != after[key][2]:
                print(f"Changed axioms {label}: {before[key][2]} -> {after[key][2]}")
        else:
            continue
        failed = True
    if failed:
        return 1
    print(f"{len(before)} public theorem statements and axiom sets match")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
