#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Verify or materialize the stdlib model sources from the matching checkout."""

import argparse
from hashlib import file_digest
from pathlib import Path
import shutil
import sys
import tempfile


def digest(path):
    with path.open("rb") as source:
        return file_digest(source, "sha256").hexdigest()


def model_file(stdlib, sail, name):
    repo = stdlib.parent
    if name.parts[0] in {"ArmFull", "ArmFull.lean"}:
        return repo / "model" / name
    if name.parts[0] in {"Sail", "Sail.lean"}:
        return sail / name
    if name.parts[:2] == ("ArmCert", "BuildTools"):
        return repo / "vendor/lean-buildtools" / name
    if name == Path("instruction-inventory.json"):
        return repo / "evidence" / name
    if name == Path("lakefile.toml"):
        return stdlib / "scripts/model-lakefile.toml"
    if name == Path("lean-toolchain"):
        return stdlib / name
    raise ValueError(f"unknown pinned path {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sail-root", type=Path, help="fully hydrated checkout of the pinned Sail runtime")
    parser.add_argument("--check", action="store_true", help="check the source hashes without copying files")
    args = parser.parse_args()
    stdlib = Path(__file__).resolve().parents[1]
    sail = args.sail_root or stdlib.parent / "vendor/lean-sail"
    target = stdlib / ".model"
    pins = {}
    for row in (stdlib / "model-sources.sha256").read_text().splitlines():
        want, entry = row.split("  ", 1)
        relative = Path(entry)
        if relative.is_absolute() or ".." in relative.parts or relative in pins:
            raise ValueError(f"invalid or repeated pinned path {entry}")
        path = model_file(stdlib, sail, relative)
        if not path.is_file():
            raise ValueError(f"missing {path}; hydrate vendor/lean-sail via scripts/fetch-lean-sail")
        if digest(path) != want:
            raise ValueError(f"hash mismatch for {path}")
        pins[relative] = (path, want)
    if not args.check:
        if target.exists() or target.is_symlink():
            raise ValueError(f"model destination already exists: {target}")
        with tempfile.TemporaryDirectory(prefix=".model-source-", dir=stdlib) as scratch:
            staging = Path(scratch) / "model"
            for relative, (source, want) in pins.items():
                dest = staging / relative
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, dest)
                if digest(dest) != want:
                    raise ValueError(f"source changed while materializing {relative}")
            staging.rename(target)
    print(f"Verified {len(pins)} pinned model files.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f"materialize-model: {exc}")

