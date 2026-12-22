#!/usr/bin/env python3
# Copyright (c) 2026 Crocodile Labs Inc.
# SPDX-License-Identifier: Apache-2.0
"""Verify or materialize the lean-sail sources for the v10 model and its regeneration."""
import argparse
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
VENDOR = ROOT / "vendor/lean-sail"
RAW = ROOT / "model/sources/runtime-raw"
REVISION = "c816ea7ad03cce98d51acee252540fd4215fede8"
TREE = "dec6a0e5c2f7025517cdaddf02bdf550e3acab04"
URL = "https://github.com/rems-project/lean-sail"
FETCHED = ("Sail.lean", "Sail/ArchSem.lean", "Sail/ArchSemSequential.lean",
           "Sail/Attr.lean", "Sail/Common.lean", "Sail/ConcurrencyInterfaceV1.lean",
           "Sail/IntRange.lean", "Sail/Sail.lean")
TRACKED = ("Sail/AbstractReal.lean", "Sail/AbstractRealRat.lean", "Sail/BitVec.lean")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data, expected, label):
    require(sha256(data).hexdigest() == expected, f"SHA256 mismatch: {label}")


def read(path):
    require(path.resolve() == path and path.is_file(), f"missing or unsafe file: {path}")
    return path.read_bytes()


def pins(path, prefix):
    result = {}
    for line in read(path).decode().splitlines():
        h, name = line.split(None, 1)
        if name.startswith(prefix):
            key = name[len(prefix):]
            require(key not in result, f"duplicate pin: {name}")
            result[key] = h
    require(result.keys() == set(FETCHED + TRACKED), f"wrong runtime inventory in {path}")
    return result


def git(repo, *args):
    # A checkout invoked from a Git hook must not inherit the hook's object store.
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env["GIT_TERMINAL_PROMPT"] = "0"
    return subprocess.check_output(["git", "-C", str(repo), "--no-replace-objects",
                                    "-c", "core.hooksPath=/dev/null", *args], env=env)


def upstream(source, inputs):
    with tempfile.TemporaryDirectory(prefix="lean-sail-") as tmp:
        if source == URL:
            repo = Path(tmp)
            git(repo, "init", "-q", "--bare")
            git(repo, "fetch", "-q", "--no-tags", "--depth=1", URL, REVISION)
        else:
            repo = Path(source).resolve(strict=True)
            require(repo.is_dir(), "offline source must be a local Git repository")
        require(git(repo, "rev-parse", "--verify", REVISION + "^{tree}").decode().strip() == TREE,
                "unexpected lean-sail Git tree")
        data = {}
        for name in FETCHED:
            data[name] = git(repo, "show", f"{REVISION}:{name}")
            digest(data[name], inputs[name], f"upstream {name}")
        return data


def edit(data, parts):
    text = data.decode("utf-8")
    result = []
    for part in parts:
        if isinstance(part, str):
            result.append(part)
        else:
            require(isinstance(part, list) and len(part) == 2, "invalid copy span")
            start, count = part
            require(type(start) is int and type(count) is int and
                    0 <= start < start + count <= len(text), "invalid copy bounds")
            result.append(text[start:start + count])
    return "".join(result).encode("utf-8")


def install(files):
    # All outputs have already been hashed. Never follow or replace an existing path.
    created = []
    try:
        for path, data in files.items():
            with path.open("xb") as handle:
                created.append(path)
                handle.write(data)
    except BaseException:
        for path in reversed(created):
            path.unlink()
        raise


def materialize(source, verify_only):
    manifest = json.loads(read(VENDOR / "UPSTREAM.json"))
    require(manifest["schema"] == "isawitness-runtime-v10" and
            manifest["upstream"] == {"url": URL, "commit": REVISION, "tree": TREE} and
            manifest["upstream_files"].keys() == set(FETCHED), "invalid upstream pin or inventory")
    payload = read(VENDOR / "edits.json")
    digest(payload, manifest["edits_sha256"], "edits.json")
    edits = json.loads(payload)
    require(edits.keys() == set(FETCHED), "invalid edits inventory")
    raw = pins(ROOT / "model/sources/SOURCE-MANIFEST.sha256", "runtime-raw/")
    final = pins(VENDOR / "RUNTIME-SOURCES.sha256", "")
    require(final == pins(ROOT / "model/CANONICAL-SOURCES.sha256", "vendor/lean-sail/"),
            "v10 runtime pins differ from model pins")

    missing = set()
    for base, expected in ((RAW, raw), (VENDOR, final)):
        for directory in (base, base / "Sail"):
            require(directory.resolve() == directory and directory.is_dir(),
                    f"unsafe runtime directory: {directory}")
        for path in base.rglob("*.lean"):
            if ".lake" not in path.relative_to(base).parts and path.name != "lakefile.lean":
                require(path.relative_to(base).as_posix() in expected, f"unexpected source: {path}")
        for name, h in expected.items():
            path = base / name
            if name in FETCHED and not os.path.lexists(path):
                missing.add(path)
            else:
                digest(read(path), h, path)
    if not missing:
        return
    require(not verify_only, "runtime missing; run scripts/fetch-lean-sail")
    original = upstream(source, manifest["upstream_files"])
    files = {}
    for name in FETCHED:
        first = edit(original[name], edits[name]["raw"])
        digest(first, raw[name], RAW / name)
        last = edit(first, edits[name]["v10"])
        digest(last, final[name], VENDOR / name)
        files[RAW / name] = first
        files[VENDOR / name] = last
    install({path: data for path, data in files.items() if path in missing})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", default=os.environ.get("ISAWITNESS_LEAN_SAIL_SOURCE", URL),
                        help="offline Git mirror containing the pinned commit")
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    try:
        # The dependency's .lake and model/.lake can be links to immutable stores.
        # Lock the checkout directory itself, without creating a lock file there.
        fd = os.open(VENDOR, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            materialize(args.source, args.verify_only)
        finally:
            os.close(fd)
    except (KeyError, TypeError, ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"fetch-lean-sail: {exc}\n")


if __name__ == "__main__":
    main()
