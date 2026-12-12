# SPDX-FileCopyrightText: 2026 Crocodile Labs Inc.
# SPDX-License-Identifier: Apache-2.0
"""Exact compiled-memory receipts with rechecked form ownership."""

from hashlib import sha256
import json
from pathlib import Path

from package_layout import ARTIFACT_VIEW

from liftability import save_text


def digest(data):
    return sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def valid(row, module):
    if not isinstance(row, dict) or row.get("module") != module:
        return False
    if set(row) != {"module", "mode", "owned", "checked"}:
        return False
    mode, owned, checked = row["mode"], row["owned"], row["checked"]
    return (mode in ("always", "never", "linked")
            and isinstance(checked, bool)
            and isinstance(owned, list)
            and all(isinstance(name, str) for name in owned)
            and (mode == "linked" or not owned and checked == (mode == "always")))


def selected(row, linked):
    return row["mode"] == "always" or not linked.isdisjoint(row["owned"])


def read_receipt(path, key, module):
    try:
        receipt = json.loads(path.read_text())
    except (OSError, ValueError):
        return None
    if not isinstance(receipt, dict) or receipt.get("key") != key:
        return None
    row = receipt.get("row")
    if valid(row, module) and receipt.get("sha256") == digest([key, row]):
        return row
    return None


def write_receipts(cache, entries):
    if not entries:
        return
    cache.mkdir(parents=True, exist_ok=True)
    for key, row in entries:
        receipt = {"key": key, "row": row, "sha256": digest([key, row])}
        save_text(cache / f"{key}.json", lambda stream: json.dump(receipt, stream, separators=(",", ":")))


def check(directory, modules, linked, root, run, timeout, cache, fingerprints):
    script = root / "scripts" / "MemoryBoundary.lean"
    links, names, report, inventory = (directory / name for name in (
        "memory-links", "memory-modules", "memory-report.json", "memory-ownership.json"))
    linked = set(linked)
    links.write_text("".join(name + "\n" for name in sorted(linked)))
    keys = {}
    owned = set()
    pending = set(modules)
    if cache is not None:
        # Preserve exact QueryDraw, liftability and proof keys. Include both
        # components of the compiled-memory scanner in this receipt policy.
        policy = sha256(script.read_bytes() + b"\0" + Path(__file__).read_bytes()).hexdigest()
        keys = {name: digest([policy, fingerprints[name]]) for name in modules}
        for module, key in keys.items():
            row = read_receipt(cache / f"{key}.json", key, module)
            if row is not None:
                if selected(row, linked):
                    if not row["checked"]:
                        continue
                    owned.add(module)
                pending.remove(module)
    entries = []
    if pending:
        names.write_text("".join(name + "\n" for name in sorted(pending)))
        args = [names, links, report]
        if cache is not None:
            args.append(inventory)
        run("lake", "env", "lean", "-j1", "-M12288", "--run", script,
            root / ARTIFACT_VIEW, *args, timeout=timeout())
        result = json.loads(report.read_text())
        if result["findings"]:
            diagnostics = [f"{row['module']}: {row['declaration']} references {row['dependency']}"
                           for row in result["findings"]]
            raise ValueError("FORM MEMORY BOUNDARY failed\n" + "\n".join(diagnostics))
        scanned = set(result["modules"])
        if not scanned <= pending or len(scanned) != len(result["modules"]):
            raise ValueError("compiled form ownership inventory disagreement")
        owned.update(scanned)
        if cache is not None:
            rows = json.loads(inventory.read_text())
            unrecorded = set(pending)
            for row in rows:
                name = row.get("module") if isinstance(row, dict) else None
                if (not isinstance(name, str) or name not in unrecorded or not valid(row, name)
                        or selected(row, linked) != (name in scanned)
                        or row["checked"] != (name in scanned)):
                    raise ValueError("invalid compiled form ownership receipt")
                unrecorded.remove(name)
                entries.append((keys[name], row))
            if unrecorded:
                raise ValueError("incomplete compiled form ownership receipt")
    print(f"FORM MEMORY BOUNDARY passed on {len(owned)} modules "
          f"({len(pending)} scanned, {len(modules) - len(pending)} exact receipts reused).", flush=True)
    return owned, entries
