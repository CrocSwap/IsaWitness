#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""tools/checks/release_changelog.py  (Doug D2467 P2)

Zero-build `.olean` interface & trust changelog generator between two sealed
IsaWitness stores (or worktrees). Inspects all `*.Export.*` and `Release.Signed`
modules via `tools/checks/env_diff.lean` and emits Markdown covering:
  1. Export modules added / removed
  2. Public declarations added / removed (explicit vocab removals)
  3. Statement / type signature changes (`ConstantInfo.type` diff)
  4. Changed definition bodies (`ConstantInfo.value?` diff with identical type)
  5. Axiom-set changes on exported claims & any non-std3 axioms in the loaded env (M3)
"""
import argparse
import hashlib
import os
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path

ENV_DIFF_LEAN = Path(__file__).resolve().parent / "env_diff.lean"


def discover_export_modules(root: Path):
    base = root / "IsaWitness"
    if not base.is_dir():
        return []
    mods = []
    for p in sorted(base.rglob("*.lean")):
        rel = p.relative_to(root).with_suffix("")
        parts = rel.parts
        mod = ".".join(parts)
        if "Export" in parts or mod == "IsaWitness.Release.Signed":
            mods.append(mod)
    return mods


def build_lean_path(store: Path, extra_paths=None):
    parts = []
    for sub in (".lake/build/lib/lean", "model/.lake/build/lib/lean"):
        d = store / sub
        if d.is_dir():
            parts.append(str(d))
    if extra_paths:
        parts.extend(str(p) for p in extra_paths)
    if store.is_dir() and not parts:
        parts.append(str(store))
    return ":".join(parts)



def compile_env_diff(td: Path, lean_bin="lean") -> Path:
    c_path = td / "env_diff.c"
    exe_path = td / "env_diff"
    r1 = subprocess.run(
        [lean_bin, "-c", str(c_path), str(ENV_DIFF_LEAN)],
        capture_output=True, text=True, timeout=120,
    )
    if r1.returncode != 0:
        raise RuntimeError(f"lean -c env_diff.lean failed (rc={r1.returncode}):\n{r1.stderr}\n{r1.stdout}")
    leanc_bin = str(Path(lean_bin).with_name("leanc")) if "/" in lean_bin else "leanc"
    r2 = subprocess.run(
        [leanc_bin, "-O2", str(c_path), "-o", str(exe_path)],
        capture_output=True, text=True, timeout=120,
    )
    if r2.returncode != 0:
        raise RuntimeError(f"leanc env_diff.c failed (rc={r2.returncode}):\n{r2.stderr}\n{r2.stdout}")
    return exe_path

def snapshot_store(store: Path, modules, lean_bin="lean", chunk_size=15, extra_lean_paths=None, env_diff_exe=None):
    if not modules:
        return {}, set()
    env = os.environ.copy()
    lp = build_lean_path(store, extra_lean_paths)
    if env.get("LEAN_PATH"):
        lp = lp + ":" + env["LEAN_PATH"]
    env["LEAN_PATH"] = lp

    rows = {}
    non_std3_axioms = set()
    counter = [0]
    with tempfile.TemporaryDirectory(prefix="envdiff-") as td:
        exe = Path(env_diff_exe) if env_diff_exe else compile_env_diff(Path(td), lean_bin=lean_bin)
        queue = [modules[i:i + chunk_size] for i in range(0, len(modules), chunk_size)]
        while queue:
            chunk = queue.pop(0)
            idx = counter[0]
            counter[0] += 1
            out_tsv = Path(td) / f"c{idx}.tsv"
            cmd = [str(exe), str(out_tsv), *chunk]
            r = subprocess.run(
                cmd,
                env=env, capture_output=True, text=True, timeout=300,
            )
            if r.returncode in (-9, 137) and len(chunk) > 1:
                mid = len(chunk) // 2
                queue.insert(0, chunk[mid:])
                queue.insert(0, chunk[:mid])
                continue
            if r.returncode != 0:
                raise RuntimeError(
                    f"env_diff.lean failed on {store} (chunk {idx}, mods={chunk}, rc={r.returncode}):\n{r.stderr}\n{r.stdout}"
                )
            lines = out_tsv.read_text(encoding="utf-8").splitlines()
            for ln in lines[1:]:
                if not ln.strip():
                    continue
                tag, mod, name, kind, th, vh, ax, tstr = ln.split("\t", 7)
                if tag == "AXIOM":
                    non_std3_axioms.add(name)
                elif tag == "DECL":
                    rows[(mod, name)] = {
                        "module": mod, "name": name, "kind": kind,
                        "type_hash": th, "val_hash": vh, "axioms": ax, "type_str": tstr,
                    }
    return rows, non_std3_axioms


def diff_snapshots(old_mods, new_mods, old_rows, new_rows, old_ax, new_ax):
    old_mset, new_mset = set(old_mods), set(new_mods)
    mods_added = sorted(new_mset - old_mset)
    mods_removed = sorted(old_mset - new_mset)

    old_keys, new_keys = set(old_rows), set(new_rows)
    decls_added = sorted(new_keys - old_keys)
    decls_removed = sorted(old_keys - new_keys)

    type_changed = []
    body_changed = []
    axiom_changed = []
    for k in sorted(old_keys & new_keys):
        o, n = old_rows[k], new_rows[k]
        if o["kind"] != n["kind"] or o["type_hash"] != n["type_hash"]:
            type_changed.append((k, o, n))
        elif o["val_hash"] != n["val_hash"] and o["kind"] in ("def", "opaque"):
            body_changed.append((k, o, n))
        if o["axioms"] != n["axioms"]:
            axiom_changed.append((k, o, n))

    return {
        "mods_added": mods_added,
        "mods_removed": mods_removed,
        "decls_added": decls_added,
        "decls_removed": decls_removed,
        "type_changed": type_changed,
        "body_changed": body_changed,
        "axiom_changed": axiom_changed,
        "non_std3_old": sorted(old_ax),
        "non_std3_new": sorted(new_ax),
        "non_std3_added": sorted(new_ax - old_ax),
    }


def render_markdown(diff, old_tag, new_tag, old_rev, new_rev, commit_count=None):
    ts = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    out = [
        f"# Release Changelog: {new_tag}",
        "",
        f"- **Tag:** `{new_tag}` (`{new_rev[:11]}`)",
        f"- **Previous:** `{old_tag}` (`{old_rev[:11]}`)",
        f"- **Generated:** `{ts}`",
    ]
    if commit_count is not None:
        out.append(f"- **Commits:** {commit_count}")
    out += [
        "",
        "## Summary",
        f"- Export modules added: **{len(diff['mods_added'])}**",
        f"- Export modules removed: **{len(diff['mods_removed'])}**",
        f"- Public declarations added: **{len(diff['decls_added'])}**",
        f"- Public declarations removed: **{len(diff['decls_removed'])}**",
        f"- Statement / type changes: **{len(diff['type_changed'])}**",
        f"- Definition-body-only changes (reduction risk): **{len(diff['body_changed'])}**",
        f"- Axiom-set changes on exported claims (trust): **{len(diff['axiom_changed'])}**",
        f"- Non-std3 axioms in new environment (trust): **{len(diff['non_std3_new'])}** (+{len(diff['non_std3_added'])} new)",
        "",
    ]

    if diff["non_std3_new"]:
        out.append("## Non-Std3 Axioms in Loaded Environment (TRUST)")
        for ax in diff["non_std3_new"]:
            mark = " (NEW)" if ax in diff["non_std3_added"] else ""
            out.append(f"- `{ax}`{mark}")
        out.append("")

    if diff["axiom_changed"]:
        out.append("## Axiom-Set Changes on Exported Claims (TRUST)")
        for (mod, name), o, n in diff["axiom_changed"]:
            out.append(f"- `{name}` (`{mod}`): `{o['axioms']}` -> `{n['axioms']}`")
        out.append("")

    if diff["mods_removed"]:
        out.append("## Export Modules Removed (BREAKING / VOCAB)")
        for m in diff["mods_removed"]:
            out.append(f"- `{m}`")
        out.append("")

    if diff["decls_removed"]:
        out.append("## Public Declarations Removed (BREAKING / VOCAB)")
        for mod, name in diff["decls_removed"]:
            out.append(f"- `{name}` (in `{mod}`)")
        out.append("")

    if diff["type_changed"]:
        out.append("## Statement / Type Changes (BREAKING)")
        for (mod, name), o, n in diff["type_changed"]:
            out.append(f"- `{name}` (`{mod}`, `{o['kind']}` -> `{n['kind']}`):")
            out.append(f"  - old: `{o['type_str']}`")
            out.append(f"  - new: `{n['type_str']}`")
        out.append("")

    if diff["body_changed"]:
        out.append("## Changed Definition Bodies (Same Type, Reduction Risk)")
        for (mod, name), o, n in diff["body_changed"]:
            out.append(f"- `{name}` (`{mod}`, `{n['kind']}`: body changed)")
        out.append("")

    if diff["mods_added"]:
        out.append("## Export Modules Added")
        for m in diff["mods_added"]:
            out.append(f"- `{m}`")
        out.append("")

    if diff["decls_added"]:
        out.append("## Public Declarations Added")
        limit = 200
        for mod, name in diff["decls_added"][:limit]:
            out.append(f"- `{name}` (in `{mod}`)")
        if len(diff["decls_added"]) > limit:
            out.append(f"- ... and {len(diff['decls_added']) - limit} more")
        out.append("")

    out.append("_Note: type/body change detection uses FNV-1a 64 over printed Expr (non-adversarial diffing, not a cryptographic integrity hash)._")
    out.append("")
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser(description="Doug D2467 zero-build .olean release changelog generator")
    ap.add_argument("--old-store", required=True)
    ap.add_argument("--new-store", required=True)
    ap.add_argument("--old-tag", default="prev")
    ap.add_argument("--new-tag", default="v0.1")
    ap.add_argument("--old-rev", default="00000000000")
    ap.add_argument("--new-rev", default="00000000000")
    ap.add_argument("--out", required=True)
    ap.add_argument("--modules", nargs="*", help="Explicit module list (for plant tests)")
    ap.add_argument("--lean", default="lean")
    args = ap.parse_args()

    old_s, new_s = Path(args.old_store), Path(args.new_store)
    if args.modules:
        old_mods = list(args.modules)
        new_mods = list(args.modules)
    else:
        old_mods = discover_export_modules(old_s)
        new_mods = discover_export_modules(new_s)

    def _artifact_sig(store: Path, mod: str):
        base = store / ".lake/build/lib/lean" / mod.replace(".", "/")
        tr = base.with_suffix(".trace")
        ol = base.with_suffix(".olean")
        if not (tr.is_file() and ol.is_file()):
            return None
        return (
            hashlib.sha256(tr.read_bytes()).hexdigest(),
            hashlib.sha256(ol.read_bytes()).hexdigest(),
        )

    common = set(old_mods) & set(new_mods)
    unchanged = set()
    for m in common:
        s_old = _artifact_sig(old_s, m)
        if s_old is not None and s_old == _artifact_sig(new_s, m):
            unchanged.add(m)

    old_scan = [m for m in old_mods if m not in unchanged]
    new_scan = [m for m in new_mods if m not in unchanged]
    with tempfile.TemporaryDirectory(prefix="envdiff-bin-") as btd:
        exe = compile_env_diff(Path(btd), lean_bin=args.lean) if (old_scan or new_scan) else None
        old_rows, old_ax = snapshot_store(old_s, old_scan, lean_bin=args.lean, env_diff_exe=exe)
        new_rows, new_ax = snapshot_store(new_s, new_scan, lean_bin=args.lean, env_diff_exe=exe)
    diff = diff_snapshots(old_mods, new_mods, old_rows, new_rows, old_ax, new_ax)
    md = render_markdown(diff, args.old_tag, args.new_tag, args.old_rev, args.new_rev)
    out_p = Path(args.out)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(md, encoding="utf-8")
    digest = hashlib.sha256(md.encode("utf-8")).hexdigest()
    print(
        f"release_changelog: {args.old_tag}->{args.new_tag} "
        f"mods(+{len(diff['mods_added'])}/-{len(diff['mods_removed'])}) "
        f"decls(+{len(diff['decls_added'])}/-{len(diff['decls_removed'])}) "
        f"type_chg={len(diff['type_changed'])} body_chg={len(diff['body_changed'])} "
        f"ax_chg={len(diff['axiom_changed'])} non_std3={len(diff['non_std3_new'])} "
        f"sha256={digest[:12]} -> {out_p}"
    )


if __name__ == "__main__":
    main()
