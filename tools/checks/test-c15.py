#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plant tests for rwcheck.py C15 banned-tactic scan (D874, Doug D2957/D2958)."""
import importlib.util
from pathlib import Path

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("rwcheck", ROOT / "rwcheck.py")
rw = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rw)


class FakeTree:
    def __init__(self, sources):
        self._s = sources

    def source(self, m):
        return self._s[m]


def run_c15(src):
    v = {"C15 banned-tactic": []}
    facts = {}
    rw.banned_tactics(FakeTree({"Test.Mod": src}), {"Test.Mod"}, v, facts)
    return v["C15 banned-tactic"]


def main():
    for name, src, expect_sub in [
        ("bv_decide", "theorem t : 1 = 1 := by bv_decide\n", "bv_decide"),
        ("native_decide", "theorem t : 1 = 1 := by native_decide\n", "native_decide"),
        ("bare-ofReduceBool", "open Lean in theorem t := ofReduceBool\n", "ofReduceBool"),
        ("qual-ofReduceBool", "theorem t := Lean.ofReduceBool\n", "Lean.ofReduceBool"),
        ("guillemet-bv_decide", "theorem t : True := by «bv_decide»\n", "bv_decide"),
        ("raw-string-quote", 'def r := r#"a " b"#\ntheorem t : True := by bv_decide\n', "bv_decide"),
        ("interp-code", 'def s := s!"val = {by native_decide}"\n', "native_decide"),
        ("interp-nested", 'def s := s!"a {s!"b {ofReduceBool}"}"\n', "ofReduceBool"),
        ("char-quote", "def q := '\"'\ntheorem t : True := by bv_decide\n", "bv_decide"),
    ]:
        hits = run_c15(src)
        assert hits and any(expect_sub in h for h in hits), f"[{name}] expected {expect_sub}, got {hits}"

    for name, src in [
        ("lean-banned-list-strings", 'def banned : List String := ["bv_decide", "native_decide", "ofReduceBool", "Lean.ofReduceBool"]\n'),
        ("raw-string", 'def r := r#"bv_decide " native_decide ofReduceBool"#\n'),
        ("interp-plain", 'def s := s!"banned: bv_decide {{native_decide}} ofReduceBool"\n'),
        ("comments", "/-- no bv_decide /- native_decide -/ -/\ndef ok := 1 -- ofReduceBool\n"),
        ("idents", "def no_bv_decide := 1\ndef bv_decide' := 2\ndef ofReduceBoolName := 3\n"),
    ]:
        hits = run_c15(src)
        assert not hits, f"[{name}] expected clean, got {hits}"

    print("IW rwcheck C15 plants: ALL 14 CASES PASSED")


if __name__ == "__main__":
    main()
