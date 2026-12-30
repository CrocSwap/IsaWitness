#!/usr/bin/env python3
"""Unit + integrated git tests and plants for C19 IsaWitness layering boundary check."""
import hashlib
import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import iw_boundary as B

II = "IsaWitness/Forms/New.lean"


def check(path: str, text: str | bytes, expect: str, mode: str = "100644", **kw):
    data = text.encode("utf-8") if isinstance(text, str) else text
    got = B.scan_entry(path, data, mode, **kw)
    if expect == "ok":
        assert not got, f"expected clean for {path} ({text!r}), got {got}"
    else:
        assert expect in got, f"expected {expect!r} for {path} ({text!r}), got {got}"


def git(cwd: Path, *args: str):
    r = subprocess.run(["git", "-C", str(cwd), *args], capture_output=True, text=True)
    assert r.returncode == 0, f"git {args} failed: {r.stderr}"
    return r.stdout.strip()


def test_unit_plants():
    # 1. Upper-layer / L6 / OSWitness / CertiFFI plants
    for text, exp in [
        ("def L6Step := 0", "upper"),
        ("def GuardedRun := 0", "upper"),
        ("def TraceLoop := 1", "upper"),
        ("import CertiFFI.Card.Tools", "upper"),
        ("import OSWitness.Core", "upper"),
        ("def x := CallContract", "upper"),
        ("def run := RunPair", "upper"),
        ("def g := LineCert", "upper"),
        ("def s := CalleeSummary", "upper"),
        ("namespace L6", "retired"),
        ("namespace l6Retry", "retired"),
        ("def l6_step := 0", "retired"),
        ("namespace Foo.Ｌ６", "retired"),
        ("namespace Foo.L\u200d6", "retired"),
        ("def L6foo := 0", "retired"),
    ]:
        check(II, text, exp)
    check("IsaWitness/Forms/NewL6.lean", "def x := 1", "retired")

    # 2. Genuine Sail L6_override AND legitimate lowercase `l6` limb names (positive controls)
    check(II, "def x := Sail.L6_override", "ok")
    check(II, "theorem t : L6_override = L6_override := rfl", "ok")
    check(II, "def addLimbs (l4 l5 l6 l7 : BitVec 64) := l5 + l6", "ok")
    check(II, "theorem seeClean_decodePrefix : True := trivial", "ok")
    check(II, "def a := L6_override\ndef b := L6Step", "upper")

    # 3. TwoRun placement rules
    check(II, "import IsaWitness.Release.TwoRun.X", "pair-review")
    check(II, "namespace TwoRun", "pair-review")
    check("IsaWitness/Forms/TwoRun/Load.lean", "namespace IsaWitness.Forms.TwoRun.Load", "ok")
    check("IsaWitness/Release/TwoRun/AluWord.lean", "theorem pair_alu : True := trivial", "ok")
    check("IsaWitness/Release/Export/TwoRunPairHalves.lean",
          "namespace IsaWitness.Release.Export.TwoRunPairHalves", "ok")
    check("IsaWitness/Release/Export/TwoRunPairHalves.lean", "namespace RunPair", "upper")
    for name in ["StepUpgrade", "SBridge", "SecKeep", "ViewKeep", "RunPair"]:
        check(f"IsaWitness/Release/TwoRun/{name}.lean", "def x := 1", "upper")
        check("IsaWitness/ModelIface/Step/TwoRun/New.lean", f"namespace {name}", "upper")

    # 3b. D2956 Option 1 narrow Step/Release-Export TwoRun module-path exemption + negative-control plants
    # Positive controls: legitimate Step.TwoRun / Step.Export.InstructionFacts.TwoRun paths in allowed callers
    check("IsaWitness/ModelIface/Step/Export/InstructionFacts/TwoRun/Trace/Foo.lean",
          "namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Foo", "ok")
    check("IsaWitness/ModelIface/Step/Export/UserFoo.lean",
          "public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3", "ok")
    check("IsaWitness/ModelIface/Step/Cycle/UserDcZva/ZeroPhysV3Defs.lean",
          "public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3", "ok")
    check("IsaWitness/Release/Export/UserFoo.lean",
          "import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CutUniqueV3", "ok")
    # Negative controls: cross-layer callers citing Step.TwoRun MUST STILL BE REJECTED
    for cross_path in [
        "IsaWitness/ModelIface/Arch/Export/Bad.lean",
        "IsaWitness/ModelIface/Core/Export/Bad.lean",
        "IsaWitness/ModelIface/Decode/Export.lean",
        "IsaWitness/Cycle/Export/Bad.lean",
        "IsaWitness/Forms/Bad.lean",
        "IsaWitness/Chip/Bad.lean",
        "IsaWitness/Release/Instruction/Atomic/Bad.lean",
    ]:
        check(cross_path,
              "import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3", "pair-review")
        check(cross_path,
              "import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Foo", "pair-review")
    # Negative controls: non-Step-module-path TwoRun tokens inside Step/ and Release/Export/ MUST STILL BE REJECTED
    for caller in [
        "IsaWitness/ModelIface/Step/Export/InstructionFacts/TwoRun/Trace/Foo.lean",
        "IsaWitness/ModelIface/Step/Export/UserFoo.lean",
        "IsaWitness/ModelIface/Step/Cycle/Foo.lean",
        "IsaWitness/Release/Export/UserFoo.lean",
    ]:
        check(caller, "import IsaWitness.Release.TwoRun.SturAbort", "pair-review")
        check(caller, "import IsaWitness.Forms.TwoRun.Load", "pair-review")
        check(caller, "export _root_.IsaWitness.ModelIface.Step.TwoRun.SPairAt (tryCatch)", "ok")
        check(caller, "import Other.IsaWitness.ModelIface.Step.TwoRun.X", "pair-review")
        check(caller, "import Other._root_.IsaWitness.ModelIface.Step.TwoRun.X", "pair-review")
        check(caller, "import IsaWitness.ModelIface.Step.TwoRun'", "pair-review")
        check(caller, "import IsaWitness.ModelIface.Step.TwoRun.OtherTwoRun", "pair-review")
        check(caller, "namespace TwoRun", "pair-review")
        check(caller, "def helperTwoRun := 0", "pair-review")
        check(caller, "-- see Release.TwoRun.Foo", "pair-review")

    # 4. Program / image markers (including Unicode NFKC / zero-width obfuscation)
    check("tools/gen.py", 'print("lean_alloc")', "image")
    check("IsaWitness/Signer/T.lean", "def x := 0", "image")
    for tok in [
        "Signer", "secp256k1", "d69f2a75", "07fea54d", "LessThanBit",
        "IscWitness", "LtbV1", "T3N", "mimalloc", "freeobj",
        "Ｓｉｇｎｅｒ", "Si\u200bgner",
    ]:
        check(II, "-- " + tok, "image")

    # 5. Signer ELF address literals + 4-word runs across ALL formats & paths (NO blanket prefix exemptions!)
    for lit in [
        "0x1de470", "0x1_de4_70", str(0x1DE470), bin(0x1DE470),
        "0x2f17c8", "0x12e8a0", "0x1dd444", "0x473000", "0x401000", "0x144d4fe0",
    ]:
        check(II, f"def n := {lit}", "site")
    check(II, "def u := 0x401000 + 0xd65f03c0", "site")
    check(II, "def x := 0xd65f03c0", "ok")
    check(II, "set_option maxHeartbeats 2000000 in\ntheorem p : True := trivial", "ok")
    check(II, "def tick (n : Nat) := n + 1", "ok")

    # 4 real 32-bit words in canonical hex, decimal List Nat, underscored hex, and binary
    w = [0xA940A408, 0x910003FD, 0xD65F03C0, 0xAA0003E1]
    formats = [
        f"def w : List (BitVec 32) := [{', '.join(f'0x{x:08x}#32' for x in w)}]",
        f"def w : List Nat := [{', '.join(str(x) for x in w)}]",
        f"def w := [{', '.join(f'0x{(x >> 16):04x}_{(x & 0xffff):04x}' for x in w)}]",
        f"def w := [{', '.join(bin(x) for x in w)}]",
    ]
    pin = hashlib.sha256(b"a940a408:910003fd:d65f03c0:aa0003e1").hexdigest()
    for src in formats:
        check("IsaWitness/Arch/Neutral.lean", src, "word-run")
        check("IsaWitness/Chip/Example.lean", src, "word-run")
        check("IsaWitness/Forms/Extra/Data.lean", src, "word-run")
        check("IsaWitness/ModelIface/Decode/New.lean", src, "word-run")
        # Reviewer-2 MED: universal word-run above lexical exemption (default empty pins!)
        check("docs/statements/Test.md", src, "word-run")
        check("tools/checks/test-helper.py", src, "word-run")
        # External word-pin also catches every format!
        check("IsaWitness/Chip/Example.lean", src, "word-pin", word_pins=frozenset({pin}))

    # Exact (path, mode, blob_oid, allowed_issues) exception: passes ONLY exact OID, never bypasses word-pin/image/upper
    gb10_data = "def midr := 4193781\n"
    gb10_exc = {
        "IsaWitness/Chip/Interface/GB10Data.lean": (
            "100644", B.git_blob_oid(gb10_data.encode()), frozenset({"site", "word-run"})
        )
    }
    check("IsaWitness/Chip/Interface/GB10Data.lean", gb10_data, "ok", exceptions=gb10_exc)
    # 1-byte modification invalidates the exact exception
    check("IsaWitness/Chip/Interface/GB10Data.lean", gb10_data + "-- edit\n", "site", exceptions=gb10_exc)
    # Even exact exception cannot bypass word-pin
    w_exc = {
        "IsaWitness/Chip/Interface/GB10Data.lean": (
            "100644", B.git_blob_oid(formats[0].encode()), frozenset({"site", "word-run"})
        )
    }
    check("IsaWitness/Chip/Interface/GB10Data.lean", formats[0], "word-pin",
          word_pins=frozenset({pin}), exceptions=w_exc)

    # Default exceptions file: exact model/Sail symlinks + NAMESPACES.tsv present
    default_exc = B.load_exceptions()
    assert "model/Sail" in default_exc and "model/Sail.lean" in default_exc and "NAMESPACES.tsv" in default_exc
    check("model/Sail", b"../vendor/sail-arm/Sail", "mode", mode="120000", exceptions=default_exc)
    # Fail-closed on missing explicit pins
    try:
        B.load_word_pins("/nonexistent/c19-pins.sha256")
        raise AssertionError("expected ValueError on missing explicit pins")
    except ValueError:
        pass

    # 6. Universal derived / binary / NUL / ELF / host-capture / mode checks
    for p, content, exp in [
        ("IsaWitness/Forms/X.lean", "def vdso" + "ImageWords := []", "derived"),
        ("IsaWitness/Forms/X.lean", 'def x := "7f454c46' + '020101"', "derived"),
        ("IsaWitness/Forms/X.lean", b"\x7fELF\x02\x01\x01", "derived"),
        ("IsaWitness/Forms/SignerFacts/Data0.lean", "", "derived"),
        ("IsaWitness/Forms/X.so", "fake", "derived"),
        ("IsaWitness/Forms/gb10-host.txt", "x", "derived"),
        ("docs/tmp.out", "capture", "derived"),
        ("docs/statements/New.elf", b"\x7fELF\x02\x01\x01\x00", "derived"),
        ("inputs/obs.dat", b"\x00" * 1000, "derived"),
        ("inputs/obs.dat", b"\x00" * 1000, "binary-review"),
    ]:
        check(p, content, exp)

    gb10_rows = "\n".join([
        "0 c000 00000000410fd871",
        "0 c001 SIGILL",
        "0 c002 SIGILL",
        "0 c005 0000000080000000",
    ] * 280) + "\n"
    check("inputs/host.tsv", gb10_rows, "host-capture")
    check("docs/statements/host-sneak.tsv", gb10_rows, "host-capture")

    link_target = b"../other"
    check("IsaWitness/Forms/Link.lean", link_target, "mode", mode="120000")
    exc = {"IsaWitness/Forms/Link.lean": ("120000", B.git_blob_oid(link_target), frozenset({"mode"}))}
    check("IsaWitness/Forms/Link.lean", link_target, "ok", mode="120000", exceptions=exc)
    check("IsaWitness/Forms/Link.lean", b"../tampered", "mode", mode="120000", exceptions=exc)
    check("docs/statements/d2544-layercut/d2544-layercut.diff", "-def L6Step := 0\n", "ok")


def test_integrated_git_and_fail_closed():
    with tempfile.TemporaryDirectory(prefix="test-c19-") as tmp:
        repo = Path(tmp) / "repo"
        repo.mkdir()
        git(repo, "init", "-q")
        git(repo, "config", "user.name", "test")
        git(repo, "config", "user.email", "test@local")

        (repo / "IsaWitness/Forms").mkdir(parents=True)
        (repo / "IsaWitness/Forms/Clean.lean").write_text(
            "def addLimb (l5 l6 : BitVec 64) := l5 + l6\n", encoding="utf-8"
        )
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", "base")
        base = git(repo, "rev-parse", "HEAD")

        assert B.main([str(repo), base]) == 0

        # Plant 1: symlink commit -> rejected in BOTH diff and full-tree modes
        os.symlink("Clean.lean", repo / "IsaWitness/Forms/Sym.lean")
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", "plant symlink")
        c_sym = git(repo, "rev-parse", "HEAD")
        assert B.main([str(repo), c_sym, "--base", base]) == 1
        assert B.main([str(repo), c_sym]) == 1

        # Plant 2: ELF in docs/statements/New.elf -> rejected in BOTH diff and full-tree modes
        git(repo, "reset", "--hard", "-q", base)
        (repo / "docs/statements").mkdir(parents=True)
        (repo / "docs/statements/New.elf").write_bytes(b"\x7fELF\x02\x01\x01\x00")
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", "plant elf")
        c_elf = git(repo, "rev-parse", "HEAD")
        assert B.main([str(repo), c_elf, "--base", base]) == 1
        assert B.main([str(repo), c_elf]) == 1

        # Plant 2b: same-OID regular (100644) -> symlink (120000) mode-only change!
        git(repo, "reset", "--hard", "-q", base)
        (repo / "IsaWitness/Forms/Target.txt").write_text("Clean.lean", encoding="utf-8")
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", "add regular file whose content equals symlink target")
        base_mode = git(repo, "rev-parse", "HEAD")
        (repo / "IsaWitness/Forms/Target.txt").unlink()
        os.symlink("Clean.lean", repo / "IsaWitness/Forms/Target.txt")
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", "mode-only 100644 -> 120000 same blob OID")
        c_mode = git(repo, "rev-parse", "HEAD")
        assert B.ls_tree_entries(repo, base_mode)["IsaWitness/Forms/Target.txt"][1] == B.ls_tree_entries(repo, c_mode)["IsaWitness/Forms/Target.txt"][1]
        assert B.main([str(repo), c_mode, "--base", base_mode]) == 1

        rw_spec = importlib.util.spec_from_file_location("rwcheck_real", HERE / "rwcheck.py")
        rw_real = importlib.util.module_from_spec(rw_spec)
        rw_spec.loader.exec_module(rw_real)
        rw_real.Tree.read_runtime = lambda self: None  # the toy repositories below hold no Sail runtime files
        ns_empty = rw_real.Namespaces("")
        t_old = rw_real.Tree(str(repo), base_mode, ns_empty)
        t_new = rw_real.Tree(str(repo), c_mode, ns_empty)
        v_mode = {"C19 boundary": []}
        f_mode = {}
        rw_real.boundary_check(t_new, t_old, v_mode, f_mode)
        assert any("Target.txt" in x and "mode" in x for x in v_mode["C19 boundary"]), f"rwcheck missed mode-only plant: {v_mode}"

        # Plant 3: fail-closed test on rwcheck.py when iw_boundary.py is missing
        chk_dir = Path(tmp) / "missing_chk"
        chk_dir.mkdir()
        shutil.copy2(HERE / "rwcheck.py", chk_dir / "rwcheck.py")
        spec = importlib.util.spec_from_file_location("rwcheck_missing", chk_dir / "rwcheck.py")
        rwm = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(rwm)
        v = {"C19 boundary": []}
        facts = {}
        rwm.boundary_check(None, None, v, facts)
        assert v["C19 boundary"] and "missing" in v["C19 boundary"][0].lower(), f"not fail-closed: {v}"


def main():
    t0 = time.monotonic()
    test_unit_plants()
    test_integrated_git_and_fail_closed()
    dt = (time.monotonic() - t0) * 1000
    print(f"test-iw-boundary.py: ALL PASS ({dt:.1f} ms)")


if __name__ == "__main__":
    main()
