#!/usr/bin/env python3
"""C19 IsaWitness layering boundary check (Doug D2533 / D2543 / D2544 / D2546).

Enforces that IsaWitness contains only L1 (architecture facts over the Sail model)
and L2 (chip data):
- Mandatory fail-closed execution from rwcheck.py.
- Universal derived/binary/NUL/ELF/host-capture/mode scan BEFORE any exemptions.
- Normalized bounded NUM_RE integer parsing (hex, underscored hex, binary, octal,
  decimal) for both signer ELF site checks, 4-word 32-bit runs, and external
  4-word SHA-256 pins.
- NO blanket prefix numeric exemptions: every exception is an exact
  (path, mode, git_blob_sha1, allowed_issues) entry in iw_boundary_exceptions.json,
  and NEVER exempts derived, binary-review, host-capture, or word-pin.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import unicodedata
from pathlib import Path


def norm(text: str) -> str:
    if text.isascii():
        return text
    return "".join(c for c in unicodedata.normalize("NFKC", text)
                   if unicodedata.category(c) != "Cf")


def git_blob_oid(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


# Signer / program-specific markers (case-insensitive except Isc/isc)
IMAGE_RE = re.compile(
    r"signer|secp256|is_?canonical|less_?than_?bit|free_?obj|"
    r"\blean_(?:alloc|inc|dec|apply)|d69f2a75|07fea54d|mimalloc|"
    r"(?:^|[^a-z])(?:ltb|(?-i:Isc(?=[^a-z]|$)|isc(?=[^a-zA-Z]|$))|t3n)",
    re.I,
)

# Upper-layer / L6 / OSWitness / CertiFFI markers
HIGHER_RE = re.compile(
    r"L6|Guarded(?:Step|Run)|RunGuard|CallRule|LoopRule|TraceLoop|ProgramRun|"
    r"(?<!Two)RunPair|CallContract|LineCert|CalleeSummary|ClaimCard|StepGrade|"
    r"StepUpgrade|SBridge|SecKeep|ViewKeep|CT0|\.Grades\b|"
    r"\.Release\.TwoRun\.(?:SBridge|Bridge|ViewKeep|StepUpgrade|SecKeep)|"
    r"OSWitness|CertiFFI"
)

# Retired L6 token in .lean files: rejects L6, l6Retry, l6_step, l6-foo, .l6,
# but allows legitimate lowercase limb identifiers like `l6 : BitVec 64`.
OLD_L6_RE = re.compile(r"L6|(?<![a-zA-Z0-9])l6(?:[A-Z_-]|\.)")
OLD_L6_PATH_RE = re.compile(r"(?:^|/)l6(?:[^a-z0-9]|$)|L6")

# Genuine Sail identifier exemption (D2546)
SAIL_L6_OVERRIDE_RE = re.compile(r"\bL6_override\b")

# Derived / binary / host-dump paths and magic bytes (D2543)
DERIVED_PATH_RE = re.compile(
    r"(?i)(?:^|/)(?:SignerImage\.lean|SignerFacts(?:/Data\d+)?\.lean|"
    r"vdso[^/]*\.(?:bin|so)|.*\.(?:elf|so|o|bin|dump)|gb10-.*\.txt)$"
)
DERIVED_EXTS = (".out", ".log", ".st", ".dis", ".dmp")

# Host-capture row signatures (e.g. GB10 id-registers.tsv: `<cpu> <4hex> <16hex|SIGILL>`)
HOST_SYSREG_ROW_RE = re.compile(r"(?m)^[0-9]+[ \t]+[0-9a-fA-F]{4}[ \t]+(?:[0-9a-fA-F]{16}|SIGILL)[ \t]*$")
HOST_CPUINFO_RE = re.compile(r"(?m)^(?:BogoMIPS|CPU implementer|CPU architecture|CPU variant)\s*:")

# Normalized bounded integer literal scanner (hex, binary, octal, >=6-digit decimal)
NUM_RE = re.compile(r"(?<!\w)(?:0[xX][0-9a-fA-F_]+|0[bB][01_]+|0[oO][0-7_]+|[0-9][0-9_]{5,})(?!\w)")
HEARTBEAT_RE = re.compile(r"(?m)^[ \t]*set_option[ \t]+maxHeartbeats[ \t]+[0-9_]+(?=[ \t]*(?:in\b|--|$))")

# Signer ELF PT_LOAD ranges (p2 07fea54d + v2 d69f2a75) and known non-page-aligned sites
ELF_LO, ELF_HI = 0x12E0C0, 0x431A50
EXTRA_SITES = frozenset({
    0x473000, 0x480000, 0xAAAAD5A40000,
    1237184, 1237592, 1237656, 1237684, 1238188, 1239068, 1239168, 1239172,
    1239196, 1239200, 1239324, 1239325, 1239876, 1239988, 1240252, 1241000,
    1251236, 1251240, 1255980, 1255984, 1257336, 1257340, 1334312, 1335752,
    1368508, 1368640, 1724416, 1724992, 1740344, 1806100, 1806104, 1875968,
    1878136, 1878512, 1891956, 1891960, 1891992, 1891996, 1893488, 1959024,
    1959068, 1959080, 1959084, 1959128, 1959164, 1959168, 1959208, 1959236,
    1959252, 2925388, 2925400, 3035996, 3036364, 3077036, 3078532, 3086708,
    3794832, 4212928, 4213120, 4332112, 4397648, 4443008, 4463184, 4561944,
    4566424, 4566672, 4573768, 4573776, 4573976, 4573984, 4639464, 4639616,
    4665344, 4668864, 4668880, 4668888, 4669112, 4669176, 4784128, 4817720,
    4817872, 4817920, 4817928, 4817944, 4817952, 4817992, 4818000, 4849664,
    16914836, 33554433, 67108863, 268369920, 268386304, 268402688,
    335917656, 335961028, 340393984, 340423064, 340611040,
})

# Issues that can NEVER be exempted by iw_boundary_exceptions.json
UNEXEMPTABLE = frozenset({"derived", "binary-review", "host-capture", "word-pin"})

# Allowed TwoRun paths in IsaWitness
TWORUN_FILE_RE = re.compile(
    r"^IsaWitness/(?:Forms/(?:Export/TwoRun|Interface/STwoRunE)|"
    r"ModelIface/(?:Step|Core)/Export/TwoRun\w+|"
    r"Release/Export/TwoRun\w+)\.lean$"
)
TWORUN_PREFIXES = (
    "IsaWitness/Forms/TwoRun/",
    "IsaWitness/ModelIface/Step/TwoRun/",
    "IsaWitness/Release/TwoRun/",
    "IsaWitness/Base/",
)
# Legitimate Step-layer TwoRun module/declaration paths allowed inside Step/ and Release/Export/
STEP_TWORUN_REF_RE = re.compile(
    r"(?<![\w.'])(?:_root_\.)?IsaWitness\.ModelIface\.Step\."
    r"(?:Export\.InstructionFacts\.)?TwoRun(?![\w'])"
)
STEP_TWORUN_CALLER_PREFIXES = (
    "IsaWitness/ModelIface/Step/",
    "IsaWitness/Release/Export/",
)

# Plain-text statement/checker files that skip lexical checks (NEVER skip derived/binary/mode/host-capture/word-pin)
LEXICAL_EXEMPT_DOCS_EXTS = (".diff", ".lean.txt", ".md", ".sh", ".sha256")
LEXICAL_EXEMPT_DOCS_NAMES = frozenset({"SHA256SUMS", "SIGNED-REFSET.tsv", "NAMEMAP.tsv", "PINNED.txt"})
LEXICAL_EXEMPT_CHECKS = frozenset({
    "tools/checks/iw_boundary.py",
    "tools/checks/iw_boundary_exceptions.json",
    "tools/checks/test-iw-boundary.py",
    "tools/checks/rwcheck.py",
    "tools/checks/release_cut.py",
    "tools/checks/release_changelog.py",
    "tools/checks/isaw-admit.py",
    "tools/checks/landcheck",
    "tools/checks/land.sh",
})

SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")


SELF_WORD_EXEMPT = frozenset({
    "tools/checks/iw_boundary.py",
    "tools/checks/iw_boundary_exceptions.json",
    "tools/checks/test-iw-boundary.py",
})


def is_lexical_exempt(path: str) -> bool:
    if path.startswith("vendor/"):
        return True
    if path in LEXICAL_EXEMPT_CHECKS:
        return True
    if path.startswith("docs/statements/"):
        base = path.rsplit("/", 1)[-1]
        if base in LEXICAL_EXEMPT_DOCS_NAMES or path.endswith(LEXICAL_EXEMPT_DOCS_EXTS):
            return True
    return False


def load_word_pins(pins_path: str | Path | None = None) -> frozenset[str]:
    explicit = pins_path or os.environ.get("ISAW_C19_WORD_PINS")
    path = Path(explicit) if explicit else (Path(__file__).resolve().parent / "c19-word-pins.sha256")
    if not path.is_file():
        raise ValueError(f"C19 word-pin file missing (fail-closed): {path}")
    out = set()
    for ln in path.read_text(encoding="utf-8").splitlines():
        s = ln.strip().split("#", 1)[0].strip()
        if not s:
            continue
        tok = s.split()[0].lower()
        if not SHA256_HEX_RE.match(tok):
            raise ValueError(f"malformed sha256 pin in {path}: {tok!r}")
        out.add(tok)
    if explicit and not out:
        raise ValueError(f"configured word-pin file is empty: {path}")
    return frozenset(out)


def load_exceptions(exc_path: str | Path | None = None) -> dict[str, tuple[str, str, frozenset[str]]]:
    """Exact (path -> (mode, git_blob_sha1, allowed_issues)) exceptions."""
    p = Path(exc_path) if exc_path else (Path(__file__).resolve().parent / "iw_boundary_exceptions.json")
    if not p.is_file():
        if exc_path:
            raise ValueError(f"configured exceptions file missing: {p}")
        return {}
    raw = json.loads(p.read_text(encoding="utf-8"))
    out: dict[str, tuple[str, str, frozenset[str]]] = {}
    for k, v in raw.items():
        if not (isinstance(v, list) and len(v) == 3 and isinstance(v[0], str)
                and isinstance(v[1], str) and isinstance(v[2], list)
                and all(isinstance(x, str) for x in v[2])):
            raise ValueError(f"malformed exception entry for {k!r}: expected [mode, sha1, [issues...]]")
        bad_ex = set(v[2]) & UNEXEMPTABLE
        if bad_ex:
            raise ValueError(f"exception entry for {k!r} cannot exempt {sorted(bad_ex)}")
        out[k] = (v[0], v[1], frozenset(v[2]))
    return out


def ls_tree_entries(repo: str | Path, ref: str) -> dict[str, tuple[str, str]]:
    """Return {path: (mode, oid)} from `git ls-tree -rz <ref>` with true git modes."""
    ls = subprocess.check_output(["git", "-C", str(repo), "ls-tree", "-rz", ref])
    out: dict[str, tuple[str, str]] = {}
    for row in ls.split(b"\0")[:-1]:
        info, path = row.decode("utf-8").split("\t", 1)
        mode, _kind, oid = info.split()
        out[path] = (mode, oid)
    return out


def extract_nums(text: str) -> tuple[list[int], bool]:
    """Parse bounded NUM_RE integer literals (hex, underscored hex, binary, octal, decimal)."""
    vals: list[int] = []
    oversize = False
    for m in NUM_RE.finditer(text):
        tok = m.group(0).replace("_", "")
        if len(tok) > 128:
            oversize = True
            continue
        vals.append(int(tok, 0 if tok[:2].lower() in ("0x", "0b", "0o") else 10))
    return vals, oversize


def scan_entry(
    path: str,
    data: bytes,
    mode: str = "100644",
    *,
    word_pins: frozenset[str] = frozenset(),
    exceptions: dict[str, tuple[str, str, frozenset[str]]] | None = None,
) -> list[str]:
    """Return sorted list of C19 boundary issue codes for a single tracked entry.

    Universal derived/binary/NUL/ELF/host-capture/mode/word-pin checks run BEFORE any exemptions.
    """
    issues: set[str] = set()
    oid = git_blob_oid(data)
    allowed_exc: frozenset[str] = frozenset()
    if exceptions and path in exceptions:
        em, eo, eissues = exceptions[path]
        if em == mode and eo == oid:
            allowed_exc = eissues

    # 1. Universal mode check
    if mode not in ("100644", "100755"):
        issues.add("mode")
        return sorted(issues - allowed_exc)

    # 2. Universal derived / binary / NUL / ELF scan (NEVER exemptable)
    if (DERIVED_PATH_RE.search(path) or "/.lake/" in "/" + path
            or path.endswith(DERIVED_EXTS) or "dmesg" in path):
        issues.add("derived")
    if (data.startswith(b"\x7fELF") or (b"def vdso" + b"ImageWords") in data
            or (b"7f454c46" + b"020101") in data.lower() or (b"464c457f" + b"#32") in data):
        issues.add("derived")
    if b"\x00" in data:
        issues.add("derived")
        issues.add("binary-review")

    try:
        raw_text = data.decode("utf-8")
    except UnicodeDecodeError:
        issues.add("binary-review")
        return sorted(issues)

    # 3. Universal host-capture signature scan (NEVER exemptable)
    if len(HOST_SYSREG_ROW_RE.findall(raw_text)) >= 4 or HOST_CPUINFO_RE.search(raw_text):
        issues.add("host-capture")

    s = norm(path + "\n" + raw_text)
    s_num = HEARTBEAT_RE.sub("", s)
    nums, oversize = extract_nums(s_num)

    # 4. Universal external 4-word SHA-256 pin check over normalized NUM_RE uint32s (NEVER exemptable)
    if word_pins:
        w32 = [v for v in nums if 0 <= v <= 0xFFFFFFFF]
        for i in range(len(w32) - 3):
            sig = hashlib.sha256(f"{w32[i]:08x}:{w32[i+1]:08x}:{w32[i+2]:08x}:{w32[i+3]:08x}".encode()).hexdigest()
            if sig in word_pins:
                issues.add("word-pin")
                break

    # 4b. Universal 32-bit word-run check ABOVE lexical exemptions (catches docs/statements/Test.md,
    #     tools/checks/test-helper.py, etc. even with no external pins; only exact frozen exceptions or
    #     the two C19 checker files themselves are exempt).
    if path not in SELF_WORD_EXEMPT:
        if sum(1 for val in nums if 0x01000000 <= val <= 0xFFFFFFFF) >= 4:
            issues.add("word-run")

    if is_lexical_exempt(path):
        return sorted(issues - allowed_exc)

    s_no_override = SAIL_L6_OVERRIDE_RE.sub("", s)

    # 5. Program/image markers
    if IMAGE_RE.search(s):
        issues.add("image")

    # 6. Upper-layer / L6 / OSWitness / CertiFFI markers (preserving Sail L6_override and lowercase `l6` limbs)
    if path.endswith(".lean") and (OLD_L6_RE.search(s_no_override) or OLD_L6_PATH_RE.search(norm(path))):
        issues.add("retired")
    if HIGHER_RE.search(s_no_override) or OLD_L6_RE.search(s_no_override):
        issues.add("upper")

    # 7. Misplaced TwoRun references in .lean files
    if path.endswith(".lean") and "TwoRun" in s:
        if not TWORUN_FILE_RE.match(path) and not path.startswith(TWORUN_PREFIXES):
            s_tworun = s
            if path.startswith(STEP_TWORUN_CALLER_PREFIXES):
                # Remove only the recognized directory prefix, never the file body.
                s_tworun = s.removeprefix("IsaWitness/ModelIface/Step/Export/InstructionFacts/TwoRun/")
                s_tworun = STEP_TWORUN_REF_RE.sub("", s_tworun)
            if "TwoRun" in s_tworun:
                issues.add("pair-review")

    # 8. Signer ELF address literals (NO blanket prefix exemptions!)
    if oversize:
        issues.add("oversize")
    for val in nums:
        if ELF_LO <= val < ELF_HI or val in EXTRA_SITES:
            issues.add("site")
            break

    return sorted(issues - allowed_exc)


def scan_file(path: str, data: bytes, mode: str = "100644") -> list[str]:
    return scan_entry(path, data, mode)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Standalone C19 IsaWitness layering boundary scan.")
    ap.add_argument("repo", help="Path to IsaWitness git repo")
    ap.add_argument("ref", help="Git ref/commit to scan")
    ap.add_argument("--base", help="If set, scan only files with changed (mode, oid) vs base")
    ap.add_argument("--pins", help="Optional external SHA-256 4-word pin file")
    ap.add_argument("--exceptions", help="Optional exact (path, mode, blob_oid, issues) JSON file")
    args = ap.parse_args(argv)

    t0 = time.monotonic()
    word_pins = load_word_pins(args.pins)
    exceptions = load_exceptions(args.exceptions)

    cur_entries = ls_tree_entries(args.repo, args.ref)
    if args.base:
        old_entries = ls_tree_entries(args.repo, args.base)
        rows = [(p, m, o) for p, (m, o) in sorted(cur_entries.items()) if old_entries.get(p) != (m, o)]
    else:
        rows = [(p, m, o) for p, (m, o) in sorted(cur_entries.items())]

    bad = []
    if rows:
        p_cat = subprocess.Popen(
            ["git", "-C", args.repo, "cat-file", "--batch"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        )
        out, _ = p_cat.communicate("".join(o + "\n" for _, _, o in rows).encode())
        pos = 0
        for path, mode, oid in rows:
            nl = out.index(b"\n", pos)
            size = int(out[pos:nl].decode().split()[2])
            blob = out[nl + 1 : nl + 1 + size]
            pos = nl + 1 + size + 1
            issues = scan_entry(path, blob, mode, word_pins=word_pins, exceptions=exceptions)
            if issues:
                bad.append((path, issues))

    dt = time.monotonic() - t0
    print(f"C19 boundary: scanned {len(rows)} file(s), {len(bad)} violation(s); {dt:.3f} s")
    for p, iss in bad[:30]:
        print(f"  {p}: {', '.join(iss)}")
    if len(bad) > 30:
        print(f"  ... ({len(bad) - 30} more)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
