#!/usr/bin/env python3
"""Fourth post-pass: keeps the numbers of the choice sites as they were before AccessDescriptor got its field `noret`.

The generator numbers the choice sites in the order in which it prints them. The initialiser of a structure uses up one
number for each field, although its text names its draws by `child` and never shows these numbers. So one more field
moves every later number up by one, and nothing else. This pass moves them down again by one. The numbers are names:
all that counts is that two sites never get the same one. The pass stops with an error, and writes nothing, if a number
of the gap that it closes is in use, for then two sites could become one.

Usage: choice_label_postpass.py POST_DIR [--manifest FILE]
"""
import argparse, json, pathlib, re, sys

GAP = range(80, 119)       # unused in the generated text; the numbers of the fields of AccessDescriptor are among them
LAST = 1_000_000           # numbers from here on are set by hand and stay
LABEL = re.compile(r"(\boccLabel |\.site )(\d+)\b")


def main():
    ap = argparse.ArgumentParser(); ap.add_argument("post"); ap.add_argument("--manifest"); a = ap.parse_args()
    root = pathlib.Path(a.post); texts = {p: p.read_text(encoding="utf-8") for p in sorted(root.rglob("*.lean"))}
    used = {int(m.group(2)) for t in texts.values() for m in LABEL.finditer(t)}
    if not used or used & set(GAP) or GAP.stop not in used:
        sys.exit(f"choice_label_postpass: the gap {GAP.start} to {GAP.stop - 1} is not as expected; nothing written")
    new = lambda n: n - 1 if GAP.stop <= n < LAST else n
    if len({new(n) for n in used}) != len(used):
        sys.exit("choice_label_postpass: two sites would get the same number; nothing written")
    files = sites = 0
    for p, t in texts.items():
        u, k = LABEL.subn(lambda m: m.group(1) + str(new(int(m.group(2)))), t)
        if u != t:
            p.write_text(u, encoding="utf-8"); files += 1; sites += k
    out = {"pass": "choice_label", "gap": [GAP.start, GAP.stop - 1], "numbers": len(used), "files_changed": files, "places": sites}
    if a.manifest:
        pathlib.Path(a.manifest).write_text(json.dumps(out, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(out))


if __name__ == "__main__":
    main()
