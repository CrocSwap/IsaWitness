"""Exact preflight via disjoint bit-cube subtraction. Inputs are audited, not proof terms."""

import hashlib
import json
import re
import sys
from pathlib import Path

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("python3 bridge_audit.py INDEX.json FRESH_OUTPUT.json")
tree = Path("IsaWitness/Std")
index = Path(sys.argv[1])
assert (
    hashlib.sha256(index.read_bytes()).hexdigest()
    == "2c5db1610989bf3e811e918064478fa8bb15836fc62a443d23ece8e4378d1cc6"
)
spec = json.loads(index.read_bytes())


def meet(a, b):
    m, x = a
    n, y = b
    if (x ^ y) & m & n:
        return None
    return (m | n, x | y)


def remove(a, b):
    if meet(a, b) is None:
        return [a]
    m, x = a
    n, y = b
    todo = n & ~m
    out = []
    while todo:
        bit = todo & -todo
        m |= bit
        out.append((m, x | ((~y) & bit)))
        x |= y & bit
        todo ^= bit
    return out


def minus(xs, ys):
    for y in ys:
        xs = [t for x in xs for t in remove(x, y)]
        if not xs:
            break
    return xs


def group(hi, t):
    if t == 0:
        return hi
    if t < 4:
        return t + 1
    if t >> 1 == 4:
        return 5
    if t >> 1 == 5:
        return 6
    if t & 5 == 4:
        return 7
    if t & 7 == 5:
        return 8
    return 9


source = {}
for i, g in enumerate(spec["groups"]):
    top = [
        (0x9E000000, (h << 31) | (t << 25))
        for h in range(2)
        for t in range(16)
        if group(h, t) == i
    ]
    for rank, key, cubes in g["clauses"]:
        src = [x for p in cubes for a in top if (x := meet(p, a)) is not None]
        assert key not in source and src
        source[key] = (rank, src)
assert len(source) == 2812
base = (tree / "Base/Inventory/Defs.lean").read_text()


def field(k):
    block = base.split("def Form." + k + " :", 1)[1].split("\ndef ", 1)[0]
    d = dict(re.findall(r"\| \.«([^»]+)» => (.+)", block))
    assert len(d) == 786, (k, len(d))
    return d


names = field("name")
ranks = field("seeIndex")
mask = field("mask")
value = field("value")
res = field("reserved")


def num(s):
    return int(s.split("#")[0], 0)


classifier = {}
for f, key in names.items():
    key = key.strip('"')
    holes = [
        (num(m), num(v)) for m, v in re.findall(r"\((0x\w+)#32, (0x\w+)#32\)", res[f])
    ]
    assert len(holes) == res[f].count("(")
    classifier[key] = (int(ranks[f]), minus([(num(mask[f]), num(value[f]))], holes))
assert list(classifier) == spec["forms"]
sve = tree / "Cycle/RegistryV2/Sve"
d = (sve / "Descriptors.lean").read_text()
for k in re.findall(r"⟨(\w+)Key, \1⟩", (sve / "Patterns.lean").read_text()):
    key = re.search("def " + k + r'Key .*?"(decode_\w+)"', d)[1]
    m, v, r = re.search(
        "def "
        + k
        + r" : Descriptor .*?⟨(0x\w+)#32, (0x\w+)#32, \[\], (\d+), none, false⟩",
        d,
    ).groups()
    classifier[key] = (int(r), [(num(m), num(v))])
assert len(classifier) == 794
assert all(source[k][0] == r for k, (r, _) in classifier.items())


def prior(table, k, cubes):
    result = []
    for key, (rank, regions) in table.items():
        if key == k:
            break
        for region in regions:
            if any(meet(a, region) is not None for a in cubes):
                result.append((rank, region))
    return result


def winner(cubes, pr, r, f):
    return minus(cubes, [b for j, b in pr if j > f]) if r > f else []


def witness(xs):
    if xs:
        return hex(min(v for _, v in xs))


floor = field("seeFloor")
minimum = {
    key.strip('"'): int(floor[f].split()[1]) if floor[f] != "none" else -1
    for f, key in names.items()
}
assert len(minimum) == 786
assert list(names) == re.findall(
    r"^  \| «([^»]+)»$",
    base.split("inductive Form where", 1)[1].split("def Form.name", 1)[0],
    re.MULTILINE,
)
rows = []
for key, (r, reg) in classifier.items():
    lower = minimum.get(key, -1)
    src = source[key][1]
    sp = prior(source, key, src)
    # Strong direction. For each form, every unreserved word must win
    # at the lowest allowed SEE. Raising SEE only removes competitors
    # until the target itself is suppressed.
    assert lower < r and not minus(reg, winner(src, sp, r, lower)), key
    cp = prior(classifier, key, reg)
    floors = sorted({-1, r, lower, *[j for j, _ in sp + cp]})
    gaps = []
    for f in floors:
        sw = winner(src, sp, r, f)
        cw = winner(reg, cp, r, f)
        forward = witness(minus(cw, sw))
        reverse = witness(minus(sw, cw))
        if forward or reverse:
            gaps.append(
                {
                    "floor": f,
                    "aboveLower": f >= lower,
                    "forward": forward,
                    "reverse": reverse,
                }
            )
    rows.append({"root": key, "rank": r, "minimum": lower, "gaps": gaps})
with Path(sys.argv[2]).open("x") as out:
    json.dump(rows, out, indent=2)
# Negative control. The classifier with its lower bound removed must
# still exhibit the known MOVI / MVNI boundary in the frozen revision.
assert [
    (row["rank"], g["floor"], g["forward"])
    for row in rows
    for g in row["gaps"]
    if g["forward"]
] == [(84, 82, "0x2f001400")]
assert not any(g["forward"] and g["aboveLower"] for row in rows for g in row["gaps"])
for k in ("forward", "reverse"):
    for b in (False, True):
        bad = [
            (row["rank"], g["floor"], g[k])
            for row in rows
            for g in row["gaps"]
            if g[k] and (not b or g["aboveLower"])
        ]
        print(k, b, len({x[0] for x in bad}), bad[:4])
print(
    "keys", len(rows), "explicit floors", len([r for r in rows if r["minimum"] != -1])
)
