"""Profile B config: the Isla TOML with every register whose value differs from the Lean model's initialState
(initdiff.txt from InitDiff.lean, over [registers.defaults] + [registers.reset]) set to the Lean value, in both
sections. Usage: mk_profile_b.py ISLA.toml initdiff.txt OUT.toml"""
import re, sys, tomllib
src, dfile, outp = sys.argv[1:4]
diff = {}
for l in open(dfile):
    m = re.match(r"(\S+) lean=(\S+) isla=", l.strip())
    if m: diff[m.group(1)] = m.group(2)
out, done = [], set()
for line in open(src).read().splitlines():
    m = re.match(r'^"([^"]+)" = (.*)$', line)
    if m and m.group(1) in diff:
        k, orig, lv = m.group(1), m.group(2).strip(), diff[m.group(1)]
        if lv in ("true", "false"): new = lv
        elif "#" in lv:
            n = int(lv.split("#")[0], 16)
            if orig.startswith('"{ bits = 0x'): w = len(re.search(r"0x([0-9a-fA-F]+)", orig).group(1)); new = '"{ bits = 0x%0*x }"' % (w, n)
            elif orig.startswith('"0x'): new = '"0x%0*x"' % (len(orig) - 4, n)
            elif orig.startswith('"0b'): new = '"0b' + format(n, "0%db" % (len(orig) - 4)) + '"'
            else: sys.exit("format " + k + " " + orig)
        else: new = str(int(lv))
        out.append(f'"{k}" = {new}   # R3b profile B: Lean initialState (TOML had {orig})'); done.add(k)
    else: out.append(line)
open(outp, "w").write("\n".join(out) + "\n")
tomllib.load(open(outp, "rb"))
print(len(diff), "diffs;", len(done), "keys rewritten; missing:", sorted(set(diff) - done))
