#!/usr/bin/env python3
"""split_btt.py FILE MODNAME K1 K2 ..: split BttKeep into a chain FILE-dir/BttKeep/Gen0..Gen{n} -> FILE.
Gen0: everything up to the immediate-branch slice (incl. the BXWritePC/BranchWritePC slices); Gen_i: the
immediate slice [K_i-1, K_i]; FILE (same module name, so importers are unchanged): the last range, the
register slice and the rest."""
import os, re, sys

f, mod, ks = sys.argv[1], sys.argv[2], [int(k) for k in sys.argv[3:]]
t = open(f).read()
lines = t.split("\n")
imm = re.search(r"^#prop_gen_slice ArmFull\.Functions\.execute_aarch64_instrs_branch_unconditional_immediate\n"
                r"(    \S+ \S+) 0 (\d+) by btt_free\n", t, re.M)
assert imm, "imm slice"
args, top = imm.group(1), int(imm.group(2))
start = t.index("namespace IsaWitness.Std.UserView.Btt\n")
pre = t[:start]
hdr_ns = re.search(r"namespace IsaWitness\.Std\.UserView\.Btt\n(?:(?:set_option|open) .*\n)*", t[start:]).group(0)
opens = "".join(l + "\n" for l in pre.split("\n") if re.match(r"(open |set_option |variable )", l))
copy = pre[:pre.index("module\n")]
END = "\nend IsaWitness.Std.UserView.Btt\n"

def head(prev):
    return (f"{copy}module\npublic import {prev}\n\n"
            + "".join(l + "\n" for l in pre.split("\n") if l.startswith("variable "))
            + "public section\n\n"
            + "".join(l + "\n" for l in pre.split("\n") if re.match(r"(open |set_option )", l))
            + "\n" + hdr_ns)

def sl(a, b):
    return (f"#prop_gen_slice ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_immediate\n"
            f"{args} {a} {b} by btt_free\n")

d = os.path.join(f[:-5])
os.makedirs(d, exist_ok=True)
names = [f"{mod}.Gen{i}" for i in range(len(ks) + 1)]
bounds = [0] + ks + [top]
# Gen0
open(os.path.join(d, "Gen0.lean"), "w").write(t[:imm.start()].rstrip("\n") + "\n" + END)
for i in range(1, len(ks) + 1):
    open(os.path.join(d, f"Gen{i}.lean"), "w").write(
        head(names[i - 1]) + f"\n-- slice {i} of the immediate branch's call order (split for the 60 s module limit)\n"
        + sl(bounds[i - 1], bounds[i]) + END)
last = head(names[-1]) + "\n" + sl(bounds[-2], bounds[-1]) + t[imm.end():]
open(f, "w").write(last)
print("parts:", names, "ranges:", list(zip(bounds, bounds[1:])))
