#!/usr/bin/env python3
"""R3b case generator (D461/D462): deterministic, committed. The historical selected-771 fixtures are not
replayable (inputs were never retained), so the cases are defined here.
  word candidates: encoding.value | (sha256(root|cand:k) & ~mask) for k = 0..K-1
  oracles (names kept from the historical ledger; definitions are NEW):
    zero   : X0..X30 = 0,          NZCV = 0
    ones   : X0..X30 = 2^64-1,     NZCV = 0xF
    one    : X0..X30 = 1,          NZCV = 0
    hash:k : X_r = sha256(root|hash:k|x<r>) mod 2^64, NZCV = low 4 bits of sha256(root|hash:k|nzcv)
  SP = 0x8000, PC = 0x4000 for every case.
Usage: gen_cases.py INVENTORY.json candidates K OUT.txt      (one line per form x candidate, oracle zero)
       gen_cases.py INVENTORY.json final CHOICE.json OUT.txt  (CHOICE: root -> k; 5 oracles per form)"""
import json, sys, hashlib
M = (1 << 64) - 1
def h(s): return int(hashlib.sha256(s.encode()).hexdigest(), 16)
def word(f, k):
    mask = int(f["encoding"]["mask"], 16); val = int(f["encoding"]["value"], 16)
    return (val | (h(f"{f['decode_root']}|cand:{k}") & ~mask & 0xFFFFFFFF)) & 0xFFFFFFFF
def oracle(root, name):
    if name == "zero": return [0] * 31, 0
    if name == "ones": return [M] * 31, 0xF
    if name == "one": return [1] * 31, 0
    k = name.split(":")[1]
    return [h(f"{root}|hash:{k}|x{r}") & M for r in range(31)], h(f"{root}|hash:{k}|nzcv") & 0xF
ORACLES = ["zero", "ones", "one", "hash:1", "hash:2"]
def line(cid, w, x, nz): return f"{cid} {w:08x} 4000 8000 {nz:x} " + " ".join(f"{v:x}" for v in x)
inv = json.load(open(sys.argv[1]))["forms"]; mode = sys.argv[2]
out = []
if mode == "candidates":
    K = int(sys.argv[3])
    for i, f in enumerate(inv):
        x, nz = oracle(f["decode_root"], "zero")
        for k in range(K): out.append(line(f"{i}.c{k}", word(f, k), x, nz))
else:
    choice = json.load(open(sys.argv[3]))
    for i, f in enumerate(inv):
        w = word(f, choice.get(f["decode_root"], 0))
        for o in ORACLES:
            x, nz = oracle(f["decode_root"], o); out.append(line(f"{i}.{o}", w, x, nz))
open(sys.argv[-1], "w").write("\n".join(out) + "\n")
print(len(inv), "forms,", len(out), "cases")
