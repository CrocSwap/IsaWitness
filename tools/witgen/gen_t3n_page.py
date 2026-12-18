#!/usr/bin/env python3
"""Generate the T3N launch code page (VA page 0x12e000 of the pinned signer image d69f2a75) as
128 little-endian 32-byte pieces, from phasec's generated SignerFacts seg1 chunk 0 (s1c0, the
file bytes from 0x12e0c0). Bytes 0x000-0x0bf of the page lie in no PT_LOAD: zero.
usage: gen_t3n_page.py PHASEC_ROOT > pieces.txt"""
import re, sys
src = open(sys.argv[1] + "/CertiFFI/Programs/Signer/Function/Runtime/Defs/SignerFacts/Data1.lean").read()
body = src[src.index("def s1c0 : List Nat := ["):]
body = body[body.index("[") + 1: body.index("]")]
pieces = [int(t, 16) for t in re.findall(r"0x[0-9a-f]+", body)]
assert len(pieces) == 128, len(pieces)
page = [0] * 6 + pieces[:122]
b = b"".join(p.to_bytes(32, "little") for p in page)
assert b[0xc0:0xc4] == bytes.fromhex("1f2003d5"), b[0xc0:0xc4].hex()
for p in page:
    print("0x%x" % p)
