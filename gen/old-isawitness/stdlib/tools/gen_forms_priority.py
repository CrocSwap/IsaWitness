#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Census the initial A64 decoder clauses in an ELF's executable sections."""

import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

SECTION = re.compile(
    r"^\s*\[\s*(\d+)\]\s+\S+\s+PROGBITS\s+"
    r"([\da-f]+)\s+([\da-f]+)\s+([\da-f]+)\s+\S+\s+(\w+)"
)
SYMBOL = re.compile(
    r"^\s*\d+:\s+([\da-f]+)\s+(\d+)\s+(\w+)\s+\w+\s+\S+\s+(\d+)\s+(\S+)"
)
A_ROOTS = {"lp_secp256k1_Secp256k1_FE_add", "lp_secp256k1_Secp256k1_FE_square"}
B_ROOTS = {"secp256k1_ecdsa_sign", "__wrap_secp256k1_ecdsa_sign"}


def readelf(path, option):
    return subprocess.check_output(["readelf", "-W", option, path], text=True).splitlines()


def read_image(path):
    data = path.read_bytes()
    if data[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<H", data, 18)[0] != 183:
        raise ValueError("requires an ELF64 little-endian AArch64 image")
    sections = {}
    for line in readelf(path, "-S"):
        if (match := SECTION.match(line)) and "X" in match[5]:
            index, addr, offset, size = match.groups()[:4]
            sections[int(index)] = tuple(int(field, 16) for field in (addr, offset, size))
    if not sections:
        raise ValueError("no executable PROGBITS sections")
    mapping = defaultdict(dict)
    functions = defaultdict(set)
    for line in readelf(path, "-s"):
        if not (match := SYMBOL.match(line)):
            continue
        addr, size, kind, index, name = match.groups()
        address, length, index = int(addr, 16), int(size), int(index)
        if index not in sections:
            continue
        if re.fullmatch(r"\$[xd](?:\..*)?", name):
            state = name[1]
            previous = mapping[index].setdefault(address, state)
            if previous != state:
                raise ValueError(f"conflicting mapping symbols at {address:#x}")
        if kind in {"FUNC", "IFUNC"} and length:
            functions[address].add((name, length))
    words = {}
    data_bytes = 0
    for index, (addr, offset, size) in sections.items():
        regions = sorted(mapping[index].items())
        if not regions or regions[0][0] != addr or regions[-1][0] >= addr + size:
            raise ValueError(f"missing or invalid initial mapping for section {index}")
        for (start, state), (end, _) in zip(regions, [*regions[1:], (addr + size, "")]):
            if state == "d":
                data_bytes += end - start
                continue
            if start % 4 or end % 4:
                raise ValueError(f"misaligned code region {start:#x}..{end:#x}")
            code = data[offset + start - addr:offset + end - addr]
            for n, (word,) in enumerate(struct.iter_unpack("<I", code)):
                pc = start + n * 4
                if pc in words:
                    raise ValueError(f"overlapping executable sections at {pc:#x}")
                words[pc] = word
    if len(words) * 4 + data_bytes != sum(span[2] for span in sections.values()):
        raise ValueError("code/data coverage mismatch")
    return words, functions, data_bytes


def direct_transfer(word):
    branch = word & 0xFC000000
    if branch in {0x14000000, 0x94000000}:   # B and BL
        return word & 0x03FFFFFF, 26, branch == 0x94000000
    if (word & 0xFF000010) == 0x54000000 or (word & 0x7E000000) == 0x34000000:
        return (word >> 5) & 0x7FFFF, 19, False  # B.cond, CBZ and CBNZ
    if (word & 0x7E000000) == 0x36000000:
        return (word >> 5) & 0x3FFF, 14, False  # TBZ and TBNZ
    return None


def graph(words, functions):
    entries = sorted(functions)
    ends = {pc: pc + max(length for _, length in aliases) for pc, aliases in functions.items()}

    def owner(pc):
        index = bisect_right(entries, pc) - 1
        while index >= 0:
            entry = entries[index]
            if pc < ends[entry]:
                return entry
            if index == 0 or entry - entries[index - 1] > 4:
                break
            index -= 1
        return None

    edges = defaultdict(set)
    unresolved = defaultdict(list)
    code_by_fn = defaultdict(list)
    for pc, word in words.items():
        caller = owner(pc)
        if caller is None:
            continue
        code_by_fn[caller].append(pc)
        if transfer := direct_transfer(word):
            imm, width, call = transfer
            displacement = imm - (1 << width) if imm >> (width - 1) else imm
            target = pc + displacement * 4
            callee = owner(target)
            if callee is not None and callee != caller:
                edges[caller].add(callee)
            elif callee is None and (call or target != pc):
                unresolved[caller].append((pc, word, f"direct-no-function:{target:#x}"))
        elif (word & 0xFFFFFC1F) in {0xD63F0000, 0xD61F0000}:  # BLR, BR
            unresolved[caller].append((pc, word, "BLR" if word & 0x00200000 else "BR"))
    return edges, unresolved, code_by_fn


def classify_words(words, index):
    # High byte screens out impossible cubes without changing first-match order.
    by_prefix = defaultdict(list)
    for group in index["groups"]:
        for clause, root, cubes in group["clauses"]:
            for prefix in range(256):
                subset = [(mask, value) for mask, value in cubes
                          if ((prefix << 24) ^ value) & mask & 0xFF000000 == 0]
                if subset:
                    by_prefix[prefix].append((group["name"], clause, root, subset))

    labels = {}
    for word in set(words.values()):
        labels[word] = next(
            ((group, clause, root) for group, clause, root, cubes in by_prefix[word >> 24]
             if any(word & mask == value for mask, value in cubes)),
            (None, None, None),
        )
    return labels


def classify_tier(pc, a, b):
    return "A" if pc in a else "B" if pc in b else "C"


def first_tier(count):
    return next((tier for tier in "ABC" if count[tier]), "D")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("admitted_graph", type=Path, help="registered signer graph with resolved indirect calls")
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--stdlib", type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    stdlib = args.stdlib.resolve(strict=True)
    image_digest = sha256(args.elf.read_bytes()).hexdigest()
    if image_digest != "872a9eb97405f71839b60d9a3b239fc0da5781fde2816ed390f3442c463b3d3e":
        raise ValueError("the registered signer graph requires the 872a ELF")
    admitted_blob = args.admitted_graph.read_bytes()
    if sha256(admitted_blob).hexdigest() != "59738c85be031be567cefa485928e3a4ca5de3e55cf2dd7c09b416eca4719598":
        raise ValueError("registered signer graph digest mismatch")
    admitted = json.loads(admitted_blob)
    if admitted["entry"] != "0x131004" or admitted["unresolved_dispatches"] or len(admitted["functions"]) != 253:
        raise ValueError("expected the resolved registered 253-node signer graph")
    words, functions, data_bytes = read_image(args.elf)
    decoder = subprocess.check_output([sys.executable, "-B", stdlib / "tools/gen_inventory.py",
                                       stdlib, "--decoder-index"], text=True)
    index = json.loads(decoder)
    ledger = list(csv.DictReader((stdlib / "forms.tsv").open(), delimiter="\t"))
    forms = {row["form"]: row["status"] for row in ledger}
    if list(forms) != index["forms"] or len(ledger) != len(forms):
        raise ValueError("decoder inventory and ledger do not agree exactly")
    labels = classify_words(words, index)
    by_name = {name: (pc, length) for pc, aliases in functions.items() for name, length in aliases
               if name in A_ROOTS | B_ROOTS}
    if set(by_name) != A_ROOTS | B_ROOTS:
        raise ValueError("missing a signer or field arithmetic root")
    a_words = {address for root in A_ROOTS for pc, length in [by_name[root]]
               for address in range(pc, pc + length, 4) if address in words}
    b_words = set()
    for address, entry in admitted["functions"].items():
        if entry["size"] is None:
            continue  # External vDSO node has no ELF instruction words.
        pc = int(address, 16)
        if not any(name == entry["name"] and length == entry["size"]
                   for name, length in functions.get(pc, ())):
            raise ValueError(f"registered graph symbol interval differs from the ELF: {address}")
        b_words.update(address for address in range(pc, pc + entry["size"], 4) if address in words)

    edges, _, code_by_fn = graph(words, functions)
    direct_nodes = {by_name[root][0] for root in B_ROOTS}
    pending = list(direct_nodes)
    while pending:
        added = edges[pending.pop()] - direct_nodes
        pending.extend(added)
        direct_nodes.update(added)
    direct_words = {pc for entry in direct_nodes for pc in code_by_fn[entry]}

    matched = defaultdict(Counter)
    direct = defaultdict(Counter)
    word_tiers = Counter()
    for pc, word in words.items():
        _, _, form = labels[word]
        tier = classify_tier(pc, a_words, b_words)
        matched[form][tier] += 1
        direct[form][classify_tier(pc, a_words, direct_words)] += 1
        word_tiers[tier] += 1

    tiers = {form: first_tier(matched[form]) for form in forms}
    totals = Counter(tiers.values())
    priority_status = Counter(forms[form] for form, tier in tiers.items() if tier in {"A", "B"})
    summary = ", ".join(f"{priority_status[status]} {status}" for status in ("proved", "residual", "pending"))
    with args.out.open("w") as table:
        table.write(f"# ELF SHA-256: {image_digest}\n")
        table.write(f"# Registered signer graph SHA-256: {sha256(admitted_blob).hexdigest()}\n")
        table.write("# Tier B uses the registered admissible signer closure with valid non-null arguments, "
                    "noncefp = NULL, bounded Nat and the registered terminal and site cuts.\n")
        table.write("# direct_floor uses the broader syntactic direct call graph. Status is a ledger snapshot.\n")
        table.write(f"# Tier A+B ledger snapshot: {summary}.\n")
        table.write("form\ttier\toccurrences\tstatus\tdirect_floor\n")
        for form, status in forms.items():
            count = matched[form]
            tier = tiers[form]
            table.write(f"{form}\t{tier}\t{sum(count.values())}\t{status}\t{first_tier(direct[form])}\n")
    print(json.dumps({"forms_by_tier": dict(totals), "priority_status": dict(priority_status),
                      "words_by_tier": dict(word_tiers), "data_bytes": data_bytes}))


if __name__ == "__main__":
    main()

