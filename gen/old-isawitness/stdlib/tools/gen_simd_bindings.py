#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate bindings for forms in the segmented AArch64 SIMD decoder."""

from argparse import ArgumentParser

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from simd_route_binding import adapter
from simd_segments import segment_paths

from module_header import module_source as lean_module_source


def aes_bindings():
    for mnemonic, shape in [("AESD", "round"), ("AESE", "round"),
                            ("AESIMC", "mix"), ("AESMC", "mix")]:
        form = f"{mnemonic.lower()}_advsimd_aarch64_instrs_vector_crypto_aes_{shape}"
        mask, value, _ = inventory(form)
        fields = [Field("rd", 0, 5), Field("rn", 5, 5)]
        arguments = [(0, 5, "rd"), (5, 5, "rn"), (12, 1, None)]
        yield "\n".join([
            f"namespace {mnemonic}",
            "",
            encoding(form, mask, value, fields).replace("private theorem encode_", "theorem encode_"),
            adapter(form, arguments),
            f"end {mnemonic}",
        ])


def sha1_bindings():
    for mnemonic, short, shape, three_regs in [
        ("SHA1C", "sha3op_sha1_hash_choose", "c", True),
        ("SHA1H", "sha2op_sha1_hash", "h", False),
        ("SHA1M", "sha3op_sha1_hash_majority", "m", True),
        ("SHA1P", "sha3op_sha1_hash_parity", "p", True),
        ("SHA1SU0", "sha3op_sha1_sched0", "su0", True),
        ("SHA1SU1", "sha2op_sha1_sched1", "su1", False),
    ]:
        form = f"sha1{shape}_advsimd_aarch64_instrs_vector_crypto_{short}"
        mask, value, _ = inventory(form)
        fields = [Field("rd", 0, 5), Field("rn", 5, 5)]
        if three_regs:
            fields.append(Field("rm", 16, 5))
        arguments = [(f.low, f.width, f.name) for f in fields]
        yield "\n".join([
            f"namespace {mnemonic}",
            "",
            encoding(form, mask, value, fields).replace("private theorem encode_", "theorem encode_"),
            adapter(form, arguments),
            f"end {mnemonic}",
        ])


def sha2_bindings(bits):
    forms = {
        256: (
            ("SHA256H", "sha3op_sha256_hash", True, True),
            ("SHA256H2", "sha3op_sha256_hash", True, True),
            ("SHA256SU0", "sha2op_sha256_sched0", False, False),
            ("SHA256SU1", "sha3op_sha256_sched1", True, False),
        ),
        512: tuple(
            (f"SHA512{suffix.upper()}", f"sha512_sha512{suffix}", suffix != "su0", False)
            for suffix in ("h", "h2", "su0", "su1")
        ),
    }
    for mnemonic, shape, has_rm, has_part in forms[bits]:
        form = f"{mnemonic.lower()}_advsimd_aarch64_instrs_vector_crypto_{shape}"
        mask, value, _ = inventory(form)
        fields = [Field("rd", 0, 5), Field("rn", 5, 5)]
        arguments = [(0, 5, "rd"), (5, 5, "rn")]
        if has_part:
            arguments.append((12, 1, None))
        if has_rm:
            fields.append(Field("rm", 16, 5))
            arguments.append((16, 5, "rm"))
        yield "\n".join([
            f"namespace {mnemonic}",
            "",
            encoding(form, mask, value, fields).replace("private theorem encode_", "theorem encode_"),
            adapter(form, arguments),
            f"end {mnemonic}",
        ])


def small_crypto_bindings(family):
    groups = {
        "sha3": (
            ("BCAX", 0, Field("ra", 10, 5)),
            ("EOR3", 1, Field("ra", 10, 5)),
            ("RAX1", 8, None),
            ("XAR", 14, Field("imm6", 10, 6)),
        ),
        "sm3": (
            ("SM3PARTW1", 10, None),
            ("SM3PARTW2", 10, None),
            ("SM3SS1", 10, Field("ra", 10, 5)),
            *tuple((mnemonic, 10, Field("imm2", 12, 2))
                   for mnemonic in ("SM3TT1A", "SM3TT1B", "SM3TT2A", "SM3TT2B")),
        ),
        "sm4": (("SM4E", 10, None), ("SM4EKEY", 10, None)),
    }
    forms = groups[family]
    for mnemonic, segment, extra in forms:
        name = mnemonic.lower()
        shape = {"SM4E": "sm4enc", "SM4EKEY": "sm4enckey"}.get(mnemonic, name)
        form = f"{name}_advsimd_aarch64_instrs_vector_crypto_{family}_{shape}"
        mask, value, _ = inventory(form)
        fields = [Field("rd", 0, 5), Field("rn", 5, 5)]
        if extra is not None:
            fields.append(extra)
        if mnemonic != "SM4E":
            fields.append(Field("rm", 16, 5))
        arguments = [(f.low, f.width, f.name) for f in fields]
        yield "\n".join([
            f"namespace {mnemonic}",
            "",
            encoding(form, mask, value, fields).replace("private theorem encode_", "theorem encode_"),
            adapter(form, arguments),
            f"end {mnemonic}",
        ])


def pmull_bindings():
    form = "pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly"
    mask, value, _ = inventory(form)
    fields = [Field("rd", 0, 5), Field("rn", 5, 5), Field("rm", 16, 5),
              Field("size", 22, 2), Field("high", 30, 1)]
    arguments = [(f.low, f.width, f.name) for f in fields]
    yield "\n".join([
        "namespace PMULL",
        "",
        encoding(form, mask, value, fields).replace("private theorem encode_", "theorem encode_"),
        adapter(form, arguments),
        "end PMULL",
    ])


LOGICAL_REG = (
    ("And", "and", "binary_uniform_logical_and_orr", 0, True),
    ("BicReg", "bic_advsimd_reg", "binary_uniform_logical_and_orr", 0, True),
    ("OrrReg", "orr_advsimd_reg", "binary_uniform_logical_and_orr", 0, True),
    ("Orn", "orn", "binary_uniform_logical_and_orr", 0, True),
    ("Bif", "bif", "binary_uniform_logical_bsl_eor", 0, True),
    ("Bit", "bit", "binary_uniform_logical_bsl_eor", 0, True),
    ("Bsl", "bsl", "binary_uniform_logical_bsl_eor", 0, True),
    ("Eor", "eor", "binary_uniform_logical_bsl_eor", 0, True),
    ("Not", "not", "unary_not", 8, False),
)


def logical_bindings():
    for namespace, mnemonic, shape, segment, binary in LOGICAL_REG:
        label = mnemonic if mnemonic.endswith("_reg") else mnemonic + "_advsimd"
        form = f"{label}_aarch64_instrs_vector_arithmetic_{shape}"
        mask, value, _ = inventory(form)
        fields = [Field("rd", 0, 5), Field("rn", 5, 5)]
        arguments = [(f.low, f.width, f.name) for f in fields]
        if binary:
            fields.append(Field("rm", 16, 5))
            arguments.extend([(16, 5, "rm"), (22, 2, None)])
        fields.append(Field("q", 30, 1))
        arguments.append((30, 1, "q"))
        yield "\n".join([
            f"namespace {namespace}",
            "",
            encoding(form, mask, value, fields).replace("private theorem encode_", "theorem encode_"),
            adapter(form, arguments),
            f"end {namespace}",
        ])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--family", choices=("aes", "sha1", "sha256", "sha512", "sha3", "sm3", "sm4", "pmull", "logical"), default="aes")
    args = parser.parse_args()
    name, family, bindings = {
        "aes": ("Aes", "AES", aes_bindings),
        "sha1": ("Sha1", "SHA-1", sha1_bindings),
        "sha256": ("Sha256", "SHA-256", lambda: sha2_bindings(256)),
        "sha512": ("Sha512", "SHA-512", lambda: sha2_bindings(512)),
        "sha3": ("Sha3", "SHA-3", lambda: small_crypto_bindings("sha3")),
        "sm3": ("Sm3", "SM3", lambda: small_crypto_bindings("sm3")),
        "sm4": ("Sm4", "SM4", lambda: small_crypto_bindings("sm4")),
        "pmull": ("Pmull", "PMULL", pmull_bindings),
        "logical": ("VectorLogical", "Advanced SIMD logical register", logical_bindings),
    }[args.family]
    folder = "VectorLogical" if args.family == "logical" else "Crypto"
    path = STD / f"Forms/{folder}/{name}Binding.lean"
    source = f"""{HEADER}
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Inventory

/-! Exact {family} decoder bindings. Generated by `tools/gen_simd_bindings.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
set_option autoImplicit false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.{folder}
{chr(10).join(bindings())}
end IsaWitness.Std.Forms.{folder}
"""
    source = lean_module_source(source)
    if args.check:
        assert path.read_text() == source
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)


if __name__ == "__main__":
    main()
