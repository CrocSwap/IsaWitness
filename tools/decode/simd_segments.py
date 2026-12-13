#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Locate the frozen AArch64 SIMD segments by model declaration."""
import re

from decode_paths import MODEL


def segment_paths(last):
    stem = "__DecodeA64_DataProcFPSIMD__seg"
    found = {}
    for path in MODEL.parent.glob("M*.lean"):
        for index in re.findall(rf"^(?:noncomputable )?def {stem}(\d+) ", path.read_text(), re.MULTILINE):
            assert int(index) not in found
            found[int(index)] = (path, f"{stem}{index}")
    return [found[i] for i in range(last + 1)]
