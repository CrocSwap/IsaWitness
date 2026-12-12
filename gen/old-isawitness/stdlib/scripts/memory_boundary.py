# SPDX-License-Identifier: Apache-2.0
"""Source checks for the standard library's per-form memory boundary."""

import re

from lean_source import mask_noncode


MODEL_SYMBOL = re.compile(
    r"\b(?:Mem_[A-Za-z0-9_']+|PhysMem[A-Za-z0-9_']*|"
    r"__ReadMemory[A-Za-z0-9_']*|__WriteMemory[A-Za-z0-9_']*|"
    r"(?:AArch64_)?ExclusiveMonitorsPass[A-Za-z0-9_']*|AArch64_SetExclusiveMonitors[A-Za-z0-9_']*|"
    r"MemAtomic(?!Op\b)[A-Za-z0-9_']*)\b"
)
FIELD = re.compile(r"([\w']+|[)\]»·])\.\s*(?:mem|tags)\b")
UPDATE = re.compile(r"(?:\bwith|[,{])\s*(?:mem|tags)\s*:=")
ABSTRACT_FIELDS = {"Call", "CallKind", "Prog", "Membership"}
QUOTED_NAME = re.compile(r"«([A-Za-z_][A-Za-z0-9_']*)»")


def source_findings(path):
    code = QUOTED_NAME.sub(r"\1", mask_noncode(path.read_text()))
    matches = [*MODEL_SYMBOL.finditer(code), *UPDATE.finditer(code)]
    matches.extend(match for match in FIELD.finditer(code) if match[1] not in ABSTRACT_FIELDS)
    return [(code.count("\n", 0, match.start()) + 1, match[0].strip()) for match in matches]

