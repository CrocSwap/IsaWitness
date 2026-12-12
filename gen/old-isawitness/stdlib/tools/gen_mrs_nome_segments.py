#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate the GB10 MRS classification proofs for read segments 4–9."""
import argparse
from pathlib import Path
import re

from gen_mrs_read_outcomes import AUTO, BASE, HEADER, PREFIX, source_cases

PARAMS = """(el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)"""
ARGS = "el op0 op1 CRn op2 CRm t"
BOUNDS = "(ht0 : 0 ≤ t) (ht31 : t ≤ 31)"
OPEN = """
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 200000
set_option linter.unusedVariables false
"""
CLOSE = "\nend IsaWitness.Std.UserView.Decode\nend\n"
EXPECTED_TACTICAL = {4: 43, 5: 46, 6: 45, 7: 76, 8: 0, 9: 2}


def read_receipts(directory):
    receipts = {}
    for shard in sorted(directory.glob("Read*.lean")):
        for name in re.findall(
            r"^#system_el0_undefined(?:_ext)? ArmFull.Functions\.(\w+)", shard.read_text(), re.M
        ):
            receipts[name] = shard.stem
    return receipts


def emit_segment(index, rows, receipts, proved):
    names = list(dict.fromkeys(handler for _, handler in rows if handler not in receipts))
    if len(names) != EXPECTED_TACTICAL[index]:
        raise ValueError(f"Unexpected count in segment {index}: {len(names)}")
    code = []
    for name in names:
        if name in proved:
            continue
        proved.add(name)
        code.append(f"""
private theorem kse_{name} {PARAMS}
    {BOUNDS} :
    KeepsSysEl0 ({name} {ARGS}) := by
  unfold {name}
  repeat' mrs_read_step ht0 ht31
""")
    theorem = "kse" if index == 9 else "kseg"
    prop = "KeepsSysEl0" if index == 9 else "KeepsSysEl0Seg"
    extra = "\n    (hop0 : op0 = 2#2 ∨ op0 = 3#2)" if index == 9 else ""
    code.append(f"""
/-- El0UserOK along every selected branch of the actual MRS read segment {index}. -/
theorem {theorem}_sysRegRead_seg{index} {PARAMS}
    {BOUNDS}{extra} :
    {prop} ({AUTO}__seg{index} {ARGS}) := by
  unfold {AUTO}__seg{index}
""")
    reserved_name = None
    for _, handler in rows:
        if handler in receipts:
            proof = f"kse_of_el0_undef (SystemEl0Undefined.{handler}_el0 {ARGS})"
        else:
            proof = f"kse_{handler} {ARGS} ht0 ht31"
        hyp = "_"
        if index == 9 and handler.startswith("S3_op1_Cn_Cm_op2_"):
            if reserved_name is not None:
                raise ValueError("Repeated reserved selector rule in seg9")
            reserved_name = hyp = "reservedMiss"
        if index != 9:
            proof = f"kseg_handler ({proof})"
        code.append(f"  refine {theorem}_ite (fun _ => {proof}) fun {hyp} => ?_\n")
    if index != 9:
        code.append("  exact kseg_pure_true\n")
    else:
        if reserved_name is None:
            raise ValueError("Reserved selector rule missing from seg9")
        code.append("""  refine kse_unallocatedSysRegAccess_read op0 op1 CRn op2 CRm t ?_
  intro ⟨op, crn⟩
  have op3 : op0 = 3#2 := by
    rcases hop0 with h2 | h3
    · rcases op with h1 | h3
      · exact False.elim ((by decide : (2#2 : BitVec 2) ≠ 1#2) (h2.symm.trans h1))
      · exact h3
    · exact h3
  apply reservedMiss
  rcases crn with rfl | rfl <;> rw [op3] <;> rfl
""")
    code.append(f"\n#print axioms {theorem}_sysRegRead_seg{index}\n")
    return "".join(code)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--read-sources", type=Path, default=BASE / "SystemEl0Undefined")
    parser.add_argument("--output", type=Path, default=BASE)
    args = parser.parse_args()
    segments = source_cases()
    receipts = read_receipts(args.read_sources)
    for pair in [(4, 5), (6, 7), (8, 9)]:
        module = f"MrsNoMeSeg{pair[0]}{pair[1]}"
        imports = sorted({receipts[handler] for i in pair for _, handler in segments[i] if handler in receipts})
        header = HEADER.replace("gen_mrs_read_outcomes.py", Path(__file__).name)
        header += f"public import {PREFIX}MrsNoMeReadHelpers\nimport all {PREFIX}MrsNoMeReadHelpers\n"
        if pair[-1] == 9:
            header += f"public import {PREFIX}MrsNoMeReadFallback\n"
        for kind in ["El0User", "MsrNoMeHelpers", "MsrNoMeTactic", "MsrNoMeSeg67"]:
            header += f"import all {PREFIX}{kind}\n"
        header += "".join(f"import {PREFIX}SystemEl0Undefined.{name}\n" for name in imports)
        proved = set()
        code = header + OPEN + "".join(emit_segment(i, segments[i], receipts, proved) for i in pair) + CLOSE
        (args.output / f"{module}.lean").write_text(code)


if __name__ == "__main__":
    main()
