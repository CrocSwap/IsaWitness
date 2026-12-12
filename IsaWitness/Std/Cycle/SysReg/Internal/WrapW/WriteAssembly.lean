/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteCaseOther
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteCaseOp3Rest
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteCaseAmu

/-!
# DISPRES W3: `AArch64_SysRegWrite` assembly (D328)

Splits on the encoding. pipeline's own cases are discharged here: `op0 ∉ {2, 3}` (`wrapWrite_other`), `op0 = 3` with
`crn = 13` (`wrapWrite_amu`), and `op0 = 3` with `crn ∉ {4, 9, 12, 13, 14}` (`wrapWrite_op3_rest`). Each other
group's case lemma enters as a named hypothesis of exactly its conclusion, restricted to its encodings, and is
instantiated where the group branches meet:
* `hDbg`: `op0 = 2`, lane-a3 `wrapWrite_debug`;
* `hGic4`: `op0 = 3, crn = 4`, l6-2;
* `hPmu`: `op0 = 3, crn ∈ {9, 14}`, ct-1;
* `hGic12`: `op0 = 3, crn = 12`, lane-c.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public theorem wrapWrite_assembled {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (AArch64_AutoGen_SysRegWrite el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hDbg : op0 = 2 → GT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t))
    (hGic4 : op0 = 3 → crn = 4 → GT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t))
    (hPmu : op0 = 3 → (crn = 9 ∨ crn = 14) → GT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t))
    (hGic12 : op0 = 3 → crn = 12 → GT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t)) :
    GT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t) := by
  by_cases h2 : op0 = 2
  · exact hDbg h2
  by_cases h3 : op0 = 3
  · by_cases c4 : crn = 4
    · exact hGic4 h3 c4
    by_cases c9 : crn = 9
    · exact hPmu h3 (Or.inl c9)
    by_cases c14 : crn = 14
    · exact hPmu h3 (Or.inr c14)
    by_cases c12 : crn = 12
    · exact hGic12 h3 c12
    subst h3
    by_cases c13 : crn = 13
    · exact wrapWrite_amu hFp ha64 hWd hT hP hS op1 crn crm op2 t ht hAG c13
    · exact wrapWrite_op3_rest hFp ha64 hWd hT hP hS op1 crn crm op2 t ht hAG c4 c9 c12 c13 c14
  · exact wrapWrite_other hFp ha64 hWd hT hP hS op0 op1 crn crm op2 t ht hAG h2 h3

end IsaWitness.Std.Cycle.Proof.SysGen
