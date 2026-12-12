/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.ReadScoped
public import IsaWitness.Std.Cycle.Proof.S3PmxevReadScope
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3

/-!
# DISPRES W2 reads closed on the decision-357 scope

`ReadCaseOK` with the `PMXEVCNTR_EL0` `MRS` encoding excluded (`NotPmxevCntrEnc`), from the strong context alone: the
`crn = 9, op0 = 3` case is ct-1's `wrapRead_crn9_op3`, its scope premise from `NotPmxevCntrEnc.c9`.
-/

open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- W2's read wrapper fact on the decision-357 scope. -/
abbrev ReadCaseOK357 : Prop := ReadCaseOKS NotPmxevCntrEnc

theorem readOpenSPt357 : ReadOpenSPt NotPmxevCntrEnc := fun P op0 op1 crn crm op2 t ht hAG hk hv hS =>
  let ctx := SysGen.sysRegCtx_of_gapCtx P.gap P.fp P.wd P.a64 P.spm
  SysGen.wrapRead_crn9_op3 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv (hS.c9 hk hv)

/-- Decision-358 name for the scoped open case, closed. -/
theorem readOpenPtS_closed : ReadOpenSPt NotPmxevCntrEnc := readOpenSPt357

/-- **W2 reads closed (decision 357).** -/
theorem readCaseOK357_closed : ReadCaseOK357 := readCaseOKS_of_open readOpenSPt357

end

end IsaWitness.Std.Cycle.Proof
