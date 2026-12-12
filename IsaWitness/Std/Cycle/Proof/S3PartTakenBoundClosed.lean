/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3PartTakenBoundReads
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.ReadCasesInst

/-!
# DISPRES W11 (D349): the final land theorem on closed roots

`s3_partTaken_bound_of_reads` (roots closed by `openRootsPt_closed`, write side closed) at
`hRC := readCasesPt_of_open hReadOpen` (burn-5 ReadCasesInst). The only remaining input is `ReadOpenPt`, the named open
read-case fields; when `ReadOpen` is proved, `s3_partTaken_bound_closed ... readOpenPt_closed` is the fully closed theorem.
New file only.
-/

open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **The land theorem** (D349): binders `hMNS hHeavy hSlow dcRes hReadOpen`. -/
theorem s3_partTaken_bound_closed :
    type_of% (fun (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree)
        (hSlow : S3CensusSlow.CensusSlow) (dcRes : DcLeavesRes) (hReadOpen : ReadOpenPt) =>
      s3_partTaken_bound_of_reads hMNS hHeavy hSlow dcRes (readCasesPt_of_open hReadOpen)) :=
  fun hMNS hHeavy hSlow dcRes hReadOpen =>
    s3_partTaken_bound_of_reads hMNS hHeavy hSlow dcRes (readCasesPt_of_open hReadOpen)

end

end IsaWitness.Std.Cycle.Proof
