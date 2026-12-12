/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Closed
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteIntegrate
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WritePmswincStop
public import IsaWitness.Std.Cycle.Proof.S3PartTakenBoundEncClosed
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2

/-!
# DISPRES W11: the land theorem with the write side closed

`WrapOK` from the read cases (`ReadCasesPt`) and the closed write half (pipeline `sysRegWriteOKV2`, lane-a3
`pmswincNoOk`). The land theorem's dispRes residual is `OpenRootsPt` (open handler roots) and `ReadCasesPt`. New file only.
-/

open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- `WrapOK` from W2's read cases; the write half is closed (pipeline `sysRegWriteOKV2`, lane-a3 `pmswincNoOk`). -/
theorem wrapOK_of_readCases (hRC : ReadCasesPt) : WrapOK := fun P ctx hAGr hAGw =>
  ⟨fun op0 op1 crn crm op2 t ht hr hni =>
      readCaseOK_of_cases hRC P ctx op0 op1 crn crm op2 t ht hr hni (fun el => hAGr el _ _ _ _ _ t ht hni),
   sysRegWriteOKV2 P.gap P.tdcc ctx hAGw (SysGen.pmswincNoOk ctx.fp ctx.a64 ctx.perf P.pmuSw)⟩

/-- The land theorem, write side closed: binders hMNS hHeavy hSlow dcRes hRoots hRC. -/
theorem s3_partTaken_bound_of_rootsReads :
    type_of% (fun (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree)
        (hSlow : S3CensusSlow.CensusSlow) (dcRes : DcLeavesRes) (hRoots : OpenRootsPt) (hRC : ReadCasesPt) =>
      s3_partTaken_bound_of_closedPt hMNS hHeavy hSlow dcRes (sysRegDispatchClosedPt_of_parts hRoots (wrapOK_of_readCases hRC))) :=
  fun hMNS hHeavy hSlow dcRes hRoots hRC =>
    s3_partTaken_bound_of_closedPt hMNS hHeavy hSlow dcRes (sysRegDispatchClosedPt_of_parts hRoots (wrapOK_of_readCases hRC))

end

end IsaWitness.Std.Cycle.Proof
