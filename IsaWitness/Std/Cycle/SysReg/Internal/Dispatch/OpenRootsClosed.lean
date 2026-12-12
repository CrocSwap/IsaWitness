/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.OpenRootsInst
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.PmevTypeRoots
import IsaWitness.Std.Cycle.Proof.S3SysDbgBcrWr
import IsaWitness.Std.Cycle.Proof.S3SysDbgBvrRd
import IsaWitness.Std.Cycle.Proof.S3SysDbgBvrWrA
import IsaWitness.Std.Cycle.Proof.S3SysDbgBvrWrB
import IsaWitness.Std.Cycle.Proof.S3SysDbgWvrRd1
import IsaWitness.Std.Cycle.Proof.S3SysDbgWvrRd2

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- The remaining two PMEVTYPER reads and six debug handlers follow from the pointwise dispatch context. -/
public theorem rootsOpenPt_closed : RootsOpenPt := by
  intro W sX P
  have ctx := SysGen.sysRegCtx_of_gapCtx P.gap P.fp P.wd P.a64 P.spm
  exact ⟨SysGen.pmevRoot_c20edd6d6b9803a3 P.fp P.a64 ctx.perf,
    SysGen.pmevRoot_b0eea7edf1a1fecf P.fp P.a64 ctx.perf,
    DbgBvrRootsR.dbgbvrRead_rootOK P.fp P.a64 ctx.dbg ctx.dbgW,
    DbgWvrRootsA.dbgwvrReadA_rootOK P.fp P.a64 ctx.dbg ctx.dbgW,
    DbgWvrRootsB.dbgwvrReadB_rootOK P.fp P.a64 ctx.dbg ctx.dbgW,
    DbgBcrRootsW.dbgbcrWrite_rootOK P.fp P.a64 ctx.dbg ctx.dbgW,
    DbgBvrRootsWA.dbgbvrWriteA_rootOK P.fp P.a64 ctx.dbg ctx.dbgW,
    DbgBvrRootsWB.dbgbvrWriteB_rootOK P.fp P.a64 ctx.dbg ctx.dbgW⟩

/-- All 63 open dispatcher handlers are terminal-safe at the call state. -/
public theorem openRootsPt_closed : OpenRootsPt :=
  openRootsPt_of_open rootsOpenPt_closed

end IsaWitness.Std.Cycle.Proof
