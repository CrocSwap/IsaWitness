/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteIntegrate
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WritePmswincStop
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3SysRegClose

/-!
# DISPRES W3: the write conjunct of `SysRegDispatchOKV2`, residual-free

`sysRegWriteOKV2_closed` discharges `sysRegWriteOKV2`'s named input `PmswincNoOk` with lane-a3's `pmswincNoOk` from
`PmuSwOffAt` (`DispPt.pmuSw`). For `Dispatch/Closed.lean`'s `WrapOK`, the write half is
`sysRegWriteOKV2_closed P.gap P.tdcc P.pmuSw ctx hAGw`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- The write conjunct of `SysRegDispatchOKV2`, residual-free: the `DispPt` fields, the context and the dispatcher only. -/
public theorem sysRegWriteOKV2_closed {W : Footprint} {sX : IsaWitness.Std.State} (hC : GapCtx W sX)
    (htdcc : tdccAtom.holds sX.regs = true) (hpmu : PmuSwOffAt W sX) (ctx : SysGen.SysRegCtx W sX)
    (hAGw : ∀ el op0 op1 CRn op2 CRm t, 0 ≤ t ∧ t ≤ 31 → SysGen.NotImpDefEnc op0 CRn →
      SysGen.GT W sX (AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t)) :
    ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → EncRange op0 op1 crn crm op2 → NotImpDefEnc op0 crn →
      NotPmuTempxtEnc op0 op1 crn crm op2 → NotDbgTempxtEnc op0 op1 crn crm op2 → NotGicTempxtEnc op0 op1 crn crm op2 →
      SysGT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t) :=
  sysRegWriteOKV2 hC htdcc ctx hAGw (SysGen.pmswincNoOk ctx.fp ctx.a64 ctx.perf hpmu)

end IsaWitness.Std.Cycle.Proof
