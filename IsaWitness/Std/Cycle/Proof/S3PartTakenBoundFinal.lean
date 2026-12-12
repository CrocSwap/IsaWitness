/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.ReadClosed357
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.AutoGen
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.UnallocNoImpDef

open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Assemble dispatch at the actual call state. D357 affects only the read half. -/
theorem sysRegDispatchClosedPt357_proved : SysRegDispatchClosedPt357 := by
  intro W sX hC hFp hD ha64 hspm hpmu hpie hpoe htdcc
  have P : DispPt W sX := ⟨hC, hFp, hD, ha64, hspm, hpmu, hpie, hpoe, htdcc⟩
  have ctx := SysGen.sysRegCtx_of_gapCtx hC hFp hD ha64 hspm
  have hOpen := openRootsPt_closed P
  have hU := SysGen.unallocOKNoImpDef_of_ctx ctx
  exact ⟨fun op0 op1 crn crm op2 t ht hr hni hp =>
      readCaseOK357_closed P ctx op0 op1 crn crm op2 t ht hr hni hp
        (fun el => SysGen.autoGenReadNI ctx hOpen hU el _ _ _ _ _ t ht hni),
    sysRegWriteOKV2 hC htdcc ctx (SysGen.autoGenWriteNI ctx hOpen hU)
      (SysGen.pmswincNoOk ctx.fp ctx.a64 ctx.perf hpmu)⟩

/-- Versioned bound for programs satisfying LandScopeQ357 (D357/D358). -/
theorem s3_partTaken_bound_closedS :
    type_of% (fun (hSlow : S3CensusSlow.CensusSlow) (dcRes : DcLeavesRes) =>
      s3_partTaken_bound_of_closed357 hSlow dcRes sysRegDispatchClosedPt357_proved) :=
  fun hSlow dcRes =>
    s3_partTaken_bound_of_closed357 hSlow dcRes sysRegDispatchClosedPt357_proved

/-- W11 land bound under the per-program D357 scope. -/
theorem s3_partTaken_bound_final :
    type_of% (fun (hSlow : S3CensusSlow.CensusSlow) (dcRes : DcLeavesRes) =>
      s3_partTaken_bound_closedS hSlow dcRes) :=
  fun hSlow dcRes => s3_partTaken_bound_closedS hSlow dcRes

/-- LAND-CLOSE A: the land bound after the census rebase. Its only inputs are the census residual `CensusSlow` (11
`CallArgs` fields) and `DcLeavesRes`; `ModelCallsNoSee` and `HeavyFormsSeeFree` are proved (decisions 214, 235). -/
theorem s3_partTaken_bound_final' (hSlow : S3CensusSlow.CensusSlow) (dcRes : DcLeavesRes) :
    PartTakenScopedBy LandScopeQ357 :=
  s3_partTaken_bound_final hSlow dcRes

end

end IsaWitness.Std.Cycle.Proof
