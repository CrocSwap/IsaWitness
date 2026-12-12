/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteAssembly
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteDebugGroup
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteGicCrn4Pmr
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteGic12Scoped
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteCasePmu
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WritePmuOp1
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.UnallocNoImpDef
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3SysRegClose
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.UnallocNoImpDef

/-!
# DISPRES W3 integration (D337): the write conjunct of `SysRegDispatchOKV2`

`wrapWriteV2` proves the write wrapper on the V2 encoding scope from the dispatcher outside the IMPDEF space (`hAGw`,
burn-5 `autoGenWriteNI`, as `Dispatch/Closed.lean`'s `WrapOK` supplies it) and the gap context, by instantiating
pipeline's `wrapWrite_assembled` with each group's lemma:
* `op0 = 2`: lane-a3 `wrapWrite_debug_group` (`TdccOnAt` from `tdccOnAt_of_atom`, `NotDbgTempxtEnc`);
* `op0 = 3, crn = 4`: l6-2 `wrapWrite_gic4`;
* `op0 = 3, crn ∈ {9, 14}`: ct-1 `wrapWrite_pmu` with modsys `wrapWrite_op3_crn914_op1ne3` (`NotPmuTempxtEnc`);
* `op0 = 3, crn = 12`: lane-c `wrapWrite_gic12_scoped` (`NotGicTempxtEnc`).

One input remains named: `PmswincNoOk` (`PMSWINC_EL0` never returns normally from the dispatcher at EL0). `sysRegWriteOKV2`
is the write conjunct of `SysRegDispatchOKV2` verbatim.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- `PMSWINC_EL0` (`3, 3, 9, 12, 4`): the dispatcher never returns normally at EL0 (ct-1's `hSw`). -/
public abbrev PmswincNoOk (W : Footprint) (sX : IsaWitness.Std.State) : Prop :=
  ∀ t : Int, 0 ≤ t ∧ t ≤ 31 → ∀ el : BitVec 2,
    SysGen.G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0) (integer_subrange 3 2 0) (integer_subrange 9 3 0)
        (integer_subrange 4 2 0) (integer_subrange 12 3 0) t)

public theorem wrapWriteV2 {W : Footprint} {sX : IsaWitness.Std.State} (hC : GapCtx W sX)
    (htdcc : tdccAtom.holds sX.regs = true) (ctx : SysGen.SysRegCtx W sX)
    (hAGw : ∀ el op0 op1 CRn op2 CRm t, 0 ≤ t ∧ t ≤ 31 → SysGen.NotImpDefEnc op0 CRn →
      SysGen.GT W sX (AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t))
    (hSw : PmswincNoOk W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (hR : EncRange op0 op1 crn crm op2)
    (hni : NotImpDefEnc op0 crn) (hNP : NotPmuTempxtEnc op0 op1 crn crm op2)
    (hND : NotDbgTempxtEnc op0 op1 crn crm op2) (hNG : NotGicTempxtEnc op0 op1 crn crm op2) :
    SysGT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t) := by
  have hAG : ∀ el : BitVec 2, SysGen.GT W sX (AArch64_AutoGen_SysRegWrite el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t) :=
    fun el => hAGw el _ _ _ _ _ t ht hni
  have hD : SysGen.TdccOnAt W sX := tdccOnAt_of_atom hC htdcc
  exact SysGen.wrapWrite_assembled ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG
    (SysGen.wrapWrite_debug_group ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hD hND)
    (SysGen.wrapWrite_gic4 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG)
    (SysGen.wrapWrite_pmu ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hR.2.2.2.1 hNP.1
      (fun h0 h1 h9 h12 h4 el => by subst h0 h1 h9 h12 h4; exact hSw t ht el)
      (fun h0 h1 hc => by
        subst h0
        exact SysGen.wrapWrite_op3_crn914_op1ne3 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op1 crn crm op2 t ht
          hAG h1 hc (fun h => hNP.2 ⟨rfl, h⟩)))
    (SysGen.wrapWrite_gic12_scoped ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hNG)

/-- The write conjunct of `SysRegDispatchOKV2`. -/
public theorem sysRegWriteOKV2 {W : Footprint} {sX : IsaWitness.Std.State} (hC : GapCtx W sX)
    (htdcc : tdccAtom.holds sX.regs = true) (ctx : SysGen.SysRegCtx W sX)
    (hAGw : ∀ el op0 op1 CRn op2 CRm t, 0 ≤ t ∧ t ≤ 31 → SysGen.NotImpDefEnc op0 CRn →
      SysGen.GT W sX (AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t))
    (hSw : PmswincNoOk W sX) :
    ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → EncRange op0 op1 crn crm op2 → NotImpDefEnc op0 crn →
      NotPmuTempxtEnc op0 op1 crn crm op2 → NotDbgTempxtEnc op0 op1 crn crm op2 → NotGicTempxtEnc op0 op1 crn crm op2 →
      SysGT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t) :=
  fun op0 op1 crn crm op2 t ht hR hni hNP hND hNG =>
    wrapWriteV2 hC htdcc ctx hAGw hSw op0 op1 crn crm op2 t ht hR hni hNP hND hNG

end IsaWitness.Std.Cycle.Proof
