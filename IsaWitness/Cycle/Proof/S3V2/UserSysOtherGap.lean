/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore

/-!
# S3 V2 `userSysOtherCalls_gap` (D899)

Discharges `S3V2Top.Leaves.userSysOtherCalls_gap` from `SysTableCore.Facts.checkSystemAccess_off`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.UserSysOtherGap
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

set_option maxRecDepth 20000 in
/-- `Call.userSys (.dcZva t)` in `RunOK2` shape from the DC ZVA leaf. -/
theorem userSysDcZva_runOK2 [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts]
    {W : Footprint} {sX u : State} (t : BitVec 5) (hI : ExecInvW W sX u)
    (hZva : SysLeafOK W sX ArmFull.Functions.DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.dcZva t)).run u) := by
  have hNoTme : featureAt u.regs .FEAT_TME = false := hI.1.1.2.1.1.2.1
  have hc := IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts.checkSystemAccess_off
    1#2 3#3 7#4 4#4 1#3 t 0#1 u hNoTme
  have e : (Call.userSys (.dcZva t)).run u =
      ArmFull.Functions.DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc u.regs.PSTATE.EL
        1#2 3#3 7#4 1#3 4#4 (t.toNat : Int) u := by
    change (ArmFull.Functions.AArch64_CheckSystemAccess 1#2 3#3 7#4 4#4 1#3 t 0#1 >>= fun _ =>
      (ArmFull.readReg Register.PSTATE >>= fun ps =>
        ArmFull.Functions.DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc ps.EL
          1#2 3#3 7#4 1#3 4#4 t.toNat : SailM Unit))
        u = _
    simp only [Bind.bind, EStateM.bind, hc]
    rfl
  rw [e]
  unfold SysLeafOK at hZva
  exact hZva _ _ _ _ _ _ _ ⟨Int.natCast_nonneg _, by have := t.isLt; omega⟩ u hI

/-- D899: discharges `S3V2Top.Leaves.userSysOtherCalls_gap`. -/
theorem userSysOtherCalls_gap_proved [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts] :
    S3V2F.userSysOtherCalls_gap := by
  intro W sX u op hne hnt hI hZva
  cases op with
  | dcZva t => exact userSysDcZva_runOK2 t hI hZva
  | timedWait tw => exact absurd rfl (hne tw)
  | _ => exact absurd trivial hnt

end IsaWitness.Cycle.Proof.S3V2.UserSysOtherGap
