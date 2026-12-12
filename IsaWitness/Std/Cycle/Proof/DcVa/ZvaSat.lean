/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.Zva
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall

/-! # Non-vacuity of the DC ZVA premises' descriptor clause (decision 264)

At the pilot state (`execInv_pilot`) with the empty footprint the call state is strong, and the DC ZVA descriptor
built from its registers exists (`DcZeroDesc`): the strong-state and descriptor antecedents of
`DcZeroTranslateContract` and `ZvaStoreFrame` are jointly satisfiable. -/

open Sail ArmFull ArmFull.Functions

namespace IsaWitness.Std.Cycle.Proof.DcVa
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

public section

theorem dcZeroDesc_sat : ∃ (W : Footprint) (sX u : State) (acc : AccessDescriptor),
    ExecInvW W sX u ∧ DcZeroDesc u.regs acc := by
  obtain ⟨s, hs⟩ := execInv_pilot
  have hW : ExecInvW [] s s := execInvW_iff.2 ⟨hs, rfl⟩
  have uc := SysOpsW.userCtx_of_strong hW.1.1
  obtain ⟨acc, t, h, -, -, -⟩ := Mem.createAccDescDCZero_same false true s uc.el0 uc.noAArch32Above uc.aa64el0
    uc.securityEncoding uc.aarch64 hW.1.1.2.1.1.2.1
  exact ⟨[], s, s, acc, hW, s, t, rfl, h⟩

end

end IsaWitness.Std.Cycle.Proof.DcVa
