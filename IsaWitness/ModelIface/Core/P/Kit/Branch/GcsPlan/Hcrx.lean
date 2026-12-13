/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.Branch.GcsPlan.Defs
import IsaWitness.ModelIface.Core.P.Kit.Branch.GcsPlan.Defs

@[expose] public noncomputable section

/-! `hcrxPlan`, used by the LS64 step kits: moved down from `Forms.Branch.GcsPlan` (port layering
  fix; names unchanged). -/

open ArmFull ArmFull.Functions Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Forms.Branch
set_option autoImplicit false
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

private theorem el2Plan (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    EL2Enabled () s = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) s) := by
  rw [el2Enabled_run, el2EnabledSites s cfg.noAArch32Above cfg.aa64el0]

-- CORE: HCRX is reachable only with HCX and EL3 permission. The reachability
-- query repeats EL2Enabled and advances the exact same state-dependent sites.
theorem hcrxPlan (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    IsHCRXEL2Enabled () s =
      .ok (hcrxAvailable s.regs && el2At s.regs)
        (if hcrxAvailable s.regs then BtiStep.bumpsState (el2Sites s.regs) s else s) := by
  have h3 := haveEL3_eq s.regs cfg.noAArch32Above
  have he := el2Plan s cfg
  unfold IsHCRXEL2Enabled hcrxAvailable
  simp only [HaveFeatHCX, feature_run, bind, EStateM.bind, haveEL_run, h3,
    PreSail.readReg_apply, Regime.pure_apply, sail_ite_apply]
  change _ = _
  cases hf : featureAt s.regs .FEAT_HCX <;> cases h3 : hasEL3 s.regs <;>
    cases hbit : (_get_SCR_EL3_Type_HXEn (Register.SCR_EL3.get s.regs) == 0#1) <;>
    simp [hf, h3, hbit, he, sail_ite_apply, Regime.pure_apply, Register.SCR_EL3, Regs.ref_BitVec_64]
        at *

end IsaWitness.Std.Forms.Branch
