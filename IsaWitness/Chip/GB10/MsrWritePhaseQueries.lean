/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrWritePhaseRules
public import IsaWitness.Std.Model.Closure.Core
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Chip.GB10.MsrWritePhase
import all IsaWitness.Chip
import all IsaWitness.Chip.Discharge
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Agreement.Internal.FlagQueryAgreement
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrPhaseAgreement
import Lean

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.Exception IsaWitness.Std.SimdAccess
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure
namespace IsaWitness.Chip.GB10.MsrPhase
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
#msr_gen ArmFull.Functions.EDSCR_read
#msr_gen ArmFull.Functions.EL2Enabled
#msr_gen ArmFull.Functions.ELIsInHost
#msr_gen ArmFull.Functions.IsInHost
#msr_gen ArmFull.Functions.HaveEL
#msr_gen ArmFull.Functions.IsFeatureImplemented
#msr_gen ArmFull.Functions.EffectiveHCR_EL2_NVx
#msr_gen ArmFull.Functions.EffectiveHCR_EL2_E2H
#msr_gen ArmFull.Functions.EffectiveTGE
#msr_gen ArmFull.Functions.IsSecureEL2Enabled
#msr_gen ArmFull.Functions.IsHighestEL
#msr_gen ArmFull.Functions.Halted
#msr_gen ArmFull.Functions.HaveSecureState
#msr_gen ArmFull.Functions.EffectiveSCR_EL3_NS
#msr_gen ArmFull.Functions.HaveRME
#msr_gen ArmFull.Functions.HaveSecureEL2Ext
#msr_gen ArmFull.Functions.Unreachable
namespace Known.ArmFull.Functions
theorem SecurityStateAtEL : ∀ el, Keeps (_root_.ArmFull.Functions.SecurityStateAtEL el) := by
  intro el; unfold _root_.ArmFull.Functions.SecurityStateAtEL
  msr_steps_no_unfold
  all_goals (split <;> msr_steps_no_unfold)

end Known.ArmFull.Functions
#msr_gen ArmFull.Functions.IsCurrentSecurityState
#msr_gen ArmFull.Functions.ICC_SRE_EL1_read
#msr_gen ArmFull.Functions.MPAM3_EL3_read
#msr_gen ArmFull.Functions.PhysicalCountInt
#msr_gen ArmFull.Functions.IsG1ActivityMonitorImplemented
#msr_gen ArmFull.Functions.IsG1ActivityMonitorOffsetImplemented
#msr_gen ArmFull.Functions.AArch64_GetNumEventCountersAccessible
#msr_gen ArmFull.Functions.__get_selected_SPMACCESSR_EL1_field
#msr_gen ArmFull.Functions.__get_selected_SPMACCESSR_EL2_field
#msr_gen ArmFull.Functions.__get_selected_SPMACCESSR_EL3_field
#msr_gen ArmFull.Functions.ConstrainUnpredictableBool

end IsaWitness.Chip.GB10.MsrPhase
end
