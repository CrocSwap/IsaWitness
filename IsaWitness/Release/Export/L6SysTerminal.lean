/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6DispatchAtCall
public import IsaWitness.Release.Export.L6TrapAllProjected

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.L6
open IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3SysRegDispatch
open IsaWitness.Release.Export.L6Retry

namespace IsaWitness.Release.Export.L6SysErrorCalls
set_option autoImplicit false

/-- Use the existing chip/OS scope to instantiate a register dispatcher at the
call state. Non-taken errors preserve the caller's projection by transitivity. -/
theorem terminalDispatch {W : Footprint} {r u : State}
    (gap : GapCtx fullInventory W r) (cfg : CfgScope r) (hi : ExecInvP W r u)
    (m : SailM Unit)
    (dispatch : TrapAllOK [] u (TakenRegs r) → DispatchInvs [] u →
      ∀ v, ExecInvW [] u v →
        StepOK (ExecW u) (fun t => ([] : Footprint) = [] → projRegs t = projRegs u)
          (TakenRegs r) (m v)) :
    RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) (m u) := by
  apply projectedTerminal (m := m) hi
  intro hu
  have step := dispatch (trapAllProjected hi) (dispatchAtCall gap cfg hi) u hu
  generalize m u = result at step ⊢
  cases result with
  | ok => exact step
  | error err t =>
    cases err with
    | User e =>
      refine ⟨step.1, ?_⟩
      have post := step.2
      split at post <;> split
      · exact post
      · contradiction
      · contradiction
      · exact (post rfl).trans (projRegs_of_execInvP hi)
    | _ => exact step

end IsaWitness.Release.Export.L6SysErrorCalls
