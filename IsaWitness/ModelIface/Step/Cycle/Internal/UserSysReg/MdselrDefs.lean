/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
namespace IsaWitness.ModelIface.Step.SysReg.Projected
set_option autoImplicit false

/-- The debug-count locations `C27cEnsureDebugConfig` may write. -/
def dbgCountLocs : List Loc :=
  [.bInt .NUM_BREAKPOINTS, .bInt .NUM_WATCHPOINTS, .bInt .__num_ctx_breakpoints]

/-- The locations `DebugResourcesWellFormed` reads. -/
def dbgCfgLocs : List Loc := dbgCountLocs ++ [.field .FeatureImpl]

/-- Pure SameRMT predicate on `ExecW sX`. -/
def Pw (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecW sX s → ∃ v t, m s = .ok v t ∧
    ExecW sX t ∧ t.regs.PSTATE = s.regs.PSTATE ∧ t.regs.FeatureImpl = s.regs.FeatureImpl ∧ projRegs
      t = projRegs s

end IsaWitness.ModelIface.Step.SysReg.Projected
