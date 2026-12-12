/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.SysCensusRest
public import IsaWitness.Std.Cycle.Proof.S3CensusEncInventory
public import IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfg
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
@[expose] public section

/-- Residual dispatches of the actual six forms. MSR immediate only uses the
access check and PSTATE write, both proved separately. -/
def SystemDispatch : SysOp → Prop
  | .read .. | .write .. | .instr .. | .instrR .. | .instr128 .. => True
  | _ => False

/-- The configuration is transported from the start. Encoding bounds come
from the decoder. Neither needs to be added to the word restriction. -/
def SystemDispatchErrors (W : Footprint) (x : State) : Prop :=
  ∀ (op : SysOp) (u : State), SystemDispatch op → GapCtx W x → WriteFpOK W →
    W.Pairwise Exception.Disj → CfgScope u → ExecInvP W x u →
    ErrorCallQ u (.sys op) → SysEncQ u (.sys op) →
    (¬ PartTakenTerm (.sys op) → RunOK2 (ExecInvP W x) (fun v => projRegs v = projRegs x)
      (TakenRegs x) (op.run u)) ∧
    (PartTakenTerm (.sys op) → RunOK2 (fun _ => True) (fun v => projRegs v = projRegs x)
      (TakenRegs x) (op.run u))

/-- The only userSys operations are keyed register accesses. The separate sys
    operations never read or write a 128-bit register pair. -/
def SystemDispatchScope : ∀ {α : Type}, State → Call α → Prop
  | _, _, .userSys (.read _ _) | _, _, .userSys (.write _ _) => True
  | _, _, .userSys _ => False
  | _, _, .sys (.read128 ..) | _, _, .sys (.write128 ..) => False
  | _, _, _ => True

end
end IsaWitness.Std.Cycle.Proof
