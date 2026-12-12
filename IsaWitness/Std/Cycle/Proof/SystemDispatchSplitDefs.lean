/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.SystemDispatchDefs
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
@[expose] public section

/-! # The split of `SystemDispatchErrors` (D402: register half modsys, instruction half burn-5)

Definitions only (H6). `SysRegErrors` and `SysInstrErrors` are `SystemDispatchErrors` restricted to the register
operations (`read`, `write`) and the instruction operations (`instr`, `instrR`, `instr128`), with the same hypotheses
and both `RunOK2` arms. `systemDispatchErrors_of_parts` is the case split. -/

/-- The register operations of the dispatch. -/
def SysRegOp : SysOp → Prop
  | .read .. | .write .. => True
  | _ => False

/-- The instruction operations of the dispatch. -/
def SysInstrOp : SysOp → Prop
  | .instr .. | .instrR .. | .instr128 .. => True
  | _ => False

/-- `SystemDispatchErrors` at the register operations. -/
def SysRegErrors (W : Footprint) (x : State) : Prop :=
  ∀ (op : SysOp) (u : State), SysRegOp op → GapCtx W x → WriteFpOK W →
    W.Pairwise Exception.Disj → CfgScope u → ExecInvP W x u →
    ErrorCallQ u (.sys op) → SysEncQ u (.sys op) →
    (¬ PartTakenTerm (.sys op) → RunOK2 (ExecInvP W x) (fun v => projRegs v = projRegs x)
      (TakenRegs x) (op.run u)) ∧
    (PartTakenTerm (.sys op) → RunOK2 (fun _ => True) (fun v => projRegs v = projRegs x)
      (TakenRegs x) (op.run u))

/-- `SystemDispatchErrors` at the instruction operations. -/
def SysInstrErrors (W : Footprint) (x : State) : Prop :=
  ∀ (op : SysOp) (u : State), SysInstrOp op → GapCtx W x → WriteFpOK W →
    W.Pairwise Exception.Disj → CfgScope u → ExecInvP W x u →
    ErrorCallQ u (.sys op) → SysEncQ u (.sys op) →
    (¬ PartTakenTerm (.sys op) → RunOK2 (ExecInvP W x) (fun v => projRegs v = projRegs x)
      (TakenRegs x) (op.run u)) ∧
    (PartTakenTerm (.sys op) → RunOK2 (fun _ => True) (fun v => projRegs v = projRegs x)
      (TakenRegs x) (op.run u))

end

/-- The dispatch obligation from its two halves. -/
public theorem systemDispatchErrors_of_parts {W : Footprint} {x : State}
    (regs : SysRegErrors W x) (instrs : SysInstrErrors W x) : SystemDispatchErrors W x := by
  intro op u hd
  cases op with
  | read _ _ _ _ _ _ => exact regs _ u trivial
  | write _ _ _ _ _ _ => exact regs _ u trivial
  | instr _ _ _ _ _ _ => exact instrs _ u trivial
  | instrR _ _ _ _ _ _ => exact instrs _ u trivial
  | instr128 _ _ _ _ _ _ _ => exact instrs _ u trivial
  | _ => exact (hd : False).elim

end IsaWitness.Std.Cycle.Proof
