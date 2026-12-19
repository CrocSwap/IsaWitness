/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- A call-free, raise-free, choice-free program tail that always terminates with `.ok ()`. -/
inductive BranchTail : Prog → Prop
  | done : BranchTail .done
  | write {g : State → Regs → Regs} {fp : Footprint} {k : Prog} :
      BranchTail k → BranchTail (.setRegs g fp k)
  | peek {α : Type} {f : Regs → α} {k : α → Prog} :
      (∀ a, BranchTail (k a)) → BranchTail (.peek f k)
  | test {f : State → Bool} {t e : Prog} :
      BranchTail t → BranchTail e → BranchTail (.test f t e)

end IsaWitness.Cycle.Proof.User.Faults
