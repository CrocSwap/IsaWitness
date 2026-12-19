/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecRet
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail ArmFull IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 20000

namespace SLab
export _root_.IsaWitness.Release.TwoRun.SLab (le_invSwap)
end SLab

theorem swapLabel : ∃ (_ : List Loc) (_ : Nat → Prop) (_ : Regs → Prop) (I : Regs → Prop)
    (P : State → Prop), ∀ s, P s → I s.regs :=
  ⟨[.field ._PC], fun _ => True, fun r => r = start.regs, fun r => r = start.regs,
    fun s => s = start, by intro s h; subst s; rfl⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun
