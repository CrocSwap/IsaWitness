/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `LaneSplitPrefix` — BTI prefix elimination for lane splits (D1048) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.BtiStep
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

theorem laneSplitPrefix_of_btype
    [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
    (sX : State) (hb : sX.regs.PSTATE.BTYPE = 0#2) (see : Int) (sites : List Nat) :
    btiFault (bumpsState sites { sX with regs := Register.SEE.set see sX.regs }) = false := by
  have hz :
      (bumpsState sites { sX with regs := Register.SEE.set see sX.regs }).regs.PSTATE.BTYPE =
        0#2 := by
    rw [bumpsState_regs]
    exact hb
  unfold btiFault
  rw [hz]
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_and]

theorem laneSplitPrefixRegs
    [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
    (x : State) (see : Int) (sites : List Nat) :
    projRegs (bumpsState sites { x with regs := Register.SEE.set see x.regs }) = projRegs x := by
  unfold projRegs
  rw [bumpsState_regs]
  rfl

end IsaWitness.Cycle.Proof.User.Lanes
