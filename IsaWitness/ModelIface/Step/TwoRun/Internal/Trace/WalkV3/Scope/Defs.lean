/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultLoop.Controls
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair.Scope

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak.V3Scope
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false

/-- Release scope for the address translator. -/
def TScope (s : State) : Prop :=
  WalkOff s ∧ IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1

structure SK {α : Type} (m : SailM α) : Prop where
  sc : ScopedChecked TScope m
  ks : KeepsScope TScope m

end IsaWitness.Std.Leak.V3Scope
