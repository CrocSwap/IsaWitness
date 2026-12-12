/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.DcZeroScope
public import IsaWitness.Std.Cycle.Proof.DcVa.DcConstruct
public import IsaWitness.Std.Cycle.Proof.DcVa.DcOutcome

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

public theorem dcTranslate_contract (step : StDcS1) {W : Footprint} {sX : State} (hC : GapCtx W sX) :
    DcTranslateContract W sX := by
  constructor
  · intro cr va size u hu
    obtain ⟨acc,t,c,hrun,hr,hm,ht,hI,_,_⟩ := dcConstruct hC hu va cr .AccessType_DC (.inl rfl)
    exact dcTranslateOutcome_bind (x := CreateAccDescDC cr) step hu size hrun hr hm ht hI
  · intro cr va size u hu
    obtain ⟨acc,t,c,hrun,hr,hm,ht,hI,_,_⟩ := dcConstruct hC hu va cr .AccessType_IC (.inr rfl)
    exact dcTranslateOutcome_bind (x := CreateAccDescIC cr) step hu size hrun hr hm ht hI

public theorem dcZeroTranslate_contract (step : StDcS1) {W : Footprint} {sX : State} (hC : GapCtx W sX) :
    DcZeroTranslateContract W sX := by
  intro acc va size u hu hd
  obtain ⟨c,hI,_⟩ := dcZero_scope hC hu va acc hd
  exact dcTranslateOutcome_cache step hu hI size

end IsaWitness.Std.Cycle.Proof.DcVa
