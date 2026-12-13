/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryRestore
import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkReadiness
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option Elab.async false

theorem gicAck_snapshot :
    Preserves walkSnapshot (__GIC_AcknowledgeInterrupt ()) := by
  unfold __GIC_AcknowledgeInterrupt
  refine bind_preserves _ _ _ (fun _ => rfl) ?_
  intro pending
  cases pending with
  | none => exact pure_preserves _ _
  | some irq =>
    have disjoint : walkWrites.Pairwise Exception.Disj := by unfold Exception.Disj; decide
    refine bind_preserves _ _ _
      (fun s => Exception.restore_copy_mem disjoint
        (l := .bOption_InterruptID .__GIC_Pending) (by decide) default
        { s.regs with bank_Option_InterruptID := fun _ => none } s.regs) fun _ => ?_
    refine bind_preserves _ _ _
      (fun s => Exception.restore_copy_mem disjoint
        (l := .bOption_InterruptID .__GIC_Active) (by decide) default
        { s.regs with bank_Option_InterruptID := fun _ => some irq } s.regs) fun _ => ?_
    exact pure_preserves _ _

set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.UserView.Decode.CacheWalk.gicAck_snapshot" in
source_footprint_frame cacheRead_snapshot :
  (fun (ad : AddressDescriptor) (size : Nat) (acc : AccessDescriptor) (ti : Option TranslationInfo) =>
    PhysMemRead ad size acc ti) using walkSnapshot


end IsaWitness.Std.UserView.Decode.CacheWalk
end
