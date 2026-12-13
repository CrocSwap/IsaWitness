/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteMemoryGcsAgreement
public import IsaWitness.ModelIface.Step.Kit.UserView.Liftable
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteMemoryCallGlue

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 1800000

public section

/-- Agreement of the actual Sail handler for each memory constructor admitted by the v1 profile. -/
theorem memoryAction {α : Type} (c : Mem.Call α) (kind : c.kind ∈ v1Calls) :
    ActionRequires ConcreteMemoryDataScope.reads c.run := by
  cases c with
  | read va n acc => exact toRequires (Leaf.ArmFull.Functions.Mem_read va n acc)
  | readP va n acc pair => exact toRequires (Leaf.ArmFull.Functions.Mem_read__1 va n acc pair)
  | write va n acc data => exact toRequires (Leaf.ArmFull.Functions.Mem_set va n acc data)
  | writeP va n acc pair data => exact toRequires (Leaf.ArmFull.Functions.Mem_set__1 va n acc pair
                                                   data)
  | writePO va n acc pair hi data => exact toRequires (Leaf.ArmFull.Functions.Mem_set__2 va n acc
                                                       pair hi data)
  | atomic va cmp atom acc => exact toRequires (Leaf.ArmFull.Functions.MemAtomic va cmp atom acc)
  | setExclusive va size => exact toRequires (Leaf.ArmFull.Functions.AArch64_SetExclusiveMonitors
                                              va size)
  | exclusivePass va size => exact toRequires (Leaf.ArmFull.Functions.AArch64_ExclusiveMonitorsPass
                                               va size)
  | load64B va acc => exact toRequires (Leaf.ArmFull.Functions.MemLoad64B va acc)
  | store64B va data acc => exact toRequires (Leaf.ArmFull.Functions.MemStore64B va data acc)
  | store64BRet va data acc => exact toRequires (Leaf.ArmFull.Functions.MemStore64BWithRet va data
                                                 acc)
  | gcsPush va => exact toRequires (Leaf.ArmFull.Functions.AddGCSRecord va)
  | gcsPop va inst => exact toRequires (Leaf.ArmFull.Functions.LoadCheckGCSRecord va inst)
  | atomicRCW =>
    exact False.elim ((by decide : CallKind.atomicRCW ∉ v1Calls) kind)
  | tagRead =>
    exact False.elim ((by decide : CallKind.tagRead ∉ v1Calls) kind)
  | tagWrite =>
    exact False.elim ((by decide : CallKind.tagWrite ∉ v1Calls) kind)


end
end IsaWitness.Std.UserView.ConcreteMemoryCallGlue
