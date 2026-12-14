/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open IsaWitness.Std.Mem.Store
open IsaWitness.Std
namespace IsaWitness.ModelIface.Step.Supply.Arch.Memory.Defs.MemPlanStmt
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Mem
/-- Byte `i` a load returns: memory at its PA after the updates of bytes `0..i`. -/
noncomputable def planByte (ee : Bool) (plan : List (Nat × Option LeafUpdate))
    (m : Std.ExtHashMap Nat (BitVec 8)) (i : Nat) :
    BitVec 8 :=
  (planUpd ee plan m (i + 1)).getD (plan.getD i (0, none)).1 0

end IsaWitness.ModelIface.Step.Supply.Arch.Memory.Defs.MemPlanStmt

namespace IsaWitness.Std.Mem.Store
export IsaWitness.ModelIface.Step.Supply.Arch.Memory.Defs.MemPlanStmt (planByte)
end IsaWitness.Std.Mem.Store
