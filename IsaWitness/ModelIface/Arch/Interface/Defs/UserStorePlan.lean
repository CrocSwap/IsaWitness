/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt

@[expose] public noncomputable section
namespace IsaWitness.Std.ArchExport.Mem.Store
open Sail ArmFull IsaWitness.Std.Translate IsaWitness.Std.Mem.Store

structure DataStoreAcc (acc : AccessDescriptor) : Prop where
  data : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_ASIMD
  write : acc.write = true
  read : acc.read = false
  plain : acc.exclusive = false ∧ acc.atomicop = false ∧ acc.rcw = false
noncomputable def writeAt? (s : State) (x : BitVec 64) (aligned : Bool) : Option (Nat × Option
    LeafUpdate) := do
  let c ← cfgAt s x
  okResult (translate c (memOf s)
      { fetch := false, read := false, write := true, aligned := aligned } x)
noncomputable def writePlan (s : State) (va : BitVec 64) (n : Nat) : Option (List (Nat × Option
    LeafUpdate)) :=
  (List.range n).mapM fun i => writeAt? s (va + BitVec.ofNat 64 i) (isAligned va n)

end IsaWitness.Std.ArchExport.Mem.Store
