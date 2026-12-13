/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0

@[expose] public noncomputable section

/-! Vocabulary moved from Core.P `Kit.Memory.Defs.AccDescAtomicEL0` with the same names (D821/D822/D825):
shared by Core.P and Step. -/
open IsaWitness.Std.SimdAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem
def accAcqRel0 (memop : MemOp) (tagchecked : Bool) (D : AccessDescriptor) (r : Regs) :
    AccessDescriptor :=
  { newAccDescGPR0 D r with
    acqsc := (memop == .MemOp_LOAD), relsc := (memop == .MemOp_STORE),
    read := (memop == .MemOp_LOAD), write := (memop == .MemOp_STORE),
    pan := true, tagchecked := tagchecked, transactional := tmeFlag r }
end IsaWitness.Std.Mem

namespace IsaWitness.Std.Mem
def accAcqRelProg (memop : MemOp) (tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  accDescProg (accAcqRel0 memop tagchecked) k
end IsaWitness.Std.Mem

namespace IsaWitness.Std.Mem
def accLOR0 (memop : MemOp) (tagchecked : Bool) (D : AccessDescriptor) (r : Regs) : AccessDescriptor
    :=
  { newAccDescGPR0 D r with
    acqsc := (memop == .MemOp_LOAD), relsc := (memop == .MemOp_STORE),
    limitedordered := true,
    read := (memop == .MemOp_LOAD), write := (memop == .MemOp_STORE),
    pan := true, tagchecked := tagchecked, transactional := tmeFlag r }
end IsaWitness.Std.Mem

namespace IsaWitness.Std.Mem
def accLORProg (memop : MemOp) (tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  accDescProg (accLOR0 memop tagchecked) k
end IsaWitness.Std.Mem

namespace IsaWitness.Std.Mem
def accLDAcqPC0 (tagchecked : Bool) (D : AccessDescriptor) (r : Regs) : AccessDescriptor :=
  { newAccDescGPR0 D r with
    acqpc := true, read := true, pan := true,
    tagchecked := tagchecked, transactional := tmeFlag r }
end IsaWitness.Std.Mem

namespace IsaWitness.Std.Mem
def accLDAcqPCProg (tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  accDescProg (accLDAcqPC0 tagchecked) k
end IsaWitness.Std.Mem
