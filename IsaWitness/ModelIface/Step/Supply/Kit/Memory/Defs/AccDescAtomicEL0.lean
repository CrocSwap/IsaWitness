/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace IsaWitness.Std.Mem
noncomputable section
def accAcqRel0 (memop : MemOp) (tagchecked : Bool) (D : AccessDescriptor) (r : Regs) :
    AccessDescriptor :=
  { newAccDescGPR0 D r with
    acqsc := (memop == .MemOp_LOAD), relsc := (memop == .MemOp_STORE),
    read := (memop == .MemOp_LOAD), write := (memop == .MemOp_STORE),
    pan := true, tagchecked := tagchecked, transactional := tmeFlag r }

def accAcqRelProg (memop : MemOp) (tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  accDescProg (accAcqRel0 memop tagchecked) k

/-! ## 2. `CreateAccDescLOR` (`LDLAR*`, `STLLR*`) -/

def accLOR0 (memop : MemOp) (tagchecked : Bool) (D : AccessDescriptor) (r : Regs) : AccessDescriptor
    :=
  { newAccDescGPR0 D r with
    acqsc := (memop == .MemOp_LOAD), relsc := (memop == .MemOp_STORE),
    limitedordered := true,
    read := (memop == .MemOp_LOAD), write := (memop == .MemOp_STORE),
    pan := true, tagchecked := tagchecked, transactional := tmeFlag r }

def accLORProg (memop : MemOp) (tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  accDescProg (accLOR0 memop tagchecked) k

/-! ## 3. `CreateAccDescLDAcqPC` (`LDAPR*`) -/

def accLDAcqPC0 (tagchecked : Bool) (D : AccessDescriptor) (r : Regs) : AccessDescriptor :=
  { newAccDescGPR0 D r with
    acqpc := true, read := true, pan := true,
    tagchecked := tagchecked, transactional := tmeFlag r }

def accLDAcqPCProg (tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  accDescProg (accLDAcqPC0 tagchecked) k

/-! ## 4. `CreateAccDescAtomicOp` (`CAS*`, `LDADD*`..`LDUMIN*`, `SWP*`) -/

end
end IsaWitness.Std.Mem
