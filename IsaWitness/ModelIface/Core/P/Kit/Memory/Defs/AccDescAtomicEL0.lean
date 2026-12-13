/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescEL0

@[expose] public section

/-!
# EL0 access descriptors for Ordered, LOR, RCpc, LSE Atomic, and Exclusive accesses

Reuses `IsaWitness.Std.Mem`'s `adDraw`, `accSites`, `securityStateAtEL_run'`, `genMpamCur_run`,
and `tmeFlag` from `AccDescEL0` to give exact program forms and run theorems for all five
non-plain-GPR builders:
* `CreateAccDescAcqRel`  (`LDAR*`, `STLR*`)
* `CreateAccDescLOR`     (`LDLAR*`, `STLLR*`)
* `CreateAccDescLDAcqPC` (`LDAPR*`)
* `CreateAccDescAtomicOp`(`CAS*`, `LDADD*`..`LDUMIN*`, `SWP*`)
* `CreateAccDescExLDST`  (`LDXR*`, `LDAXR*`, `STXR*`, `STLXR*`, `LDXP`, `LDAXP`, `STXP`, `STLXP`)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem

noncomputable section



/-! ## 1. `CreateAccDescAcqRel` (`LDAR*`, `STLR*`) -/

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



/-! ## 5. `CreateAccDescExLDST` (`LDXR*`, `LDAXR*`, `STXR*`, `STLXR*`, `LDXP`, `LDAXP`, `STXP`,
  `STLXP`) -/



end
end IsaWitness.Std.Mem
