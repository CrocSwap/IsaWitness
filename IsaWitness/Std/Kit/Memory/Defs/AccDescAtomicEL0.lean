/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Memory.Internal.AccDescEL0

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

/-- Base `NewAccDesc AccessType_GPR` value at EL0 from draw `D`. -/
def newAccDescGPR0 (D : AccessDescriptor) (r : Regs) : AccessDescriptor :=
  { D with
    acctype := .AccessType_GPR, el := r.PSTATE.EL, ss := security0 r,
    acqsc := false, acqpc := false, relsc := false, limitedordered := false,
    exclusive := false, rcw := false, rcws := false, atomicop := false,
    nontemporal := false, read := false, write := false, pan := false,
    nonfault := false, firstfault := false, first := false, contiguous := false,
    streamingsve := false, ls64 := false, mops := false, a32lsmd := false,
    tagchecked := false, tagaccess := false, transactional := false,
    mpam := mpamGPR0 r }

/-- Generic EL0 descriptor program from a pure descriptor builder `f D r`. -/
def accDescProg (f : AccessDescriptor → Regs → AccessDescriptor) (k : AccessDescriptor → Prog) : Prog :=
  .choose 769 (.model .AccessDescriptor) fun D =>
    .skip accSites (.peek (f D) k)

/-! ## 1. `CreateAccDescAcqRel` (`LDAR*`, `STLR*`) -/

def accAcqRel0 (memop : MemOp) (tagchecked : Bool) (D : AccessDescriptor) (r : Regs) : AccessDescriptor :=
  { newAccDescGPR0 D r with
    acqsc := (memop == .MemOp_LOAD), relsc := (memop == .MemOp_STORE),
    read := (memop == .MemOp_LOAD), write := (memop == .MemOp_STORE),
    pan := true, tagchecked := tagchecked, transactional := tmeFlag r }

def accAcqRelProg (memop : MemOp) (tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  accDescProg (accAcqRel0 memop tagchecked) k

/-! ## 2. `CreateAccDescLOR` (`LDLAR*`, `STLLR*`) -/

def accLOR0 (memop : MemOp) (tagchecked : Bool) (D : AccessDescriptor) (r : Regs) : AccessDescriptor :=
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

def accAtomicOp0 (modop : MemAtomicOp) (acquire release tagchecked : Bool) (D : AccessDescriptor) (r : Regs) :
    AccessDescriptor :=
  { newAccDescGPR0 D r with
    acqsc := acquire, relsc := release, atomicop := true, modop := modop,
    read := true, write := true, pan := true,
    tagchecked := tagchecked, transactional := tmeFlag r }

def accAtomicOpProg (modop : MemAtomicOp) (acquire release tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  accDescProg (accAtomicOp0 modop acquire release tagchecked) k

/-! ## 5. `CreateAccDescExLDST` (`LDXR*`, `LDAXR*`, `STXR*`, `STLXR*`, `LDXP`, `LDAXP`, `STXP`, `STLXP`) -/

def accExLDST0 (memop : MemOp) (acqrel tagchecked : Bool) (D : AccessDescriptor) (r : Regs) : AccessDescriptor :=
  { newAccDescGPR0 D r with
    acqsc := (acqrel && (memop == .MemOp_LOAD)),
    relsc := (acqrel && (memop == .MemOp_STORE)),
    exclusive := true,
    read := (memop == .MemOp_LOAD), write := (memop == .MemOp_STORE),
    pan := true, tagchecked := tagchecked, transactional := tmeFlag r }

def accExLDSTProg (memop : MemOp) (acqrel tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  accDescProg (accExLDST0 memop acqrel tagchecked) k

end
end IsaWitness.Std.Mem
