/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.LoadStore.Pair.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.LoadSingle

/-! Arch definitions Step and surge cite (D777), added beside the frozen [F] Defs
    (C2f: additions go in a new module). -/

@[expose] public noncomputable section

open IsaWitness.Std
open IsaWitness.Std IsaWitness.Std.Mem
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.LdstKit
open IsaWitness.Std.Mem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.LdstKit IsaWitness.Std.Mem.CallFootprintCore IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.ArchExport.LdstKit

def bigEndState (s : State) : State := bumpState 667 (skipState (regime0Sites s.regs) (bumpState 739
    s))


end IsaWitness.Std.ArchExport.LdstKit

namespace IsaWitness.Std.ArchExport.Mem.CallFootprintCore

/-- All `PField` locations plus `.nzcv` (the full `PSTATE` register). -/
def allPStateLocs : List Loc :=
  .nzcv :: [
    .pstate .D, .pstate .A, .pstate .I, .pstate .F, .pstate .EXLOCK, .pstate .PAN, .pstate .UAO,
    .pstate .DIT, .pstate .TCO, .pstate .PM, .pstate .PPEND, .pstate .BTYPE, .pstate .ZA, .pstate
        .SM,
    .pstate .ALLINT, .pstate .SS, .pstate .IL, .pstate .EL, .pstate .nRW, .pstate .SP, .pstate .Q,
    .pstate .GE, .pstate .SSBS, .pstate .IT, .pstate .J, .pstate .T, .pstate .E, .pstate .M
  ]


end IsaWitness.Std.ArchExport.Mem.CallFootprintCore

namespace IsaWitness.Std.ArchExport.Mem.Store

/-- Byte `i` a load returns: memory at its PA after the updates of bytes `0..i`. -/
noncomputable def planByte (ee : Bool) (plan : List (Nat × Option LeafUpdate)) (m : Std.ExtHashMap
    Nat (BitVec 8)) (i : Nat) :
    BitVec 8 :=
  (planUpd ee plan m (i + 1)).getD (plan.getD i (0, none)).1 0

/-- The common side conditions of a plan: no MMIO, no wrap, no store/read byte in a walked
descriptor.
(AMENDMENT (signed by Doug 2026-12-10): the no-wrap bound is `p.1 + 1 ≤ 2 ^ 56`.) -/
def PlanOk (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (plan : List (Nat ×
    Option LeafUpdate)) :
    Prop :=
  (∀ p ∈ plan, isMMIO p.1 = false) ∧ (∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56) ∧
  (∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
    ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
      ∀ p ∈ plan, p.1 ≠ a + j)


end IsaWitness.Std.ArchExport.Mem.Store

namespace IsaWitness.Std.ArchExport.Mem.Store

/-- The normal-WB case is atomic. Otherwise an ordered access requires alignment,
and the model's plain unaligned case uses its fixed LSE2 choice. -/
def transferAtomic (address : BitVec 64) (ad : AddressDescriptor) (acc : AccessDescriptor)
    (aligned pair initial : Bool) : SailM Bool :=
  if ((ad.memattrs.memtype == .MemType_Normal) && (ad.memattrs.inner.attrs == MemAttr_WB)) &&
      (ad.memattrs.outer.attrs == MemAttr_WB) then pure true
  else if ((((acc.exclusive || acc.atomicop) || acc.acqsc) || acc.acqpc) || acc.relsc) then do
    let reject ← (if !aligned then do
        let permit ← ConstrainUnpredictableBool .Unpredictable_MISALIGNEDATOMIC
        pure (!permit)
      else pure false : SailM Bool)
    if reject then do
      let fault ← AlignmentFault acc
      AArch64_Abort address fault
      pure initial
    else pure true
  else if aligned then pure (!pair)
  else __IMPDEF_boolean "FEAT_LSE2: access is atomic"


end IsaWitness.Std.ArchExport.Mem.Store
