/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Stmts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Translate.ArchFactsProof.Witness`
that ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.ArchFacts.Witness
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
/-- Writing a descriptor `p.2` at `p.1` (little-endian) is `applyUpdate` of this update. -/
def descUpd (p : Nat × BitVec 64) : LeafUpdate := { addr := p.1, old := 0, new := p.2 }

noncomputable def memOfList (ds : List (Nat × BitVec 64)) : Std.ExtHashMap Nat (BitVec 8) :=
  ds.foldl (fun m p => applyUpdate false m (some (descUpd p))) ∅

def tcr : BitVec 64 := 16#64 ||| (16#64 <<< 16) ||| (2#64 <<< 30) ||| (1#64 <<< 39)

def T0 : Nat := 0x10000

def T1 : Nat := 0x11000

def T2 : Nat := 0x12000

def T3 : Nat := 0x13000

def P : Nat := 0x20000

/-- Table descriptor. -/
def tbl (n : Nat) : BitVec 64 := BitVec.ofNat 64 (n ||| 3)

/-- Page descriptor: EL0 read/write (AP[1] = 1), access flag `af`, AttrIndx 0. -/
def page (n : Nat) (af : Bool) : BitVec 64 :=
  BitVec.ofNat 64 (n ||| 3 ||| (1 <<< 6) ||| (if af then 1 <<< 10 else 0))

/-- Tables: VA 0x1000 → `leaf` (with access flag `af`), VA 0x2000 → the level-3 table page (access
  flag set). -/
def descs (leaf : Nat) (af : Bool) : List (Nat × BitVec 64) :=
  [(T0, tbl T1), (T1, tbl T2), (T2, tbl T3), (T3 + 8, page leaf af), (T3 + 16, page T3 true),
   (P, 0x1122334455667788#64)]

/-- The low 64 bits of TTBR0_EL1 live in the model's `TTBR0_NS` (`TTBR0_EL1_read` merges them over
  `_TTBR0_EL1`). -/
noncomputable def regsA : Regs :=
  Register.FeatureImpl.set ((default : Regs).FeatureImpl.set 47 true (of_decide_eq_true rfl)) <|
      -- FEAT_HAFDBS (HA honoured)
  Register.TTBR0_NS.set (BitVec.ofNat 64 T0)
    (Register.__supported_pa_size.set 48 (Register.TCR_EL1.set tcr (Register.SCTLR_EL1.set 1#64
        default)))

noncomputable def st (leaf : Nat) (af : Bool) : State :=
  { (default : State) with regs := regsA, mem := memOfList (descs leaf af) }

end IsaWitness.Std.ArchFacts.Witness
