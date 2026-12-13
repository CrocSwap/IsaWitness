/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import ArmFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.Arch.Interface.Translate.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.LoadStore.Pair.Defs
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Memory.Defs.LoadChunk` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option autoImplicit false
/-- These state components survive ordinary physical reads and occurrence advances.
AMENDMENT (signed by Doug 2026-12-10): read-side tags (`tags`). -/
structure DataReadFrame (s t : State) : Prop where
  regs : t.regs = s.regs
  mem : t.mem = s.mem
  choice : t.choiceState = s.choiceState
  cycles : t.cycleCount = s.cycleCount
  output : t.sailOutput = s.sailOutput
  tags : t.tags = s.tags

/-- A physical load and its external-abort check, as used by all branches of MemSingle. -/
def physicalReadWord (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor) :
    SailM (BitVec (n * 8)) := do
  let (status, bytes) ← PhysMemRead ad n acc none
  if IsFault__2 status then HandleExternalReadAbort status ad n acc
  pure (Sail.BitVec.castWidth bytes)

/-- One iteration of the non-atomic physical byte loop in MemSingle. -/
def physicalReadByte (acc : AccessDescriptor) {n : Nat} (i : Int)
    (a : AddressDescriptor × PhysMemRetStatus × BitVec (n * 8)) :
    SailM (ForInStep (AddressDescriptor × PhysMemRetStatus × BitVec (n * 8))) := do
  let (status, byte) ← PhysMemRead a.1 1 acc none
  let hi := Sail.Int.toNatChecked (8 * i + 7)
  let lo := Sail.Int.toNatChecked (8 * i)
  let value := Sail.BitVec.updateSubrange a.2.2 hi lo (Sail.BitVec.castWidth byte)
  if IsFault__2 status then HandleExternalReadAbort status a.1 1 acc
  let next :=
      { a.1 with paddress := { a.1.paddress with address := BitVec.addInt a.1.paddress.address 1 } }
  pure (.yield (next, status, value))

/-- The same physical descriptor, advanced to the high half of a pair. -/
def advancePhysical (ad : AddressDescriptor) (distance : Nat) : AddressDescriptor :=
  { ad with paddress := { ad.paddress with address := BitVec.addInt ad.paddress.address distance } }

/-- The non-atomic aligned pair reads low and high physical halves, with no second translation. -/
def physicalReadHalves (ad : AddressDescriptor) (half : Nat) (acc : AccessDescriptor) :
    SailM (BitVec ((half + half) * 8)) := do
  let low ← physicalReadWord ad half acc
  let high ← physicalReadWord (advancePhysical ad half) half acc
  pure (Sail.BitVec.castWidth (high ++ low))

/-- The physical address and data read after a successful translation. -/
def PhysicalReadPost {n : Nat} (s : State) (pa : Nat) (v : BitVec (n * 8)) (t : State) : Prop :=
  DataReadFrame s t ∧
    ∀ i < n, s.mem.get? (pa + i) = some (v.extractLsb' (8 * i) 8)

end IsaWitness.Std.Mem.Store
