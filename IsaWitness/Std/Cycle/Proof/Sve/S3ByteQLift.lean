/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQ
import all IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
import all IsaWitness.Std.Cycle.Proof.S3CensusDefectScope
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false

public section
/-- Every call `PartTakenQ` admits, `PartTakenQV3` admits. -/
theorem partTakenQ_toV3 {α : Type} {u : IsaWitness.Std.State} {c : Call α} (h : PartTakenQ u c) :
    PartTakenQV3 u c := by
  unfold PartTakenQV3
  split
  · exact Or.inl h
  · exact Or.inl h
  · exact h
/-- Every call `CensusQ` admits, `CensusQV3` admits. -/
theorem censusQ_toV3 {α : Type} {u : IsaWitness.Std.State} {c : Call α} (h : CensusQ u c) : CensusQV3 u c :=
  fun hN => partTakenQ_toV3 (h hN)

/-- A census at `CensusQ` is a census at `CensusQV3`: the V1 census carries over; only the forms making SVE byte
accesses need the V3 call condition. -/
theorem partTakenInventoryCensus2_toV3 {inv : InventoryWitnesses}
    (h : PartTakenInventoryCensus2 (fun {α} => @CensusQ α) inv) :
    PartTakenInventoryCensus2 (fun {α} => @CensusQV3 α) inv := by
  intro f w hw
  obtain ⟨hFp, hView, hRaise, hArgs, hLs⟩ := h f w hw
  refine ⟨hFp, hView, hRaise, ?_, hLs⟩
  intro real _ _ cs hcs fields
  exact Prog.CallArgs.monoQD (fun _ _ hc => censusQ_toV3 hc) (hArgs real cs hcs fields)

/-- At a `readP` call, `PartTakenQV3` is `PartTakenQ`. -/
theorem PartTakenQV3.toReadP {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {pair : Bool} (h : PartTakenQV3 u (Call.mem (Mem.Call.readP va n acc pair))) :
    PartTakenQ u (Call.mem (Mem.Call.readP va n acc pair)) := by
  unfold PartTakenQV3 at h; exact h

/-- At a `writeP` call, `PartTakenQV3` is `PartTakenQ`. -/
theorem PartTakenQV3.toWriteP {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {pair : Bool} {v : BitVec (n * 8)} (h : PartTakenQV3 u (Call.mem (Mem.Call.writeP va n acc pair v))) :
    PartTakenQ u (Call.mem (Mem.Call.writeP va n acc pair v)) := by
  unfold PartTakenQV3 at h; exact h

/-- At a `writePO` call, `PartTakenQV3` is `PartTakenQ`. -/
theorem PartTakenQV3.toWritePO {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {pair hi : Bool} {v : BitVec (n * 8)}
    (h : PartTakenQV3 u (Call.mem (Mem.Call.writePO va n acc pair hi v))) :
    PartTakenQ u (Call.mem (Mem.Call.writePO va n acc pair hi v)) := by
  unfold PartTakenQV3 at h; exact h

/-- `CreateAccDescSVE`'s load descriptor in any streaming mode meets the SVE byte read clause. -/
theorem sveByteReadQ_accSVEV2 (u : IsaWitness.Std.State) (nontemporal contiguous tagchecked : Bool)
    (D : AccessDescriptor) :
    SveByteReadQ u 1 (Mem.accSVEV2 .MemOp_LOAD nontemporal contiguous tagchecked D u.regs) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `CreateAccDescSVE`'s store descriptor in any streaming mode meets the SVE byte write clause. -/
theorem sveByteWriteQ_accSVEV2 (u : IsaWitness.Std.State) (nontemporal contiguous tagchecked : Bool)
    (D : AccessDescriptor) :
    SveByteWriteQ u 1 (Mem.accSVEV2 .MemOp_STORE nontemporal contiguous tagchecked D u.regs) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩

end
end IsaWitness.Std.Cycle.Proof
