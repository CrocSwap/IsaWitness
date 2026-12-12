/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQuantity
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteScope
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3GapStoreArgs
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false

public section
private theorem dataKind_notNV2 {acc : AccessDescriptor} (hTy : DataKind acc.acctype) :
    (acc.acctype == AccessType.AccessType_NV2) = false := by
  rcases hTy with h | h | h <;> rw [h] <;> rfl

private theorem dataKind_accessOf_fetch {acc : AccessDescriptor} (b : Bool) (hTy : DataKind acc.acctype) :
    (Translate.accessOf acc b).fetch = false := by
  unfold Translate.accessOf
  rcases hTy with h | h | h <;> rw [h] <;> rfl

private theorem byte_inQuantity (va : BitVec 64) : Mem.Store.inQuantity16 va 1 :=
  Mem.Store.inQuantity16_of_aligned (Or.inl rfl) (by rw [Mem.Store.isAligned, Nat.mod_one]; rfl)

/-- **The SVE byte read premise**: at a byte read the SVE clause admits, `MemReadPremiseV2` holds (its in-quantity
disjunct). -/
theorem memReadPremiseV2_of_sveByteReadQ {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : SveByteReadQ u n acc) :
    MemReadPremiseV2 u va n acc := by
  obtain ⟨c, hSc⟩ := sveByteReadQ_scope hB hI hQ va
  obtain ⟨rfl, hTy, hWr, hRd, hAt, hRcw, hEx, hOrd, -⟩ := hQ
  have hKind : DataKind acc.acctype := Or.inr (Or.inr hTy)
  have hIn := byte_inQuantity va
  refine Or.inr ⟨c, hSc, by rw [hTy]; rfl, Or.inl rfl, ⟨hKind, hWr, hRd, hEx, hAt, hRcw⟩, hOrd, hIn,
    memPremises_of_execInvW hB hI hM, bigEndian_false_of_execInvW hB hI _ (dataKind_notNV2 hKind),
    quantityBacked_of_execInvW hB hI hSc.cfg (dataKind_accessOf_fetch _ hKind) (Or.inl rfl) hIn⟩

/-- Under the invariant, an SVE byte load with the any-mode descriptor has its V2 read premise. -/
theorem memReadPremiseV2_accSVEV2 {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u) (va : BitVec 64)
    (nontemporal contiguous tagchecked : Bool) (D : AccessDescriptor) :
    MemReadPremiseV2 u va 1 (Mem.accSVEV2 .MemOp_LOAD nontemporal contiguous tagchecked D u.regs) :=
  memReadPremiseV2_of_sveByteReadQ hB hM hI (sveByteReadQ_accSVEV2 u nontemporal contiguous tagchecked D)

end
end IsaWitness.Std.Cycle.Proof
