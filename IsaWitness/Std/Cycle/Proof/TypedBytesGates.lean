module
public import IsaWitness.Std.Cycle.Proof.TypedBytesAccess
public import IsaWitness.Std.Arch.Memory.Internal.MemReadPair
public import IsaWitness.Std.Arch.Memory.Internal.MemSet2D
public import IsaWitness.Std.Arch.Memory.Internal.StoreCross
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
public import IsaWitness.Std.Cycle.Proof.TypedBytesBind
public import IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
public import IsaWitness.Std.Cycle.Proof.S3TypedSingle
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemQuantities
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge

import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1MemRel2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
public section
variable {W : Footprint} {sX : State} {acc : AccessDescriptor} {va : BitVec 64} {n : Nat}

theorem align_gate (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (hel : acc.el = EL0) (rel : Rel2.isReleaseAccType acc)
    (data : DataLoadAcc acc ∨ DataStoreAcc acc) (va : BitVec 64) (n : Nat) (al : Bool)
    (ord : (acc.acqsc || acc.acqpc || acc.relsc) = true → al = true)
    (s : State) (inv : ExecInvW W sX s) :
    Runs (if !al then AArch64_UnalignedAccessFaults acc va n else pure false) s
      (fun b t => b = false ∧ Frame s t) := by
  obtain ⟨c, scope⟩ := inScope_of_execInvW ram inv va acc hel rel.2.1 rel.1 rel.2.2
  have M := memPremises_of_execInvW ram inv mem
  cases al
  · have ho : (acc.acqsc || acc.acqpc || acc.relsc) = false := by
      cases h : (acc.acqsc || acc.acqpc || acc.relsc)
      · rfl
      · cases ord h
    rcases data with d | d
    · exact unalignedDataLoadFaults_run scope d M rfl ho
    · exact unalignedFaults_run scope (storeAcc_of_data d ho) M rfl
  · exact Runs.pure ⟨rfl, .refl _⟩

theorem endian_gate (ram : DataMemoryBacked sX) (rel : Rel2.isReleaseAccType acc)
    (s : State) (inv : ExecInvW W sX s) :
    Runs (BigEndian acc.acctype) s (fun b t => b = false ∧ Frame s t) := by
  have h : (acc.acctype == AccessType.AccessType_NV2) = false := by
    rcases rel.1 with h | h <;> rw [h] <;> rfl
  have e := LdstKit.BigEnd.bigEndian_run' _ h s (bigEndPre_of_execInvW inv)
  have le := bigEndian_false_of_execInvW ram inv _ h
  unfold Translate.runVal at le
  rw [e] at le
  exact ⟨_, _, e, Option.some.inj le, frame_bigEndState s⟩

theorem quantity_gate (va : BitVec 64) (n : Nat) (width : SizeOK n)
    (s : State) (_inv : ExecInvW W sX s) :
    Runs (do if (← HaveLSE2Ext ()) then AllInAlignedQuantity va n 16 else pure false) s
      (fun b t => (b = true → inQuantity16 va n) ∧ Frame s t) := by
  refine Runs.bind ⟨_, _, feature_run .FEAT_LSE2 s, ?_⟩
  cases featureAt s.regs .FEAT_LSE2
  · exact Runs.pure ⟨by simp, .refl _⟩
  · simp only [↓reduceIte, AllInAlignedQuantity]
    have h : ((n : Int) ≤b 16) = true := by rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
    refine Runs.bind (Runs.assert h (Runs.pure ?_))
    exact ⟨fun hq => hq, Frame.refl _⟩

theorem devpage_frame : FrameOk (ConstrainUnpredictable .Unpredictable_DEVPAGE2) := by
  intro t
  obtain ⟨_, h⟩ := devpage2_run t
  exact ⟨_, _, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end
end IsaWitness.Std.Leak.TypedMem
