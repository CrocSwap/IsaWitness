/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserReadState
public import IsaWitness.Cycle.Export.UserReadGateFacts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MemReadPair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

open IsaWitness.Std.Cycle.Proof.S3V2Surge
variable {W : Footprint} {sX : State} {acc : AccessDescriptor}

theorem readAlign
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [mr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadPair.Facts]
    [su : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (hel : acc.el = EL0) (rel : Rel2.isReleaseAccType acc)
    (data : DataLoadAcc acc ∨ ArchExport.Mem.Store.DataStoreAcc acc)
    (va : BitVec 64) (n : Nat) (al : Bool)
    (ord : (acc.acqsc || acc.acqpc || acc.relsc) = true → al = true)
    (s : State) (inv : ExecInvW W sX s) :
    Runs (if !al then AArch64_UnalignedAccessFaults acc va n else pure false) s
      (fun b t => b = false ∧ Frame s t) := by
  obtain ⟨c, scope⟩ := inScope_of_execInvW' ram inv va acc hel rel.2.1 rel.1 rel.2.2
  have M := memPremises_of_execInvW' ram inv mem
  cases al
  · have ho : (acc.acqsc || acc.acqpc || acc.relsc) = false := by
      cases h : (acc.acqsc || acc.acqpc || acc.relsc)
      · rfl
      · cases ord h
    rcases data with d | d
    · exact mr.unalignedDataLoadFaults_run scope d M rfl ho
    · simp only [Bool.or_eq_false_iff] at ho
      exact su.unalignedFaults_run scope
        ⟨d.data, d.write, d.read, d.plain.1, d.plain.2.1, ho.1.1, ho.1.2, ho.2, d.plain.2.2⟩ M rfl
  · exact ⟨false, s, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem readEndian
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [be : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    (ram : DataMemoryBacked sX) (rel : Rel2.isReleaseAccType acc)
    (s : State) (inv : ExecInvW W sX s) :
    Runs (BigEndian acc.acctype) s (fun b t => b = false ∧ Frame s t) := by
  have h : (acc.acctype == AccessType.AccessType_NV2) = false := by
    rcases rel.1 with h | h <;> rw [h] <;> rfl
  have u := inv.1.1.1.1.user
  have e := be.bigEndian_run' _ h s ⟨u.el0, u.aarch64, u.noAArch32Above, u.aa64el0⟩
  have le := bigEndian_false_of_execInvW' ram inv _ h
  unfold Translate.runVal at le
  rw [e] at le
  exact ⟨_, _, e, Option.some.inj le, sp.frame_bigEndState s⟩

end IsaWitness.Std.Leak.TypedMem
