/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.ReadSuccess
public import IsaWitness.Release.Export.UserReadExecDefs
public import IsaWitness.Release.Export.UserReadFlat
public import IsaWitness.ModelIface.Step.Export.UserReadSuccess

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false


open IsaWitness.Std.Cycle.Proof.S3V2Surge

theorem readExec
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [dc : IsaWitness.ModelIface.Step.S3DcKit.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {aligned pair : Bool} {v : BitVec (n * 8)} (a : Access va n acc false) (_ : WriteFpOK W)
    (_ : sX.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (inv : ExecInvW W sX s) (data : DataLoadAcc acc)
    (hp : pair = true → n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (hr : AArch64_MemSingle_read__1 va n acc aligned pair s = .ok v t) :
    ExecInvW W sX t ∧ t.tags = s.tags := by
  obtain ⟨c, scope⟩ := inScope_of_execInvW' ram inv va acc a.el0 a.release.2.1 a.release.1
    a.release.2.2
  have nf : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases data.data with h | h <;> rw [h] <;> rfl
  have backed := quantityBacked_of_execInvW' ram inv scope.cfg nf a.width hq
  have post := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.ReadSuccess.readPostOfSuccess scope a.width data hp hq (memPremises_of_execInvW' ram inv mem)
    ordered backed hr
  have ti := takenInv_readPost' inv.1.1.2.2.2.2.2
    ((inv.1.1.2.2.2.2.1 va).symm.trans scope.cfg) post
  obtain ⟨_, _, _, _, _, _, _, regs, _, _, _, _, _, tags⟩ := post
  exact ⟨dc.execInvW_same_regs regs ti inv, tags⟩

theorem ReadOpenV4.toReadOpenV3
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [dc : IsaWitness.ModelIface.Step.S3DcKit.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    (o : ReadOpenV4) : ReadOpenV3 :=
  ⟨o.toReadWalkOpen, o.toReadSingleOpen, ⟨readExec⟩, o.toReadLegacyMapOpen⟩

end IsaWitness.Std.Leak.TypedMem
