/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.ReadFrameEC
public import IsaWitness.Std.Cycle.Proof.DataAbortEC
public import IsaWitness.Std.Cycle.Proof.ReadECSimd
public import IsaWitness.Std.Cycle.Proof.ReadECGate
public import IsaWitness.Std.Cycle.Proof.ReadECQuantity
public import IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs
public import IsaWitness.Std.Cycle.Proof.S3GapReadArgsClose
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 2200000
public section

theorem readEC_of_premise {r s : State} (h : ExecW r s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hp : MemReadPremise s va n acc) :
    ReadFrameEC s va n acc := by
  rcases hp with
    ⟨c,sc,nh,width,data,ord,qty,mem,le,back⟩ |
    ⟨c,sc,lanes,nh,data,mem,_,width,mis,cross,back⟩ |
    ⟨c,sc,nh,data,ord,width,mem,le,whole,lanes,bytes⟩ |
    ⟨c,ex⟩ | ⟨rfl,c,simd⟩ | ⟨rfl,c,mid⟩ |
    ⟨c,sc,faults,nh,data,mem,width,cross⟩
  · have nf : (acc.acctype == .AccessType_IFETCH) = false := by
      rcases data.data with e | e <;> rw [e] <;> rfl
    refine memRead_quantity_data_normal_or_fault_regs_with_terminal sc nh width data ord qty mem le ?_
      (abort_ec_terminal h nf s rfl)
    intro alt hm pa a g p out
    obtain ⟨ram,bound,present⟩ := back alt hm pa a g p out
    exact ⟨ram,bound,fun i hi => Option.isSome_iff_exists.mp (present i hi)⟩
  · rcases readGate_ec h sc data mem (.inr width) with ok | guard
    · exact ok
    exact readCross_ec h sc lanes nh data mem width mis cross
      (fun t fr => by simpa only [mis,Bool.not_false,ite_true] using guard t fr) back
  · rcases readGate_ec h sc data mem width with ok | guard
    · exact ok
    by_cases qty : Mem.Store.inQuantity16 va n
    · exact readOrderedQuantity_ec h sc data nh mem width qty ord le guard (whole qty)
    · obtain ⟨nonByte,mis⟩ := orderedCross_width width qty
      exact readCross_ec h sc (lanes qty) nh data mem nonByte mis qty
        (fun t fr => by simpa only [mis,Bool.not_false,ite_true] using guard t fr) (bytes qty)
  · exact readExclusive_ec h ex
  · exact readSimd_ec h simd
  · exact readSimdMid_ec h mid
  · exact readStraddle_ec h sc faults nh data mem width cross

/-- Every actual read error under the seven-way read premise is a lower-level data abort. -/
theorem structureAbortEC {r s t : State} (h : ExecW r s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hp : MemReadPremise s va n acc)
    {e : Sail.Error exception} (err : Mem_read va n acc s = .error e t) :
    e = .User (.Error_ExceptionTaken ()) ∧ ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 := by
  rcases readEC_of_premise h hp with ⟨_, _, ok, _⟩ | ⟨_, bad, ec⟩
  · cases err.symm.trans ok
  · cases err.symm.trans bad
    exact ⟨rfl, ec⟩

end
end IsaWitness.Std.Cycle.Proof
