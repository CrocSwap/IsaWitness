/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.ReadErrorSimd
public import IsaWitness.Std.Cycle.Proof.ReadErrorGate
public import IsaWitness.Std.Cycle.Proof.ReadErrorQuantity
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

theorem readFrame_of_premise {r s : State} (h : ExecW r s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hp : MemReadPremise s va n acc) :
    ReadFrameP s va n acc := by
  rcases hp with
    ⟨c,sc,nh,width,data,ord,qty,mem,le,back⟩ |
    ⟨c,sc,lanes,nh,data,mem,_,width,mis,cross,back⟩ |
    ⟨c,sc,nh,data,ord,width,mem,le,whole,lanes,bytes⟩ |
    ⟨c,ex⟩ | ⟨rfl,c,simd⟩ | ⟨rfl,c,mid⟩ |
    ⟨c,sc,faults,nh,data,mem,width,cross⟩
  · have nf : (acc.acctype == .AccessType_IFETCH) = false := by
      rcases data.data with e | e <;> rw [e] <;> rfl
    refine memRead_quantity_data_normal_or_fault_regs_with_terminal sc nh width data ord qty mem le ?_
      (abort_projection_terminal h nf s rfl)
    intro alt hm pa a g p out
    obtain ⟨ram,bound,present⟩ := back alt hm pa a g p out
    exact ⟨ram,bound,fun i hi => Option.isSome_iff_exists.mp (present i hi)⟩
  · rcases readGate_frame h sc data mem (.inr width) with ok | guard
    · exact ok
    exact readCross_frame h sc lanes nh data mem width mis cross
      (fun t fr => by simpa only [mis,Bool.not_false,ite_true] using guard t fr) back
  · rcases readGate_frame h sc data mem width with ok | guard
    · exact ok
    by_cases qty : Mem.Store.inQuantity16 va n
    · exact readOrderedQuantity_frame h sc data nh mem width qty ord le guard (whole qty)
    · obtain ⟨nonByte,mis⟩ := orderedCross_width width qty
      exact readCross_frame h sc (lanes qty) nh data mem nonByte mis qty
        (fun t fr => by simpa only [mis,Bool.not_false,ite_true] using guard t fr) (bytes qty)
  · exact readExclusive_frame h ex
  · exact readSimd_frame h simd
  · exact readSimdMid_frame h mid
  · exact readStraddle_frame h sc faults nh data mem width cross

/-- The single read call covers all seven read-premise branches, including
ordered, exclusive, split SIMD, and first-byte faults across VA ranges. -/
theorem readErrorCalls {W : Footprint} {r : State} (hw : WriteFpOK W)
    (ha : r.regs.PSTATE.nRW = 0#1) (hb : DataMemoryBacked r) (mem : Mem.Store.MemPremises r)
    (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.read] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | read va n acc =>
      have q : PartTakenQ u (.mem (.read va n acc)) := hq.scope
      have hp := memReadPremise_of_readQ_any (va := va) hb mem hi.1 (readQ_of q)
      have h := (execInv_iff.1 (execInvW_iff.1 hi.1).1).1
      have res := (readFrame_of_premise h hp).result hw ha hi hp
      refine ⟨fun _ => res,fun _ => ?_⟩
      change RunOK2 (fun _ => True) (fun t => projRegs t = projRegs r) (TakenRegs r) (Mem_read va n acc u)
      cases eq : Mem_read va n acc u with
      | ok => trivial
      | error e t => rw [eq] at res; cases e <;> exact res
    | _ => simp [Call.kind,Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind,Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end
end IsaWitness.Std.Cycle.Proof
