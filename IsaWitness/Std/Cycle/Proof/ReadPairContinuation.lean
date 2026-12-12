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
public import IsaWitness.Std.Cycle.Proof.ReadErrorCalls
public import IsaWitness.Std.Cycle.Proof.ReadPairGate
public import IsaWitness.Std.Cycle.Proof.ReadPairSimd
public import IsaWitness.Std.Cycle.Proof.ReadPairAligned
public import IsaWitness.Std.Cycle.Proof.ReadPairQuantity
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3ReadPOrdered
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3GapCtx
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3WaitHintBase
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 2200000
public section

theorem readPair_frame {r s : State} (h : ExecW r s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (psz : n = 8 ∨ n = 16)
    (hp : MemReadPPremise s va n acc true) :
    ((∃ v t, Mem_read__1 va n acc true s = .ok v t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_read__1 va n acc true s = .error (.User (.Error_ExceptionTaken ())) t ∧
        CycleEpilogueReady t ∧ projRegs t = projRegs s) := by
  rcases hp with
    ⟨c,sc,nh,width,_,data,ord,qty,mem,le,back⟩ |
    ⟨c,sc,lanes,nh,data,mem,_,width,mis,cross,back⟩ |
    ⟨rfl,c,simd⟩ | ⟨_,c,halves⟩ |
    ⟨c,sc,faults,nh,data,mem,_,width,mis,cross⟩ |
    ⟨impossible,_⟩ |
    ⟨_,c,sc,nh,data,ord,width,mem,le,mis,whole,lanes,bytes⟩ |
    ⟨_,c,sc,faults,nh,data,mem,_,width,mis,cross⟩
  · have nf : (acc.acctype == .AccessType_IFETCH) = false := by
      rcases data.data with e | e <;> rw [e] <;> rfl
    refine readPair_inner (post := fun _ t => t.regs = s.regs) width
      (pairQuantity_terminal sc data nh ord mem psz qty le ?_ (abort_projection_terminal h nf s rfl))
      (fun _ _ eq => eq)
    intro alt hm pa a g p out
    obtain ⟨ram,bound,present⟩ := back alt hm pa a g p out
    exact ⟨ram,bound,fun i hi => Option.isSome_iff_exists.mp (present i hi)⟩
  · rcases readPair_gate h sc data mem (.inr width) with ok | guard
    · exact ok
    simp only [ite_true] at mis
    exact readPair_cross h sc lanes nh data mem width mis cross
      (fun t fr => by simpa only [mis,Bool.not_false,ite_true] using guard t fr) back
  · exact readPairSimd_frame h simd
  · exact pairAligned_frame h halves
  · exact readPair_straddle h sc faults nh data mem (.inr width) mis cross
  · cases impossible
  · rcases readPair_gate h sc data mem width with ok | guard
    · exact ok
    by_cases qty : Mem.Store.inQuantity16 va n
    · exact readPair_orderedQuantity h sc data nh mem width qty psz ord le guard (whole qty)
    · have nonByte := (orderedCross_width width qty).1
      have m : IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = false := mis qty
      exact readPair_cross h sc (lanes qty) nh data mem nonByte m qty
        (fun t fr => by simpa only [m,Bool.not_false,ite_true] using guard t fr) (bytes qty)
  · exact readPair_straddle h sc faults nh data mem width mis cross

theorem readPair_result {W : Footprint} {r s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {pair : Bool} (hw : WriteFpOK W)
    (ha : r.regs.PSTATE.nRW = 0#1) (hb : DataMemoryBacked r) (mem : Mem.Store.MemPremises r)
    (hi : ExecInvP W r s) (q : PartTakenQ s (.mem (.readP va n acc pair))) :
    RunOK2 (ExecInvP W r) (fun t => projRegs t = projRegs r) (TakenRegs r) (Mem_read__1 va n acc pair s) := by
  have h := (execInv_iff.1 (execInvW_iff.1 hi.1).1).1
  have args := readPQ_of q
  cases pair
  · rw [memRead1_false_eq va acc args.1]
    have pre := memReadPremise_of_readQ_any (va := va) hb mem hi.1
      (readQ_of_readPQ args args.2.2.1.plain.1)
    exact (readFrame_of_premise h pre).result hw ha hi pre
  have hp := memReadPPremise_of_readPQ_any (va := va) hb mem hi.1 args
  have frame := readPair_frame h (args.2.1 rfl) hp
  rcases frame with ⟨v,t,ok,same⟩ | ⟨t,err,ep,proj⟩
  · have inv := memReadP_runOK2_of_premise hw ha hi.1 hp
    rw [ok] at inv ⊢
    exact (runOK2_ok _ _).2 ⟨(runOK2_ok _ _).1 inv, by rw [same]; exact hi.2⟩
  · rw [err]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
      by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP hi)⟩⟩

theorem readPairErrorCalls {W : Footprint} {r : State} (hw : WriteFpOK W)
    (ha : r.regs.PSTATE.nRW = 0#1) (hb : DataMemoryBacked r) (mem : Mem.Store.MemPremises r)
    (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.readP] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | readP va n acc pair =>
      have q : PartTakenQ u (.mem (.readP va n acc pair)) := hq.scope
      have res := readPair_result hw ha hb mem hi q
      exact ⟨fun _ => res, fun _ => runOK2_is_mono (fun _ _ => trivial) res⟩
    | _ => simp [Call.kind,Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind,Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem loadErrorCalls_of_gapCtx {W : Footprint} {r : State} (hw : WriteFpOK W)
    (ctx : GapCtx W r) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls W [.read, .readP] r @term := by
  obtain ⟨_, _, _, _, _, _, _, H, reach⟩ := ctx.reach
  obtain ⟨_, back, a64, _⟩ := reachExec_execInv H reach
  have mem := memPremises_reachExec H reach H.memCfg
  intro α a u hk hi hq
  exact ErrorCalls.append (ks := [.read]) (ls := [.readP])
    (readErrorCalls hw a64 back mem @term) (readPairErrorCalls hw a64 back mem @term) a u hk hi hq

end
end IsaWitness.Std.Cycle.Proof
