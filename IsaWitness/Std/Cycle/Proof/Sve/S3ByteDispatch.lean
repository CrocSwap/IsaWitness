/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3CallWriteV2
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

private def withoutRead (Q : ∀ {α : Type}, State → Call α → Prop) :
    ∀ {α : Type}, State → Call α → Prop
  | _, _, .mem (.read ..) => False
  | _, u, c => Q u c

/-- Dispatch ordinary reads using the supplied execution proof.
The original dispatcher applies unchanged at every other call. -/
public theorem call_runOK2_of_gaps_bytes {Q : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    {calls : List CallKind} {α : Type} (c : Call α) (hk : c.kind ∈ calls) (hI : ExecInvW W sX u) (hQ : Q u c)
    (hNT : ¬ PartTakenTerm c)
    (excArgs : ∀ (e : Exc), Q u (.exc e) → ExcCallPremise u e ∨ EL3TrapCallR u e)
    (el3Traps : ∀ (e : Exc), EL3TrapCallR u e →
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u))
    (memReadArgs :
      (∀ va n acc, Q u (.mem (.read va n acc)) → RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_read va n acc u)) ∧
      (∀ va n acc pair, Q u (.mem (.readP va n acc pair)) → MemReadPPremise u va n acc pair))
    (memStoreArgs :
      (∀ va n acc v, Q u (.mem (.write va n acc v)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (Mem_set va n acc v u)) ∧
      (∀ va n acc pair v, Q u (.mem (.writeP va n acc pair v)) → MemWritePPremise u va n acc pair v) ∧
      (∀ va n acc pair hi v, Q u (.mem (.writePO va n acc pair hi v)) → MemWritePOPremise u va n acc pair hi v))
    (memAtomicArgs : ∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
      Q u (.mem (.atomic va cmp op acc)) → MemAtomicPremise u va cmp op acc)
    (memExclusiveArgs : ∀ (va : BitVec 64) (size : Int),
      (CallKind.setExclusive ∈ calls → Q u (.mem (.setExclusive va size)) → MemSetExclusivePremise W u va size) ∧
      (Q u (.mem (.exclusivePass va size)) → MemExclusivePassPremise u va size))
    (memGcsGuard :
      (∀ v, Q u (.mem (.gcsPush v)) → gcsPushAt u.regs = true) ∧
      (∀ v kind, Q u (.mem (.gcsPop v kind)) → gcsPushAt u.regs = true))
    (memOpenKinds :
      (∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
        Q u (.mem (.atomicRCW va cmp op acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.atomicRCW va cmp op acc)).run u)) ∧
      (∀ va acc, Q u (.mem (.tagRead va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagRead va acc)).run u)) ∧
      (∀ va acc tag, Q u (.mem (.tagWrite va acc tag)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagWrite va acc tag)).run u)) ∧
      (∀ va acc, CallKind.load64B ∈ calls → Q u (.mem (.load64B va acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.load64B va acc)).run u)) ∧
      (∀ va v acc, CallKind.store64B ∈ calls → Q u (.mem (.store64B va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64B va v acc)).run u)) ∧
      (∀ va v acc, CallKind.store64BRet ∈ calls → Q u (.mem (.store64BRet va v acc)) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64BRet va v acc)).run u)))
    (timedWaitCalls : ∀ (tw : TimedWait), CallKind.timedWait ∈ calls → Q u (.userSys (.timedWait tw)) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.timedWait tw)).run u))
    (sysCalls : ∀ (op : SysOp), ¬ PartTakenTerm (Call.sys op) → Q u (.sys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u))
    (userSysOtherCalls : ∀ (op : UserSysOp), (∀ tw, op ≠ .timedWait tw) → ¬ PartTakenTerm (Call.userSys op) →
      Q u (.userSys op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.userSys op).run u))
    (debugCalls : ∀ (op : DebugOp), Q u (.debug op) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.debug op).run u))
    (failDsbTransaction : Q u .failDsbTransaction →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (Call.failDsbTransaction.run u))
    (otherCalls :
      (∀ op, CallKind.profile ∈ calls → Q u (.profile op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.profile op).run u)) ∧
      (∀ op, CallKind.pac ∈ calls → Q u (.pac op) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.pac op).run u)) ∧
      (∀ {β : Type} (q : RegQuery β), Q u (.query q) → LdstKit.BigEnd.bigEndPre u.regs → q.pre u.regs) ∧
      (∀ d, Q u (.defect d) →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.defect d).run u))) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((c.run : SailM α) u) := by
  by_cases rest : withoutRead @Q u c
  · exact call_runOK2_of_gaps_writeV2 (Q := withoutRead @Q) hW hWd ha64 hB c hk hI rest hNT
      excArgs el3Traps ⟨fun _ _ _ impossible => False.elim impossible, memReadArgs.2⟩ memStoreArgs
      memAtomicArgs memExclusiveArgs memGcsGuard memOpenKinds timedWaitCalls sysCalls userSysOtherCalls
      debugCalls failDsbTransaction otherCalls
  cases c with
  | mem op =>
    cases op with
    | read va n acc =>
      exact runOK2_weaken_taken (fun _ => callTaken_of_done) (memReadArgs.1 va n acc hQ)
    | _ => exact (rest hQ).elim
  | _ => exact (rest hQ).elim

end IsaWitness.Std.Cycle.Proof
