/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.StraddleRead
public import IsaWitness.Cycle.Proof.S3V2.CallDispatch
public import IsaWitness.Cycle.Proof.User.RegisterProjection

@[expose] public noncomputable section

/-! # User Lane L5D (`M3`): `ReadPairErrorCalls` — lift `readP` pair to `ErrorCalls` (D1138) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Structure
set_option autoImplicit false
set_option linter.unusedSectionVars false

private theorem runOK2_taken_call_rp {Is Iw : State → Prop} {W : Footprint} {sX : State}
    {α : Type} {r : EStateM.Result (Sail.Error exception) State α}
    (h : RunOK2 Is Iw (ExcTakenDone W sX) r) : RunOK2 Is Iw (CallTaken W sX) r := by
  cases r with
  | ok a s => exact h
  | error e s =>
    cases e with
    | User eu =>
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      by_cases ht : IsExceptionTaken eu = true
      · simp only [ht, ↓reduceIte] at h2 ⊢
        exact Or.inl h2
      · simp only [ht] at h2 ⊢
        exact h2
    | _ => exact h

section ReadPair
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]

/-- Lift any `Call.mem (.readP va n acc pair)` over an arbitrary state `u` with `ExecInvW W sX u`
and `ReadPQ u n acc pair` directly through `StraddleRead.memReadPPremise_of_readPQ_any_pf` and
`CallSubDispatchers.memReadP` (zero new premises, zero fixtures). -/
theorem readP_runOK2 (hSub : S3V2CallDispatch.CallSubDispatchers)
    {W : Footprint} {sX u : State}
    (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair : Bool)
    (hQ : ReadPQ u n acc pair) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      ((Call.mem (.readP va n acc pair)).run u) :=
  hSub.memReadP hW ha64 hI (S3V2Surge.memReadPPremise_of_readPQ_any_pf hB hM hI hQ)

/-- Weakened `CallTaken W sX` form of `readP_runOK2`. -/
theorem readP_runOK2_callTaken (hSub : S3V2CallDispatch.CallSubDispatchers)
    {W : Footprint} {sX u : State}
    (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair : Bool)
    (hQ : ReadPQ u n acc pair) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      ((Call.mem (.readP va n acc pair)).run u) :=
  runOK2_taken_call_rp (readP_runOK2 hSub hW ha64 hB hM hI va n acc pair hQ)

/-- `ErrorCalls`-shaped theorem for `[.readP]` under `PartTakenTerm` over arbitrary states `u`
satisfying `ExecInvW W sX u` under existing S3V2 premises (`DataMemoryBacked`, `MemPremises`,
`PartTakenQ`, `CallSubDispatchers`). -/
theorem readPairErrorCalls (hSub : S3V2CallDispatch.CallSubDispatchers)
    {W : Footprint} {sX : State}
    (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) :
    ∀ {α : Type} (a : Call α) u, a.kind ∈ [CallKind.readP] →
      ExecInvW W sX u → PartTakenQ u a →
      (¬ PartTakenTerm a →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((a.run : SailM α) u)) ∧
      (PartTakenTerm a →
        RunOK2 (fun _ => True) (ExecW sX) (CallTaken W sX) ((a.run : SailM α) u)) := by
  intro α a u hk hI hQ
  cases a with
  | mem op =>
    cases op with
    | readP va n acc pair =>
      refine ⟨fun _ => ?_, fun hTerm => absurd hTerm (by simp [PartTakenTerm])⟩
      have hQ' : ReadPQ u n acc pair := ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.2⟩
      exact readP_runOK2_callTaken hSub hW ha64 hB hM hI va n acc pair hQ'
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

/-- Corollary of `readPairErrorCalls` over `ExecInvP W sX u`. -/
theorem readPairErrorCalls_execInvP (hSub : S3V2CallDispatch.CallSubDispatchers)
    {W : Footprint} {sX : State}
    (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) :
    ∀ {α : Type} (a : Call α) u, a.kind ∈ [CallKind.readP] →
      Faults.ExecInvP W sX u → PartTakenQ u a →
      (¬ PartTakenTerm a →
        RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((a.run : SailM α) u)) ∧
      (PartTakenTerm a →
        RunOK2 (fun _ => True) (ExecW sX) (CallTaken W sX) ((a.run : SailM α) u)) :=
  fun a u hk hi hQ => readPairErrorCalls hSub hW ha64 hB hM a u hk hi.1 hQ

/-- Continuation step for `readP`: given `readP_runOK2_callTaken` at `u` and a continuation `k`
preserving `RunOK2` from every post-read `ExecInvW W sX` state, the `.call` step preserves
`RunOK2` over arbitrary states `u`. -/
theorem readPair_continuation_runOK2 (hSub : S3V2CallDispatch.CallSubDispatchers)
    {W : Footprint} {sX u : State} {Post : State → Prop}
    (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair : Bool)
    (hQ : ReadPQ u n acc pair)
    (k : BitVec (n * 8) → Prog)
    (hk : ∀ v u', ExecInvW W sX u' →
      RunOK2 Post (ExecW sX) (CallTaken W sX) ((k v).run u')) :
    RunOK2 Post (ExecW sX) (CallTaken W sX)
      ((Prog.call (fun _ => Call.mem (.readP va n acc pair)) k).run u) := by
  have hStep := readP_runOK2_callTaken hSub hW ha64 hB hM hI va n acc pair hQ
  simp only [Prog.run, bind, EStateM.bind, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get]
  cases hrun : (Call.mem (.readP va n acc pair)).run u with
  | ok v u' =>
    rw [hrun] at hStep
    exact hk v u' hStep
  | error e u' =>
    rw [hrun] at hStep
    cases e <;> exact hStep

end ReadPair
end IsaWitness.Cycle.Proof.User.Structure
