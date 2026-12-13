/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBttAssembly
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! The result contract for a decode entering at EL0 and the A64 routing equation used to carry it
from a model decoder to the actual decode-execute call. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- The user exception level and non-reset branch state. -/
def AtEL0 (s : State) : Prop :=
  s.regs.PSTATE.EL = 0#2 ∧ BttNotReset s.regs

/-- A decode may change exception level only on Sail's exception-taken unwind. -/
def ResultOK {α : Type} (r : EStateM.Result (Sail.Error exception) State α) : Prop :=
  match r with
  | .ok _ t => AtEL0 t
  | .error e t =>
      (t.regs.PSTATE.EL = 0#2 ∨ e = .User (.Error_ExceptionTaken ())) ∧ BttNotReset t.regs

def KeepsEL0 {α : Type} (m : SailM α) : Prop :=
  ∀ s, AtEL0 s → ResultOK (m s)

theorem preservesPure {α : Type} (a : α) : KeepsEL0 (pure a) := by
  intro s hs
  exact hs

theorem preservesBindAt {α β : Type} {x : SailM α} {k : α → SailM β} {s : State}
    (first : ResultOK (x s))
    (rest : ∀ a t, x s = .ok a t → AtEL0 t → ResultOK (k a t)) :
    ResultOK ((x >>= k) s) := by
  change ResultOK (EStateM.bind x k s)
  cases h : x s with
  | ok a t =>
    rw [h] at first
    simpa only [EStateM.bind, h] using rest a t h first
  | error e t =>
    simpa only [EStateM.bind, h, ResultOK] using first

theorem preservesBind {α β : Type} {x : SailM α} {k : α → SailM β}
    (hx : KeepsEL0 x) (hk : ∀ v, KeepsEL0 (k v)) : KeepsEL0 (x >>= k) := by
  intro s hs
  exact preservesBindAt (hx s hs) fun v t _ ht => hk v t ht

theorem resultKeepsBtt {α : Type} {m : SailM α} {s : State}
    (h : ResultOK (m s)) : KeepsBtt m s := by
  intro _
  cases outcome : m s with
  | ok _ _ =>
    rw [outcome] at h
    simpa only [outcome, IsaWitness.Std.Kit.Core.ObservationFrame.stateOf] using h.2
  | error _ _ =>
    rw [outcome] at h
    simpa only [outcome, IsaWitness.Std.Kit.Core.ObservationFrame.stateOf] using h.2

theorem preservesThrow {α : Type} (e : exception) : KeepsEL0 (sailThrow e : SailM α) := by
  intro s hs
  exact ⟨Or.inl hs.1, hs.2⟩

theorem preservesRead {α : Type} (r : RegisterRef Regs α) :
    KeepsEL0 (readReg r : SailM α) := by
  intro s hs
  exact hs

theorem preservesWrite {α : Type} (r : RegisterRef Regs α) (v : α)
    (hel : ∀ before, (r.set v before).PSTATE.EL = before.PSTATE.EL)
    (hbtt : ∀ before, (r.set v before).Branchtypetaken = before.Branchtypetaken) :
    KeepsEL0 (writeReg r v : SailM PUnit) := by
  intro s hs
  change (r.set v s.regs).PSTATE.EL = 0#2 ∧
    (r.set v s.regs).Branchtypetaken ≠ BranchType.BranchType_RESET
  rw [hel s.regs, hbtt s.regs]
  exact hs

theorem preservesHint (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) :
    KeepsEL0 (Hint_Branch b : SailM Unit) := by
  intro s hs
  exact ⟨hs.1, hb⟩

theorem tryCatchAtResult {α : Type} {x y : SailM α} {s t : State}
    (handler : exception → SailM α) (h : x s = y t) :
    sailTryCatch x handler s = sailTryCatch y handler t := by
  simp only [ArmFull.sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, h]

/-- No outcome asks the outer decoder to retry another decoder branch. -/
def NoSee {α : Type} : EStateM.Result (Sail.Error exception) State α → Prop
  | .error (.User e) _ => IsSEE e = false
  | _ => True

private theorem catchNoSee {α : Type} {x : SailM α} {s : State}
    (retry : SailM α) (safe : NoSee (x s)) :
    sailTryCatch x (fun e => if IsSEE e then retry else sailThrow e) s = x s := by
  let handler := fun e => if IsSEE e then retry else sailThrow e
  change sailTryCatch x handler s = x s
  cases outcome : x s with
  | ok a t =>
    have atResult : x s = (pure a : SailM α) t := outcome
    rw [tryCatchAtResult handler atResult]
    rfl
  | error e t =>
    cases e with
    | User e =>
      have atResult : x s = (sailThrow e : SailM α) t := outcome
      rw [tryCatchAtResult handler atResult]
      change handler e t = _
      rw [outcome] at safe
      have notSee : IsSEE e = false := safe
      simp only [handler, notSee, Bool.false_eq_true, ↓reduceIte]
      rfl
    | _ =>
      have atResult : x s = (EStateM.throw _ : SailM α) t := outcome
      rw [tryCatchAtResult handler atResult]
      rfl

/-- The outer A64 decoder preserves the exact routed result when the decoded form cannot request a
    SEE retry. -/
theorem decodeExecute_eq_of_noSee {real : Type} [SailReal real] (word : BitVec 32) (s : State)
    (off : Debug.Off s)
    (noSee : NoSee ((__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) word : SailM Unit) s)) :
    (__DecodeExecute (real := real) .__A64 word : SailM Unit) s =
      (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) word : SailM Unit) s := by
  rw [decodeExecuteA64 real word s (haltedAt_of_off off)]
  unfold decodeRun
  let readThenDecode : SailM Unit := do
    let pc ← readReg Register._PC
    __DecodeA64 (real := real) (BitVec.toNat pc) word
  change sailTryCatch readThenDecode _ s = _
  have outcome : readThenDecode s =
      (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) word : SailM Unit) s := rfl
  have safe : NoSee (readThenDecode s) := outcome.symm ▸ noSee
  rw [catchNoSee (ExecuteA64 (real := real) word) safe]
  exact outcome

theorem decodeExecute_result_of_routed {real : Type} [SailReal real]
    (word : BitVec 32) (s : State) (off : Debug.Off s)
    (noSee : NoSee ((__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) word : SailM Unit) s))
    (kept : ResultOK ((__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) word : SailM Unit) s)) :
    ResultOK ((__DecodeExecute (real := real) .__A64 word : SailM Unit) s) := by
  rw [decodeExecute_eq_of_noSee word s off noSee]
  exact kept

end IsaWitness.Std.UserView.Decode
end
