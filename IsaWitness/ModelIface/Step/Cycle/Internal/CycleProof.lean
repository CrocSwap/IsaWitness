/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleStmt
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! # Cycle factoring: the sequencing equations (proofs, scratch) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std
open ArmFull.Register
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt

theorem ite_bind' {m : Type → Type} [Monad m] {α β : Type} (c : Prop) [Decidable c] (x y : m α)
    (f : α → m β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

theorem userStep : UserStep := by
  intro real _
  simp only [__InstructionExecute, userPrefix, userFetchAddr, userMid, userEnd, bind_assoc,
             pure_bind, ite_bind']
  rfl

theorem decodeExecuteA64 : DecodeExecuteA64 := by
  intro real _ w s hh
  simp only [__DecodeExecute, __TryDecodeExecute, decodeRun, ArmFull.sailTryCatch,
             PreSail.sailTryCatch,
    EStateM.tryCatch, ExecuteA64, bind, EStateM.bind, halted_run, hh, Bool.false_eq_true,
        ↓reduceIte]

/-- `Debug.Off` makes `Halted ()` false: its `noHalt.edscr` answers `EDSCR_read` with `STATUS` 1 or
    2. -/
theorem haltedAt_of_off {s : State} (h : Debug.Off s) : haltedAt s.regs = false := by
  obtain ⟨w, hw, -, -, hst⟩ := h.noHalt.edscr
  obtain ⟨t, hrun, -⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  simp only [EDSCR_read, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply] at hrun
  injection hrun with hw' _
  subst hw'
  have e1 : _EDSCR.get s.regs = s.regs.bank_BitVec_32 Bank_BitVec_32._EDSCR := rfl
  have e2 : MDCCSR_EL0.get s.regs = s.regs.bank_BitVec_64 Bank_BitVec_64.MDCCSR_EL0 := rfl
  rw [e1, e2] at hst
  unfold haltedAt
  rw [e1, e2]
  rcases hst with hst | hst <;> simp [hst]

/-- A Boolean draw changes no register. -/
theorem undefined_bool_at_regs {l : ChoiceLabel} {s t : State} {v : Bool}
    (h : (undefined_bool_at l () : SailM Bool) s = .ok v t) : t.regs = s.regs := by
  simp only [undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt, bind, EStateM.bind,
             get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure] at h
  injection h with _ h
  subst h
  rfl

theorem cycleSplit : CycleSplit := by
  intro real _ s hoff
  have hh := haltedAt_of_off hoff
  simp only [__TopLevel, cycleDraws, topHandler, bind_assoc, pure_bind]
  show EStateM.bind _ _ s = EStateM.bind _ _ s
  unfold EStateM.bind
  rcases hd : (undefined_bool_at (.site 7639) () : SailM Bool) s with ⟨v, t⟩ | ⟨e, t⟩
  · have ht : t.regs = s.regs := undefined_bool_at_regs hd
    simp only [bind, EStateM.bind, halted_run, ht, hh, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rfl

end IsaWitness.Std.UserView

