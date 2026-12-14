/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open ArmFull.Register

namespace IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false

private theorem ite_bind' {m : Type → Type} [Monad m] {α β : Type} (c : Prop) [Decidable c]
    (x y : m α) (f : α → m β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

private theorem userStep_eq (real : Type) [SailReal real] :
    (__InstructionExecute (real := real) () : SailM Unit) = userBody := by
  simp only [__InstructionExecute, userBody, userPrefix, userFetchAddr, userMid, userEnd,
    bind_assoc, pure_bind, ite_bind']
  rfl

private theorem haltedAt_of_off' {s : State} (h : Debug.Off s) : haltedAt s.regs = false := by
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

private theorem undefined_bool_at_regs' {l : ChoiceLabel} {s t : State} {v : Bool}
    (h : (undefined_bool_at l () : SailM Bool) s = .ok v t) : t.regs = s.regs := by
  simp only [undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt, bind, EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure] at h
  injection h with _ h
  subst h
  rfl

/-- D903: closes `S3V2Top.Leaves.topLevel_eq` (v10 `S3Parts.topLevel_eq` + `CycleProof`). -/
theorem topLevel_eq [hE : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] :
    S3V2F.topLevel_eq := by
  intro real _ s hoff
  have hh := haltedAt_of_off' hoff
  have hS : (__TopLevel (real := real) () : SailM Unit) s =
      (do
        let req ← cycleDraws
        sailTryCatch (do
            let taken ← TakePendingInterrupts req
            if !taken then (do
              let w ← readReg Branchtypetaken
              if BEq.beq w BranchType.BranchType_RESET then (do
                CheckResetCatch ()
                writeReg Branchtypetaken BranchType.BranchType_UNKNOWN)
              else pure ()
              (userBody (real := real) : SailM Unit))
            else pure ())
          topHandler) s := by
    rw [← userStep_eq real]
    simp only [__TopLevel, cycleDraws, bind_assoc, pure_bind]
    show EStateM.bind _ _ s = EStateM.bind _ _ s
    unfold EStateM.bind
    rcases hd : (undefined_bool_at (.site 7639) () : SailM Bool) s with ⟨v, t⟩ | ⟨e, t⟩
    · have ht : t.regs = s.regs := undefined_bool_at_regs' hd
      simp only [bind, EStateM.bind, hE.halted_run, ht, hh, Bool.false_eq_true, ↓reduceIte]
      rfl
    · rfl
  rw [hS]
  refine congrFun (congrArg (bind cycleDraws) (funext fun req => ?_)) s
  unfold interruptCatch
  refine congrArg (fun m => sailTryCatch m topHandler) ?_
  refine congrArg (bind (TakePendingInterrupts req)) (funext fun taken => ?_)
  split
  · unfold resetCheck
    simp only [bind_assoc]
    refine congrArg (bind (readReg Register.Branchtypetaken)) (funext fun w => ?_)
    split <;> simp
  · rfl

end IsaWitness.Std.Cycle.Proof.S3V2Surge
