/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! The actual A64 decode-execute retry bridge when a decoder raises `Error_See`, plus the
`CycleInv`/`StepReady` entry bridge into `AtEL0`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

theorem atEL0_of_stepReady {s : State} (ready : StepReady s) : AtEL0 s :=
  ⟨ready.user.el0, ready.btt⟩

theorem atEL0_of_cycleInv {P I E : State → Prop} (h : CycleInv P I E) {s : State} (entry : I s) :
    AtEL0 s :=
  atEL0_of_stepReady (cycleInv_stepReady h entry)

theorem executeA64_whenNotHalted {real : Type} [SailReal real]
    (word : BitVec 32) (s : State) (running : haltedAt s.regs = false) :
    (ExecuteA64 (real := real) word : SailM Unit) s =
      (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) word : SailM Unit) s := by
  rw [ExecuteA64]
  simp only [bind, EStateM.bind, halted_run, running, Bool.false_eq_true, ↓reduceIte,
    PreSail.readReg_apply]
  rfl

theorem decodeExecute_result_of_retry {real : Type} [SailReal real]
    (word : BitVec 32) (s : State) (off : Debug.Off s)
    (first : ResultOK ((__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) word : SailM Unit) s))
    (retry : ∀ error t,
      (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) word : SailM Unit) s =
        .error (.User error) t → IsSEE error = true →
      haltedAt t.regs = false ∧
        ResultOK ((__DecodeA64 (real := real) (BitVec.toNat t.regs._PC) word : SailM Unit) t)) :
    ResultOK ((__DecodeExecute (real := real) .__A64 word : SailM Unit) s) := by
  rw [decodeExecuteA64 real word s (haltedAt_of_off off)]
  unfold decodeRun
  let runFirst : SailM Unit := do
    let pc ← readReg Register._PC
    __DecodeA64 (real := real) (BitVec.toNat pc) word
  let handler : exception → SailM Unit := fun e =>
    if IsSEE e then ExecuteA64 (real := real) word else sailThrow e
  change ResultOK (sailTryCatch runFirst handler s)
  have routed : runFirst s =
      (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) word : SailM Unit) s := rfl
  rw [← routed] at first retry
  cases outcome : runFirst s with
  | ok a t =>
    have core : runFirst s = (pure a : SailM Unit) t := outcome
    rw [tryCatchAtResult handler core]
    rw [outcome] at first
    exact first
  | error e t =>
    cases e with
    | User e =>
      have core : runFirst s = (sailThrow e : SailM Unit) t := outcome
      rw [tryCatchAtResult handler core]
      change ResultOK (handler e t)
      cases see : IsSEE e with
      | false =>
        rw [outcome] at first
        simp only [handler, see, Bool.false_eq_true, ↓reduceIte]
        exact first
      | true =>
        obtain ⟨running, kept⟩ := retry e t outcome see
        simpa only [handler, see, Bool.true_eq, ↓reduceIte,
                    executeA64_whenNotHalted word t running] using kept
    | _ =>
      have core : runFirst s = (EStateM.throw _ : SailM Unit) t := outcome
      rw [tryCatchAtResult handler core]
      rw [outcome] at first
      exact first

end IsaWitness.Std.UserView.Decode
end
