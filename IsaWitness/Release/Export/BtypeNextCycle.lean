/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.BtypeNext.EndFrame
public import IsaWitness.Cycle.Export.S3V2Surge

/-!
# `Release.Export.BtypeNextCycle`: `BTypeNext = 0` after a normally completed cycle (D1960)

No premises. `userEnd` writes `BTypeNext := 0` and nothing after the write touches `BTypeNext`
(`BtypeNext.EndFrame`), and `userEnd` is the last action of `__InstructionExecute`. Hence:

* `userEnd_ok_btypeNext`: `userEnd u = .ok () t → BTypeNext t = 0`.
* `instructionExecute_ok_btypeNext`: `__InstructionExecute u = .ok () t → BTypeNext t = 0`. This
  covers every resume target (OSWitness `Resume` contains such a run).
* `normalEnd_btypeNext`: a top-level cycle that completed normally (`NormalEnd`: the draws, the
  interrupt poll returned `false`, then `resetCheck; userBody` returned) ends with `BTypeNext = 0`.
* `topLevel_cases`: under `Debug.Off`, a successful `__TopLevel` cycle is `NormalEnd`, or the poll
  took an interrupt that returned (`TopInterrupted`), or a raise was caught by `topHandler`
  (`TopCaught`). Only the first is claimed to end with `BTypeNext = 0`.
-/

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Release.BtypeNext
namespace IsaWitness.Release.Export.BtypeNextCycle
set_option autoImplicit false

private theorem ite_bind' {m : Type → Type} [Monad m] {α β : Type} (c : Prop) [Decidable c]
    (x y : m α) (f : α → m β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

private theorem bind_ok {α β : Type} {m : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (m >>= k) s = .ok b t) : ∃ a u, m s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind m k s = _ at h
  unfold EStateM.bind at h
  cases hm : m s with
  | ok a u => rw [hm] at h; exact ⟨a, u, rfl, h⟩
  | error e u => rw [hm] at h; cases h

/-- **`userEnd` returns only with `BTypeNext = 0`.** -/
theorem userEnd_ok_btypeNext {u t : State} (h : userEnd u = .ok () t) :
    Register.BTypeNext.get t.regs = 0#2 := by
  rw [userEnd_split3] at h
  obtain ⟨_, u1, -, h⟩ := bind_ok h
  obtain ⟨_, u2, hw, h⟩ := bind_ok h
  have hf := endPost_btn u2
  rw [h] at hf
  have hu2 : btnP u2 = 0#2 := by
    simp only [writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet] at hw
    injection hw with _ hw
    subst hw
    rfl
  exact hf.trans hu2

private theorem userStep_eq (real : Type) [SailReal real] :
    (__InstructionExecute (real := real) () : SailM Unit) = userBody := by
  simp only [__InstructionExecute, userBody, userPrefix, userFetchAddr, userMid, userEnd,
    bind_assoc, pure_bind, ite_bind']
  rfl

/-- `userBody` returns only with `BTypeNext = 0` (its last action is `userEnd`). -/
theorem userBody_ok_btypeNext {real : Type} [SailReal real] {u t : State}
    (h : (userBody (real := real) : SailM Unit) u = .ok () t) :
    Register.BTypeNext.get t.regs = 0#2 := by
  unfold userBody at h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  exact userEnd_ok_btypeNext h

/-- **Resume targets.** `__InstructionExecute` returns only with `BTypeNext = 0`. -/
theorem instructionExecute_ok_btypeNext {real : Type} [SailReal real] {u t : State}
    (h : (__InstructionExecute (real := real) () : SailM Unit) u = .ok () t) :
    Register.BTypeNext.get t.regs = 0#2 := by
  rw [userStep_eq] at h
  exact userBody_ok_btypeNext h

/-- The interrupt-caught block of a top-level cycle. -/
noncomputable def topBlock (real : Type) [SailReal real] (req : InterruptReq) : SailM Unit := do
  let taken ← TakePendingInterrupts req
  if !taken then (do resetCheck; (userBody (real := real) : SailM Unit)) else pure ()

/-- A top-level cycle from `s` to `t` that completed normally: the poll took no interrupt and the
instruction step returned. -/
def NormalEnd (real : Type) [SailReal real] (s t : State) : Prop :=
  ∃ (req : InterruptReq) (s0 u : State), cycleDraws s = .ok req s0 ∧
    TakePendingInterrupts req s0 = .ok false u ∧
    (do resetCheck; (userBody (real := real) : SailM Unit)) u = .ok () t

/-- The poll took an interrupt and returned (the instruction step did not run). -/
def TopInterrupted (s t : State) : Prop :=
  ∃ (req : InterruptReq) (s0 : State), cycleDraws s = .ok req s0 ∧
    TakePendingInterrupts req s0 = .ok true t

/-- A raise out of the poll or the instruction step was caught by `topHandler`. -/
def TopCaught (real : Type) [SailReal real] (s t : State) : Prop :=
  ∃ (req : InterruptReq) (s0 : State) (e : exception) (u : State), cycleDraws s = .ok req s0 ∧
    topBlock real req s0 = .error (.User e) u ∧ topHandler e u = .ok () t

/-- **Normal completion ends with `BTypeNext = 0`.** -/
theorem normalEnd_btypeNext {real : Type} [SailReal real] {s t : State}
    (h : NormalEnd real s t) : Register.BTypeNext.get t.regs = 0#2 := by
  obtain ⟨_, _, _, -, -, h⟩ := h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  exact userBody_ok_btypeNext h

/-- **The three ways a top-level cycle returns** (under `Debug.Off`). -/
theorem topLevel_cases [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    {real : Type} [SailReal real] {s t : State} (hoff : Debug.Off s)
    (h : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    NormalEnd real s t ∨ TopInterrupted s t ∨ TopCaught real s t := by
  rw [IsaWitness.Export.S3V2Surge.topLevel_eq real s hoff] at h
  obtain ⟨req, s0, hd, h⟩ := bind_ok h
  unfold interruptCatch sailTryCatch PreSail.sailTryCatch at h
  change EStateM.tryCatch (topBlock real req) _ s0 = .ok () t at h
  unfold EStateM.tryCatch at h
  cases hb : topBlock real req s0 with
  | ok _ u =>
    rw [hb] at h
    injection h with _ hu
    subst hu
    obtain ⟨taken, v, htpi, hk⟩ := bind_ok hb
    cases taken with
    | false => exact Or.inl ⟨req, s0, v, hd, htpi, hk⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] at hk
      injection hk with _ hv
      subst hv
      exact Or.inr (Or.inl ⟨req, s0, hd, htpi⟩)
  | error e u =>
    rw [hb] at h
    cases e with
    | User e => exact Or.inr (Or.inr ⟨req, s0, e, u, hd, hb, h⟩)
    | _ => simp only [EStateM.throw] at h; cases h

end IsaWitness.Release.Export.BtypeNextCycle
