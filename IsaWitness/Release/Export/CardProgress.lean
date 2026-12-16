/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.ProgramRunUser
public import IsaWitness.ModelIface.Arch.Export.QuietPoll
/-!
# IsaWitness.Release.Export.CardProgress

D2 (progress) statement for a card: at each card pc, under the card's Ready/Site predicate and a
quiet interrupt draw, a user cycle exists. `ProgressAt` is the card's `StepProgG` with
`Q := QuietReq ∘ seeReset`.

`QuietReq` and `QuietKept` are named OPEN environment hypotheses (boss, D2), not model or chip
premises: the interrupt draw is the environment's. The other branch (`¬QuietReq`: the cycle takes
an IRQ/FIQ/SError entry above EL0) is the join's (M1b'), as a kernel event after which the thread
terminates, blocks, or resumes with the view kept. That coverage is pending sve-v's J5'/J6 and
reviewer-2's confirmation; the EL3-routed (firmware) case is on Doug's list.

D2b (`quiet_takePending`): a quiet draw's `TakePendingInterrupts` returns `false` without effect.
-/

@[expose] public section
set_option autoImplicit false

namespace IsaWitness.Release.Export.CardProgress
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model

/-- The cycle's interrupt draw requests nothing: every request `cycleDraws` can return from `s`
clears all six take flags (physical and virtual SError, IRQ, FIQ). OPEN environment hypothesis. -/
def QuietReq (s : State) : Prop :=
  ∀ req s0, cycleDraws s = .ok req s0 →
    req.take_SE = false ∧ req.take_vSE = false ∧ req.take_IRQ = false ∧
      req.take_vIRQ = false ∧ req.take_FIQ = false ∧ req.take_vFIQ = false

/-- The quiet draw is kept from each user cycle's start to the next. OPEN environment hypothesis
(the next cycle's draw is the environment's). -/
def QuietKept (real : Type) [SailReal real] (inv : InventoryWitnesses) : Prop :=
  OracleKeptG (UserCycle real inv) (fun s => QuietReq (seeReset s))

/-- **D2 (progress).** At each pc of the region, under the card's Ready/Site predicate `R pc s`
and a quiet draw, a user cycle exists. -/
def ProgressAt (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (R : BitVec 64 → State → Prop) (inRegion : BitVec 64 → Prop) : Prop :=
  ∀ pc s, inRegion pc → s.regs._PC = pc → R pc s → QuietReq (seeReset s) →
    ∃ t, UserCycle real inv s t

/-- `ProgressAt` is the card's `StepProgG` with `Q := QuietReq ∘ seeReset`. -/
theorem progressAt_eq (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (R : BitVec 64 → State → Prop) (inRegion : BitVec 64 → Prop) :
    ProgressAt real inv R inRegion =
      StepProgG (UserCycle real inv) R inRegion (fun s => QuietReq (seeReset s)) := rfl

/-- **D2b.** Under a quiet draw from an EL0 AArch64 user state, `TakePendingInterrupts` returns
`false`, keeping registers, memory, tags and events. -/
theorem quiet_takePending [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {s s0 : State} {req : InterruptReq} (hq : QuietReq s) (hd : cycleDraws s = .ok req s0)
    (user : Debug.UserCtx s0) :
    ∃ s1, TakePendingInterrupts req s0 = .ok false s1 ∧ Exception.Drive.Same s0 s1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq req s0 hd
  exact IsaWitness.ModelIface.Arch.Export.QuietPoll.takePending_quiet s0 req user
    h1 h2 h3 h4 h5 h6

end IsaWitness.Release.Export.CardProgress
end
