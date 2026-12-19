/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.TpiPoll.Virtual
public import IsaWitness.ModelIface.Step.TwoRun.TpiPoll.Physical

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.CycleReads
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.UserView.PollPub

@[expose] public section
namespace IsaWitness.ModelIface.Step.TwoRun.TpiPoll
variable [IsaWitness.ModelIface.Step.StepFacts]
set_option maxHeartbeats 3500000
set_option autoImplicit false
set_option maxRecDepth 24000

/-!
# `ModelIface.Step.TwoRun.TpiPoll`: the interrupt poll's choice trace is independent of the pending
and mask data (G4 TPI)

`CPair` (`TwoRun.OccPair`) walks of the poll callees. A value from a register outside `V`
(`__GIC_Pending` through the pending sources, the `PSTATE` masks) is carried as unrelated data;
every draw and every branch that guards a draw is matched across the runs from `pollPubReads`
(`PollPubAgreement`), `PSTATE.EL`/`nRW` and the shared draws. `cpair_walk` closes a goal only by
the `OccPair` lemmas; a data-dependent branch is accepted only through `cpair_ite_any`, whose four
pairings must each close (in practice: branches that only read registers).
-/

variable {V : List Loc}

syntax "cpair_walk_poll " term:max term:max term:max : tactic
macro_rules
  | `(tactic| cpair_walk_poll $hV $hel $hnrw) => `(tactic| repeat' (first
    | (simp only [bind_assoc])
    | (refine cpair_bind (virt_cpair $hV $hel $hnrw _ _) (fun a b _ => ?_))
    | (refine cpair_bind (phys_cpair $hV $hel $hnrw _ _) (fun a b _ => ?_))
    | (refine cpair_bind_pq $hV pq_UsingAArch32 (fun a => ?_))
    | (simp only [undefined_bitvector_at, undefined_bool_at, PreSail.undefined_bitvector_at,
        PreSail.undefined_bool_at, pure_bind])
    | (refine cpair_bind (cpair_occLabel _) (fun a b h => ?_); subst h)
    | (apply cpair_bind_chooseAt; intro a)
    | (refine cpair_bind (cpair_readPstate $hel $hnrw) (fun a b h => ?_)
       obtain ⟨he, hn⟩ := h
       try simp only [he, hn])
    | (exact cpair_pure _ _ trivial)
    | (dsimp only)))

/-- The poll prefix pairs with unrelated values. -/
theorem poll_cpair (req : InterruptReq) (hV : ∀ l ∈ pollPubReads, l ∈ V)
    (hel : Loc.pstate .EL ∈ V) (hnrw : Loc.pstate .nRW ∈ V) :
    CPair V (fun _ _ => True) (tpiPoll64 req) (tpiPoll64 req) := by
  unfold tpiPoll64
  cpair_walk_poll hV hel hnrw

/-- **`TakePendingInterrupts req` returning `false`** at EL0 AArch64: equal `choiceState` and
`choiceOcc` from agreement on `V ⊇ pollPubReads ∪ {EL, nRW}` only. No agreement on
`__GIC_Pending`, the `PSTATE` masks, `_EDSCR` or `MDCCSR_EL0` is assumed. -/
theorem takePending_false_cpair (req : InterruptReq) (hV : ∀ l ∈ pollPubReads, l ∈ V)
    (hel : Loc.pstate .EL ∈ V) (hnrw : Loc.pstate .nRW ∈ V) {s₁ s₂ t₁ t₂ : State}
    (hu₁ : Debug.UserCtx s₁) (hu₂ : Debug.UserCtx s₂)
    (hreg : Agree V s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (h₁ : TakePendingInterrupts req s₁ = .ok false t₁)
    (h₂ : TakePendingInterrupts req s₂ = .ok false t₂) :
    t₁.choiceState = t₂.choiceState ∧ t₁.choiceOcc = t₂.choiceOcc := by
  obtain ⟨-, -, hc, ho⟩ := poll_cpair req hV hel hnrw s₁ s₂ hreg hcs hocc _ _ _ _
    (tpi_false_eq_poll64 req hu₁ h₁) (tpi_false_eq_poll64 req hu₂ h₂)
  exact ⟨hc, ho⟩

end IsaWitness.ModelIface.Step.TwoRun.TpiPoll
