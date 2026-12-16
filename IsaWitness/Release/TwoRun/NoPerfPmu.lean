/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleMid

/-!
# `Release.TwoRun.NoPerfPmu`: PMU events with counting off (NoPerfEL0, Doug D-NOPERF, N1)

`PmuOff r`: no SPE sample in flight, `PMCR_EL0.E = 0` and `MDCR_EL2.HPME = 0` (all event
counters disabled). Under it `PMUEvent e` returns the state unchanged (`pmuEvent_pmuOff`), so it
is a `QuietChoicePair` for any label whose state invariant gives `PmuOff`
(`quietChoicePair_of_id`, `pmuEvent_quietChoicePair`). This discharges the OPEN
`QuietChoicePair` premises for `PMU_EVENT_INST_SPEC` and `PMU_EVENT_INST_RETIRED` of the
instruction step under the operator rule "no perf counting on the machine while the signer runs".
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- PMU counting off and no SPE sample in flight. -/
@[expose] def PmuOff (r : Regs) : Prop :=
  Register.SPESampleInFlight.get r = false ∧
    _get_PMCR_EL0_Type_E (Register.PMCR_EL0.get r) = 0#1 ∧
    _get_MDCR_EL2_Type_HPME (Register.MDCR_EL2.get r) = 0#1

private theorem readReg_ok' {α : Type} (r : RegisterRef Regs α) (s : State) :
    readReg r s = .ok (r.get s.regs) s := by
  first | rfl | simp only [PreSail.readReg_apply]

/-- With counting off, a PMU event changes nothing. -/
theorem pmuEvent_pmuOff (e : BitVec 16) (s : State) (h : PmuOff s.regs) :
    (PMUEvent e : SailM Unit) s = .ok () s := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [PMUEvent, PMUEvent__1, bind, EStateM.bind, readReg_ok', h1, h2, h3, pure,
    EStateM.pure, Bool.false_eq_true, ↓reduceIte, BEq.rfl]

/-- A step that leaves the state unchanged on the invariant is a `QuietChoicePair`. -/
theorem quietChoicePair_of_id {α : Type} {S : SLab} {x : SailM α}
    (h : ∀ s, S.sinv s → ∃ a, x s = .ok a s) : QuietChoicePair S x := by
  intro s s' t t' a b hs hx hx'
  obtain ⟨a₁, e₁⟩ := h s hs.2.1
  obtain ⟨b₁, e₂⟩ := h s' hs.2.2
  rw [e₁] at hx; rw [e₂] at hx'
  cases hx; cases hx'
  exact ⟨hs.1.occ, hs.2.1, hs.2.2⟩

/-- PMU events are `QuietChoicePair` when the state invariant gives `PmuOff`. -/
theorem pmuEvent_quietChoicePair {S : SLab} (hS : ∀ s, S.sinv s → PmuOff s.regs)
    (e : BitVec 16) : QuietChoicePair S (PMUEvent e : SailM Unit) :=
  quietChoicePair_of_id fun s hs => ⟨(), pmuEvent_pmuOff e s (hS s hs)⟩

end IsaWitness.Release.TwoRun
