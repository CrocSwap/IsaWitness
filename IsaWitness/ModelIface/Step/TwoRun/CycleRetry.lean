/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.CycleDecode

/-!
# `ModelIface.Step.TwoRun.CycleRetry`: the `SEE` retry in both runs (D1678, C6 b2.3)

* `executeA64_run`: on a state that is not halted, the model's retry `ExecuteA64 w` is the decode
  body `decodeBody w` (`__DecodeA64` at the current `_PC`).
* `executeA64_spair`: so the retry pairs when the decode body pairs from the error-end label and
  neither run is halted there; this discharges `decodeExecute_spair`'s `hretry`.
* `decodeExecute_spair'`: `decodeExecute_spair` with `hretry` so discharged.
Not a CT0 claim.
-/

public section
namespace IsaWitness.ModelIface.Step.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
set_option autoImplicit false

variable {er : Event → Event} {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem executeA64_run (w : BitVec 32) (s : State) (hh : haltedAt s.regs = false) :
    (ExecuteA64 (real := real) w : SailM Unit) s = (decodeBody (real := real) w) s := by
  have hb : IsaWitness.Std.Exception.haltedB s.regs = false := hh
  simp only [ExecuteA64, bind, EStateM.bind, IsaWitness.Std.Exception.halted_run, hb,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The `SEE` retry pairs from the error-end label `Se` when the decode body does. -/
theorem executeA64_spair {Se Se₂ S' : SLab} (w : BitVec 32)
    (hhalt : ∀ s, Se.sinv s → haltedAt s.regs = false)
    (hbody : SPairM er Se Se₂ S' Eq (decodeBody (real := real) w) (decodeBody (real := real) w)) :
    SPairM er Se Se₂ S' Eq (ExecuteA64 (real := real) w) (ExecuteA64 (real := real) w) := by
  intro s s' hs
  unfold SPairAt
  rw [executeA64_run w s (hhalt s hs.2.1), executeA64_run w s' (hhalt s' hs.2.2)]
  exact hbody s s' hs

/-- `__DecodeExecute .__A64 w` pairs from the decode body's pairings at the entry label `S` and at
the `SEE` error label `Se` (the retry), when no run is halted. -/
theorem decodeExecute_spair' {S Se Se₂ S' : SLab} (w : BitVec 32) (hle : Se.Le Se₂)
    (hhalt : ∀ s, S.sinv s → haltedAt s.regs = false)
    (hhaltE : ∀ s, Se.sinv s → haltedAt s.regs = false)
    (hbody : SPairM er S Se S' Eq (decodeBody (real := real) w) (decodeBody (real := real) w))
    (hbodyE : SPairM er Se Se₂ S' Eq (decodeBody (real := real) w)
      (decodeBody (real := real) w)) :
    SPairM er S Se₂ S' Eq (__DecodeExecute (real := real) .__A64 w)
      (__DecodeExecute (real := real) .__A64 w) :=
  decodeExecute_spair w hle hhalt hbody (executeA64_spair w hhaltE hbodyE)

end IsaWitness.ModelIface.Step.TwoRun
