/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.IntHookEl0
public import IsaWitness.Arch.Interface.Debug

/-!
# `ModelIface.Step.TwoRun.CyclePending`: an interrupt poll that takes nothing (D1678, D1698)

At EL0 (`Debug.UserCtx`, no TME), a `TakePendingInterrupts` run that returns `false` keeps
registers, memory, tags and events (`Drive.Same`): `takePending_false_same`, a public copy of the
private lemma of the S3 fetch modules, from the `IntHookEl0.Facts` field `interruptHook_el0`
(instance: `ModelIface.Arch.Export.ArchFacts`). It does not fix the
choice-occurrence counters: the poll and its pending-interrupt queries draw at occurrence labels
(sites 707-711, 2868-2869, 2871-2875), and which queries run depends on configuration registers.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Exception.Drive (Same)
namespace IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hIH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]

/-- Single run: at EL0 without TME, an interrupt poll that returns `false` keeps `Same`. -/
theorem takePending_false_same (req : InterruptReq) {s t : State} (hu : Debug.UserCtx s)
    (htme : featureAt s.regs .FEAT_TME = false)
    (h : TakePendingInterrupts req s = .ok false t) : Same s t := by
  obtain ⟨Y, s', hSame, hEq, hY⟩ :=
    hIH.interruptHook_el0 req s hu htme
  rw [hEq] at h
  rcases hY with rfl | ⟨E, _, rfl⟩
  · cases h; exact hSame
  · cases hE : E s' with
    | error e t => simp [Bind.bind, EStateM.bind, hE] at h
    | ok v t => simp [Bind.bind, EStateM.bind, hE, pure, EStateM.pure] at h

end IsaWitness.ModelIface.Step.TwoRun
