/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs

@[expose] public noncomputable section
/-!
# S3 V2 `otherCalls_gap` (D983, v10 `S3OtherCalls.otherCalls_gap`)

Discharges `S3V2Top.Facts.otherCalls_gap` (`S3V2F.otherCalls_gap canon`):
- `.query q` and `.defect d` discharged directly from `PartTakenQ`.
- `.profile op` (`S3ProfileStrong.profile_runOK2_strong`) and `.pac op`
  (`S3PacKeyed.otherCalls_pac`) parameterized cleanly in `OtherCallsSubDispatchers canon`
  (model-unfolding leaves in `ModelIface.Step`, C9-clean in `Cycle`).
-/
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.OtherCalls
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Cycle.Proof

/-- Model-unfolding sub-dispatchers for `S3V2Top.Facts.otherCalls_gap` (`profile`, `pac`). -/
structure OtherCallsSubDispatchers (canon : InventoryWitnesses) : Prop where
  profile : ∀ {W : Footprint} {sX u : State},
    W.Pairwise Exception.Disj → ExecInvW W sX u →
    ∀ op, (∀ l ∈ CycleAmbient.tail, l ∈ W) →
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.profile op).run u)
  pac : ∀ {W : Footprint} {sX u : State},
    GapCtx canon W sX → WriteFpOK W → W.Pairwise Exception.Disj →
    sX.regs.PSTATE.nRW = 0#1 → ExecInvW W sX u → EL3TrapsAt W sX →
    ∀ op, PartTakenQ u (.pac op) → Loc.field .RC ∈ W →
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.pac op).run u)

/-- **D983**: discharges `S3V2Top.Facts.otherCalls_gap` (`S3V2F.otherCalls_gap canon`). -/
theorem otherCalls_gap_proved (canon : InventoryWitnesses)
    (hSub : OtherCallsSubDispatchers canon) :
    S3V2F.otherCalls_gap canon := by
  intro W sX u hC hW hWd ha64 hI hT
  exact ⟨fun op _ hAmb => hSub.profile hWd hI op hAmb,
    fun op hQ hRC => hSub.pac hC hW hWd ha64 hI hT op hQ hRC,
    fun _ hQ hB => hQ hB,
    fun _ hQ => (show False from hQ).elim⟩

end IsaWitness.Cycle.Proof.S3V2.OtherCalls
