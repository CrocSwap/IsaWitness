/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Prefix
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
public import IsaWitness.ModelIface.Arch.Interface.S3Interrupt
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd

public section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open UserView Cycle Exception IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false

variable [IsaWitness.ModelIface.Step.StepFacts]
  [sync : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [irq : IsaWitness.ModelIface.Arch.S3Interrupt.Facts]

theorem matchedPoll {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs) :
    ∃ req t, cycleDraws s = .ok req s ∧
      (TakePendingInterrupts req s = .ok false t ∨
       TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) := by
  obtain ⟨i, m, _⟩ := matched
  have nmi := m.2.2 .FEAT_NMI false (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  have ras := m.2.2 .FEAT_RAS true (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  have off := H.ready.cfg.debugOff
  obtain ⟨req, u, draw⟩ := cycleDraws_ok s off
  have eq := cycleDraws_state draw
  subst u
  rcases irq.takePendingInterrupts_transported_arch s req H.exec.1.user off
      H.syncCfg.1 nmi H.syncCfg.2.1 ras (sync.edscrOk_of_off s off) with
      ⟨t, ok, _⟩ | ⟨t, _, _, _, taken, _⟩
  · exact ⟨req, t, draw, .inl ok⟩
  · exact ⟨req, t, draw, .inr taken⟩

end IsaWitness.Std.SveV1
