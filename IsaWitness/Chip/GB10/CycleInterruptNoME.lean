/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.InterruptEntryLiveness
public import IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private theorem interruptEntryConfig (f : Form) (s : IsaWitness.Std.State) (ready : UserReady f s)
    (matched : MatchesChipFull gb10 s.regs) : CycleInterruptEntryConfig s.regs :=
  ⟨gb10_entryLivenessConfig f s ready matched,
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide),
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide),
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)⟩

theorem gb10_pending_interrupt_outcome (f : Form) (s : IsaWitness.Std.State) (req : InterruptReq)
    (phase : CycleExecReady s) (ready : UserReady f s) (matched : MatchesChipFull gb10 s.regs) :
    ∃ t, TakePendingInterrupts req s = .ok false t ∨
      TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t :=
  cyclePendingInterrupt_outcome s req phase (interruptEntryConfig f s ready matched)

theorem gb10_intEntryNoME {I : IsaWitness.Std.State → Prop}
    (phase : ∀ s, I s → CycleExecReady s)
    (profile : ∀ s, I s → ∃ f, UserReady f s ∧ MatchesChipFull gb10 s.regs) : IntEntryNoME I := by
  apply cycleIntEntryNoME phase
  intro s start
  obtain ⟨f, ready, matched⟩ := profile s start
  exact interruptEntryConfig f s ready matched

end IsaWitness.Chip.GB10
end
