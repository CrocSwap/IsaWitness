/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SynchronousEntry
public import IsaWitness.Std.UserView.Entry.Internal.InterruptEntryLiveness

public section

/-! Apply ordinary-entry liveness to the six GB10 interrupt callers and the selected pending hook. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10

set_option autoImplicit false

theorem gb10_interrupt_taken (f : Form) (kind : Exception) (virtual esb : Bool)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError)
    (s entry : State) (el : BitVec 2) (record : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (ready : UserReady f s) (chip : MatchesChipFull gb10 s.regs)
    (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      ordinaryInterruptRoute kind virtual esb next s = next el record ret off entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry) :
    ∃ t, ordinaryInterruptCaller kind virtual esb s = .error (.User (.Error_ExceptionTaken ())) t :=
  UserView.interruptRoute_taken f kind virtual esb supported s entry el record ret off
    ready (gb10_entryLivenessConfig f s ready chip) routed ctx quiet

/-- Compose the actual pending-hook selection with the selected interrupt's exact entry cut. -/
theorem gb10_pendingInterrupt_taken (f : Form) (req : InterruptReq) (kind : Exception) (virtual : Bool)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError)
    (s selected entry : State) (el : BitVec 2) (record : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (ready : UserReady f s) (chip : MatchesChipFull gb10 s.regs) (regs : selected.regs = s.regs)
    (chosen : TakePendingInterrupts req s =
      (ordinaryInterruptCaller kind virtual req.iesb_req >>= fun _ => pure true) selected)
    (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      ordinaryInterruptRoute kind virtual req.iesb_req next selected = next el record ret off entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry) :
    ∃ t, TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t :=
  UserView.pendingInterruptRoute_taken f req kind virtual supported s selected entry el record ret off
    ready (gb10_entryLivenessConfig f s ready chip) regs chosen routed ctx quiet

end IsaWitness.Chip.GB10

