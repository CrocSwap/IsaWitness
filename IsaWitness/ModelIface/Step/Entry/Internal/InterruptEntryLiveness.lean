/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Entry.Internal.SynchronousEntry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptRoutes
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! Apply ordinary-entry liveness to the six interrupt callers and the selected pending hook. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception


namespace IsaWitness.Std.UserView

set_option autoImplicit false

theorem interruptRoute_taken (f : Form) (kind : Exception) (virtual esb : Bool)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError)
    (s entry : State) (el : BitVec 2) (record : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (ready : UserReady f s) (configuration : EntryLivenessConfig s.regs)
    (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      ordinaryInterruptRoute kind virtual esb next s = next el record ret off entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry) :
    ∃ t, ordinaryInterruptCaller kind virtual esb s = .error (.User (.Error_ExceptionTaken ())) t :=
  ordinaryInterrupt_taken kind virtual esb supported s entry el record ret off
    configuration ready.el0 routed ctx quiet

/-- Compose the actual pending-hook selection with the selected interrupt's exact entry cut. -/
theorem pendingInterruptRoute_taken (f : Form) (req : InterruptReq) (kind : Exception)
    (virtual : Bool)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError)
    (s selected entry : State) (el : BitVec 2) (record : ExceptionRecord) (ret : BitVec 64)
        (off : Int)
    (ready : UserReady f s) (configuration : EntryLivenessConfig s.regs)
        (regs : selected.regs = s.regs)
    (chosen : TakePendingInterrupts req s =
      (ordinaryInterruptCaller kind virtual req.iesb_req >>= fun _ => pure true) selected)
    (routed : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      ordinaryInterruptRoute kind virtual req.iesb_req next selected = next el record ret off entry)
    (ctx : Iesb.EntryCtx el entry) (quiet : CatchQuiet entry) :
    ∃ t, TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t := by
  have selectedReady : UserReady f selected :=
    ⟨regs ▸ ready.el0, regs ▸ ready.aarch64, regs ▸ ready.aa64el0,
      regs ▸ ready.seeLt, regs ▸ ready.seeGe, regs ▸ ready.noAArch32Above,
      regs ▸ ready.implementationParameters, regs ▸ ready.securityEncoding, regs ▸ ready.census⟩
  obtain ⟨t, ht⟩ :=
    interruptRoute_taken f kind virtual req.iesb_req supported selected entry el record ret off
    selectedReady (regs ▸ configuration) routed ctx quiet
  exact ⟨t, by simp only [chosen, bind, EStateM.bind, ht]⟩

end IsaWitness.Std.UserView

