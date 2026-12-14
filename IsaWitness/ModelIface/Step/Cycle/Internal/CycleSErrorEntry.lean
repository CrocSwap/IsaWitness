/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSError
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.IntHookEl0
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntrySError

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception

namespace IsaWitness.Std.UserView
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt

/-- The IESB entry receipt rules out SError on an observed ordinary entry. -/
theorem a64ExceptionEntry_noSError (target : BitVec 2) (record : ExceptionRecord)
    (returnAddress : BitVec 64) (offset : Int) (s : State)
    (ready : Iesb.EntryCtx target s) (quiet : CatchQuiet s) :
    AvoidsSErrorAt (AArch64_TakeException target record returnAddress offset) s := by
  intro iesb t error
  have observed := (Iesb.takeException_observed target record returnAddress offset s ready quiet).2
    (.Error_SError iesb) t error
  cases observed.1

/-- The possible physical SError throw is ruled out by the model's A64 survey. -/
theorem a64SErrorSurvey_noSError (req : Bool) (s : State) (mode : s.regs.PSTATE.nRW = 0#1) :
    AvoidsSErrorAt (TakeUnmaskedPhysicalSErrorInterrupts req) s :=
  fun b t => (Iesb.serror_preserves_of_a64 req s mode).1 (.Error_SError b) t

/-- The actual interrupt hook maps the phase obligation to its modeled entry actions. -/
theorem a64PendingInterrupts_noSError_of_entries (req : InterruptReq) (s : State)
    (user : Debug.UserCtx s) (noTme : featureAt s.regs .FEAT_TME = false)
    (entries : ∀ action ∈ interruptEntries req.iesb_req, ∀ t, Drive.Same s t →
      AvoidsSErrorAt action t) :
    AvoidsSErrorAt (TakePendingInterrupts req) s := by
  obtain ⟨action, before, frame, result, alternatives⟩ := IntHookEl0.interruptHook_el0 req s user
    noTme
  intro b t lifted
  rw [result] at lifted
  rcases alternatives with simple | ⟨entry, member, branch⟩
  · rw [simple] at lifted
    exact avoidsSErrorPureAt false before b t lifted
  · rw [branch] at lifted
    exact avoidsSErrorBindAt (entries entry member before frame)
      (fun _ after _ => avoidsSErrorPureAt true after) b t lifted

/-- On an A64 entry the handler either runs the modeled Undefined entry, returns
normally for an already taken exception, or rethrows its incoming exception. -/
theorem a64ExecHandler_noSError_of_undef (enc : __InstrEnc) (word : BitVec 32)
    (ex : exception) (s : State) (user : Debug.UserCtx s)
    (undef : AvoidsSErrorAt (AArch64_UndefinedFault ()) s)
    (incoming : ∀ b, ex ≠ .Error_SError b) :
    AvoidsSErrorAt (execHandler enc word ex) s := by
  have a64 : UsingAArch32 () s = .ok false s :=
    Exception.usingAArch32_false s user.aarch64 (by simp [user.aa64el0])
  intro b t error
  unfold execHandler at error
  split at error
  · simp only [bind, EStateM.bind, a64, Bool.false_eq_true, ite_false] at error
    exact undef b t error
  · split at error
    · cases error
    · apply incoming b
      change (EStateM.Result.error (Sail.Error.User ex) s : EStateM.Result (Sail.Error exception)
        State Unit) =
        .error (.User (.Error_SError b)) t at error
      cases error
      rfl

end IsaWitness.Std.UserView
end
