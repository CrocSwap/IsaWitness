/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSErrorEntry
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException

public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.InstTactic

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Kit.Closure
  IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.UserView.Decode

namespace IsaWitness.Std.UserView
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

/-- Entry routing reads the machine's controls, logs choices and may clear the
virtual pending bit. Every successful prefix retains A64 and the branch tag. -/
local macro "interrupt_entry_steps" : tactic => `(tactic| repeat' (first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head ArmFull.Functions.AArch64_TakeException; exact takeException_pe _ _ _ _)
  | (ev_head Bind.bind; refine pe_bind ?_ (fun _ => ?_))
  | (ev_head ite; refine pe_ite (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; refine pe_dite (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact pe_pure _)
  | (ev_head ArmFull.readReg; exact pe_read _)
  | (ev_head ArmFull.writeReg; exact pe_write _ _ (fun _ => rfl) (fun _ => rfl))
  | (ev_head ArmFull.assert; exact pe_assert _ _)
  | (ev_head ArmFull.occLabel; exact pe_occLabel _)
  | (ev_head ArmFull.undefined_bitvector_at; exact pe_undefBV _ _)
  | (ev_head ArmFull.undefined_bool_at; exact pe_undefBool _ _)
  | (ev_head ArmFull.undefined_int_at; exact pe_undefInt _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact pe_logEvent _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact pe_read _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact pe_write _ _ (fun _ => rfl) (fun _
    => rfl))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact pe_occLabel_pre _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact pe_chooseAt _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at; exact pe_undefBV _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bool_at; exact pe_undefBool _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_int_at; exact pe_undefInt _ _)
  | (ev_head Functor.map; refine pe_map _ _ ?_)
  | (ev_head ArmFull.internal_pick_at; exact pe_pick _ _)
  | (ev_head ArmFull.Functions.Hint_Branch; exact pe_hint _ (by intro h; cases h))
  | (ev_head MonadExcept.throw; exact pe_throwNonUser _ (fun _ h => by cases h))
  | (ev_head EStateM.throw; exact pe_throwNonUser _ (fun _ h => by cases h))
  | (ev_head ArmFull.SailME.run; refine pe_runSME _ ?_)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run; refine pe_runSME _ ?_)
  | (ev_head Bind.bind; refine pe_bindME ?_ (fun _ => ?_))
  | (ev_head ite; refine pe_iteME (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; refine pe_diteME (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact pe_pureME _)
  | (ev_head ArmFull.SailME.throw; exact pe_throwME _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw; exact pe_throwME _)
  | (ev_head MonadLiftT.monadLift; refine pe_liftME _ ?_)
  | (ev_head MonadLift.monadLift; refine pe_liftME _ ?_)
  | (ev_head liftM; refine pe_liftME _ ?_)
  | ev_casesOn
  | ev_cases
  | ev_known_inst IsaWitness.Std.UserView.Decode.PEAuto
  | ev_unfold_head
  | assumption
  | rfl))

private theorem virtualFiq_pe : KeepsPostExc (AArch64_TakeVirtualFIQException ()) := by
  unfold AArch64_TakeVirtualFIQException
  interrupt_entry_steps

private theorem virtualIrq_pe : KeepsPostExc (AArch64_TakeVirtualIRQException ()) := by
  unfold AArch64_TakeVirtualIRQException
  interrupt_entry_steps

private theorem virtualSError_pe : KeepsPostExc (AArch64_TakeVirtualSErrorException ()) := by
  unfold AArch64_TakeVirtualSErrorException
  interrupt_entry_steps

private theorem physicalFiq_pe : KeepsPostExc (AArch64_TakePhysicalFIQException ()) := by
  unfold AArch64_TakePhysicalFIQException
  interrupt_entry_steps

private theorem physicalIrq_pe : KeepsPostExc (AArch64_TakePhysicalIRQException ()) := by
  unfold AArch64_TakePhysicalIRQException
  interrupt_entry_steps

private theorem physicalSError_pe (esb : Bool) : KeepsPostExc (AArch64_TakePhysicalSErrorException
  esb) := by
  unfold AArch64_TakePhysicalSErrorException
  interrupt_entry_steps

private theorem interruptEntry_pe (esb : Bool) (action : SailM Unit)
    (member : action ∈ interruptEntries esb) : KeepsPostExc action := by
  simp only [interruptEntries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with equal | equal | equal | equal | equal | equal <;> subst action
  · exact virtualFiq_pe
  · exact virtualIrq_pe
  · exact virtualSError_pe
  · exact physicalFiq_pe
  · exact physicalIrq_pe
  · exact physicalSError_pe esb

/-- At the actual pending-interrupt hook, a physical or virtual entry can take
an exception, but the architectural result cannot be `Error_SError`. -/
theorem a64PendingInterrupts_noSError (req : InterruptReq) (s : State)
    (user : Debug.UserCtx s) (nonReset : BttNotReset s.regs)
    (noTme : featureAt s.regs .FEAT_TME = false) :
    AvoidsSErrorAt (TakePendingInterrupts req) s := by
  apply a64PendingInterrupts_noSError_of_entries req s user noTme
  intro action member before frame value final failure
  have classified := interruptEntry_pe req.iesb_req action member before
    (frame.1 ▸ nonReset) (frame.1 ▸ user.aarch64)
  rw [failure] at classified
  cases classified.1

/-- On a selected interrupt, the actual caller preserves the non-reset branch type,
including the virtual SError route that clears the pending bit. -/
theorem a64PendingInterrupts_btt {req : InterruptReq} {s t : State}
    (user : Debug.UserCtx s) (nonReset : BttNotReset s.regs)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (taken : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    BttNotReset t.regs := by
  obtain ⟨action, before, frame, result, alternatives⟩ :=
    IntHookEl0.interruptHook_el0 req s user noTme
  rw [result] at taken
  rcases alternatives with simple | ⟨entry, member, branch⟩
  · rw [simple] at taken
    cases taken
  · have post := interruptEntry_pe req.iesb_req entry member before
      (frame.1 ▸ nonReset) (frame.1 ▸ user.aarch64)
    rw [branch] at taken
    cases h : entry before with
    | ok v u => simp [bind, EStateM.bind, h, pure, EStateM.pure] at taken
    | error e u =>
      simp only [bind, EStateM.bind, h] at taken
      cases taken
      rw [h] at post
      exact post.2

end IsaWitness.Std.UserView
end
