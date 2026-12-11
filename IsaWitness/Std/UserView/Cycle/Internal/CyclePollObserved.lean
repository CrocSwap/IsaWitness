/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Cycle.Internal.CyclePending
public import IsaWitness.Std.Arch.Exception.Internal.Trace
public import IsaWitness.Std.Arch.Exception.Internal.EntryInterruptLevel
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
public import IsaWitness.Std.Kit.Tools.NoUser
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePending
import all IsaWitness.Std.Arch.Exception.Internal.IntHook

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive (Same)
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

source_no_user pendingVirtual_noUser : fun (mask : BitVec 3) => AArch64_PendingUnmaskedVirtualInterrupts mask
source_no_user pendingPhysical_noUser : fun (mask : BitVec 3) => AArch64_PendingUnmaskedPhysicalInterrupts mask

private theorem stripPollDraw {s before after : State} {next : Bool → SailM Bool}
    {e : exception} (site : Nat) (same : Same s before) (actual :
      ((do let label ← PreSail.occLabel site; (undefined_bool_at label () : SailM Bool)) >>= next) before =
        .error (.User e) after) :
    ∃ value cut, Same s cut ∧ next value cut = .error (.User e) after := by
  obtain ⟨value, cut, drawn, frame⟩ := draw_keeps site before
  rw [IsaWitness.Std.Regime.bind_okS drawn] at actual
  exact ⟨value, cut, same_trans' same frame, actual⟩

private theorem stripPstatePollRead {before after : State} {next : ProcState → SailM Bool}
    {e : exception} (actual : (readReg Register.PSTATE >>= next) before = .error (.User e) after) :
    next before.regs.PSTATE before = .error (.User e) after := by
  have drawn : readReg Register.PSTATE before = .ok before.regs.PSTATE before := rfl
  simpa only [IsaWitness.Std.Regime.bind_okS drawn] using actual

private theorem pollEntry_fromFlags {iesb : Bool} {s t : State} {e : exception}
    {taken SE FIQ IRQ vSE vFIQ vIRQ : Bool}
    (actual : (if vFIQ = true then do
        AArch64_TakeVirtualFIQException ()
        pure taken
      else
        (if vIRQ = true then AArch64_TakeVirtualIRQException ()
        else if vSE = true then AArch64_TakeVirtualSErrorException ()
        else if FIQ = true then AArch64_TakePhysicalFIQException ()
        else if IRQ = true then AArch64_TakePhysicalIRQException ()
        else if SE = true then AArch64_TakePhysicalSErrorException iesb
        else pure ()) >>= fun _ => pure taken) s = .error (.User e) t) :
    ∃ action ∈ interruptEntries iesb, action s = .error (.User e) t := by
  cases vFIQ <;> cases vIRQ <;> cases vSE <;>
    cases FIQ <;> cases IRQ <;> cases SE <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, pure_bind] at actual
  all_goals try (cases actual)
  all_goals
    rcases bind_error actual with entry | ⟨_, _, _, impossible⟩
    · refine ⟨_, ?_, entry⟩
      simp [interruptEntries]
    · cases impossible

private theorem pollNoTransaction
    (s : State) (noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0) :
    (do
      if (← HaveTME ()) then
        let state ← readReg Register.TSTATE
        pure (state.depth >b 0)
      else pure false : SailM Bool) s = .ok false s := by
  have read : readReg Register.TSTATE s = .ok s.regs.TSTATE s := rfl
  rcases noTx with absent | idle
  · simp [HaveTME, isFeatureImplemented_run, absent,
      bind, EStateM.bind, pure, EStateM.pure]
  · cases has : featureAt s.regs .FEAT_TME <;>
      simp [HaveTME, isFeatureImplemented_run, has, read, idle,
        bind, EStateM.bind, pure, EStateM.pure]

/-- An observed architectural error of the A64 poll comes from the actual
selected interrupt entry. The selection prefix preserves the start controls. -/
theorem takePending_entry_of_userError {s t : State} {req : InterruptReq} {e : exception}
    (a64 : s.regs.PSTATE.nRW = 0#1)
    (noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0)
    (actual : TakePendingInterrupts req s = .error (.User e) t) :
    ∃ cut action, Same s cut ∧ action ∈ interruptEntries req.iesb_req ∧
      action cut = .error (.User e) t := by
  unfold TakePendingInterrupts at actual
  have same : Same s s := ⟨rfl, rfl, rfl, rfl⟩
  repeat' (first | obtain ⟨_, _, same, actual⟩ := stripPollDraw _ same actual)
  have width := same.1.symm ▸ a64
  rcases usingAArch32_nrw0 _ width with mode | ⟨_, failure⟩
  · rw [IsaWitness.Std.Regime.bind_okS mode] at actual
    simp only [Bool.false_eq_true, ite_false] at actual
    repeat' (first | have actual := stripPstatePollRead actual)
    obtain ⟨virt, virtualCut, virtual, actual⟩ := bind_user actual (pendingVirtual_noUser _ _)
    have sameVirtual : Same s virtualCut := same_trans' same (by
      have frame := success_projection rmte _ (pendingVirtual_rmte _) _ _ _ virtual
      simpa only [Same, rmte, Prod.mk.injEq] using frame)
    repeat' (first | have actual := stripPstatePollRead actual)
    obtain ⟨phys, physicalCut, physical, actual⟩ := bind_user actual (pendingPhysical_noUser _ _)
    have samePhysical : Same s physicalCut := same_trans' sameVirtual (by
      have frame := success_projection rmte _ (Iesb.pendingPhysical_rmte _) _ _ _ physical
      simpa only [Same, rmte, Prod.mk.injEq] using frame)
    generalize (if (!req.take_SE) = true then false else phys.fst) = SE at actual
    generalize (if (!req.take_FIQ) = true then false else phys.2.snd) = FIQ at actual
    generalize (if (!req.take_IRQ) = true then false else phys.2.fst) = IRQ at actual
    generalize (if (!req.take_vSE) = true then false else virt.fst) = vSE at actual
    generalize (if (!req.take_vFIQ) = true then false else virt.2.snd) = vFIQ at actual
    generalize (if (!req.take_vIRQ) = true then false else virt.2.fst) = vIRQ at actual
    rw [ite_bind_eq] at actual
    split at actual
    · have tx := pollNoTransaction physicalCut (by simpa only [samePhysical.1] using noTx)
      rw [bind_assoc, IsaWitness.Std.Regime.bind_okS tx] at actual
      simp only [Bool.false_eq_true, ite_false, pure_bind] at actual
      obtain ⟨action, selected, actual⟩ := pollEntry_fromFlags actual
      exact ⟨physicalCut, action, samePhysical, selected, actual⟩
    · rw [pure_bind] at actual
      obtain ⟨action, selected, actual⟩ := pollEntry_fromFlags actual
      exact ⟨physicalCut, action, samePhysical, selected, actual⟩
  · simp only [bind, EStateM.bind, failure] at actual
    cases actual

private theorem ordinaryCaller_for_selected {action : SailM Unit} {esb : Bool}
    (selected : action ∈ interruptEntries esb) :
    ∃ kind virtual, (kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError) ∧
      ordinaryInterruptCaller kind virtual esb = action := by
  simp only [interruptEntries, List.mem_cons, List.not_mem_nil, or_false] at selected
  rcases selected with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.Exception_FIQ, true, Or.inr (Or.inl rfl), by rw [ordinaryInterruptCaller_fiq]; rfl⟩
  · exact ⟨.Exception_IRQ, true, Or.inl rfl, by rw [ordinaryInterruptCaller_irq]; rfl⟩
  · exact ⟨.Exception_SError, true, Or.inr (Or.inr rfl), by rw [ordinaryInterruptCaller_serror]; rfl⟩
  · exact ⟨.Exception_FIQ, false, Or.inr (Or.inl rfl), by rw [ordinaryInterruptCaller_fiq]; rfl⟩
  · exact ⟨.Exception_IRQ, false, Or.inl rfl, by rw [ordinaryInterruptCaller_irq]; rfl⟩
  · exact ⟨.Exception_SError, false, Or.inr (Or.inr rfl), by rw [ordinaryInterruptCaller_serror]; rfl⟩

/-- A poll's architectural outcome enters a higher level from a running A64
state under the same debug and transaction controls. -/
theorem takePending_userError_elevated {s t : State} {req : InterruptReq} {e : exception}
    (a64 : s.regs.PSTATE.nRW = 0#1) (off : Debug.Off s)
    (noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0)
    (actual : TakePendingInterrupts req s = .error (.User e) t) :
    t.regs.PSTATE.EL ≠ EL0 := by
  obtain ⟨cut, action, same, selected, terminal⟩ := takePending_entry_of_userError a64 noTx actual
  obtain ⟨kind, virtual, supported, caller⟩ := ordinaryCaller_for_selected selected
  rw [← caller] at terminal
  apply ordinaryInterrupt_elevated supported _ _ _ _ terminal
  · exact same.1.symm ▸ a64
  · change haltedAt cut.regs = false
    exact same.1.symm ▸ haltedAt_of_off off
  · exact Decode.catchQuiet_of_off s cut off same
  · exact same.1.symm ▸ noTx

end IsaWitness.Std.UserView
end
