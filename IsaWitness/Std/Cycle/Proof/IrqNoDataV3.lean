/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FetchNoDataV3
import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.EntryEvents
import all IsaWitness.Std.Arch.Exception.Defs.Drive
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Cycle.Outcome
public import IsaWitness.Std.Cycle.Proof.S3Interrupt
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
public import IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.Cycle.Proof.S3Interrupt
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
import all IsaWitness.Std.Arch.Exception.Internal.BranchAddrCongr
import all IsaWitness.Std.Arch.Exception.Internal.EntryReadRuns
import all IsaWitness.Std.Arch.Translate.Internal.Run

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Regime IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
open IsaWitness.Std.Leak
private theorem virtualSErrorCut_log (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32 : noAArch32Above s.regs) (ras : featureAt s.regs .FEAT_RAS = true)
    (enabled : (el2Enabled s).1 = true)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1)
    (routed : _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 1#1) :
    ∃ (entry : State) (rec : ExceptionRecord),
      entry.regs = Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1) s.regs ∧
      entry.events = s.events ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        virtualSErrorRoute next () s = next EL1 rec s.regs._PC 0x180 entry := by
  obtain ⟨_, drawn, hDraw, ds, _, _, de⟩ := Drive.keeps_occ_draw 2420
    (fun l => (undefined_bool_at l () : SailM Bool)) (fun _ t => ⟨_, rfl⟩) s
  simp only [bind, EStateM.bind] at hDraw
  let u := (el2Enabled drawn).2
  have en : EL2Enabled () drawn = .ok true u := by
    rw [el2Enabled_run, el2Enabled_congr s drawn ds no32.2.2, enabled]
  have us : u.regs = s.regs := (Regime.el2Enabled_regs drawn).trans ds
  have uf := el2Enabled_frame drawn
  have ue := uf.2.2.1.trans de
  have pc := thisInstrAddr_run u
  rw [us] at pc
  obtain ⟨rec, ⟨made, hRec, mr, _, _, me⟩, _, _⟩ := excSyndrome_keeps .Exception_SError u
  have ms := mr.trans us
  have queryRas : HaveRASExt () made = .ok true made := by
    unfold HaveRASExt
    exact (show featureAt made.regs .FEAT_RAS = true by rwa [ms]) ▸ isFeatureImplemented_query .FEAT_RAS made
  let vse := Register.VSESR_EL2.get s.regs
  let rec' := { rec with syndrome := (Sail.BitVec.updateSubrange
    (BitVec.update rec.syndrome 24 (Bit (_get_VSESR_EL2_Type_IDS vse))) 23 0 (_get_VSESR_EL2_Type_ISS vse)) }
  have rV : readReg Register.VSESR_EL2 made = .ok vse made := by
    rw [show vse = Register.VSESR_EL2.get made.regs by rw [ms]]; rfl
  let atClear := (elUsing EL2 made).2
  have hEl : ELUsingAArch32 EL2 made = .ok false atClear := by
    rw [elUsing_run _ _ (by decide), elUsing_false _ _ (ms ▸ no32) (by decide)]
  have cs : atClear.regs = s.regs := (elUsing_regs EL2 made).trans ms
  have hElFrame := elUsing_frame EL2 made
  have ce := hElFrame.2.2.1.trans (me.trans ue)
  let entry : State :=
    { atClear with regs := Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1) s.regs }
  have rC : readReg Register.HCR_EL2 atClear = .ok (Register.HCR_EL2.get s.regs) atClear := by
    rw [← cs]; rfl
  have write : writeReg Register.HCR_EL2 (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1) atClear =
      .ok () entry := by unfold entry; rw [← cs]; rfl
  have cleared : ClearPendingVirtualSError () made = .ok () entry := by
    simp only [ClearPendingVirtualSError, bind, EStateM.bind, hEl, Bool.false_eq_true, ite_false, rC, write]
  refine ⟨entry, rec', rfl, ce, ?_⟩
  intro next
  have rP : readReg Register.PSTATE drawn = .ok s.regs.PSTATE drawn := by rw [← ds]; rfl
  have rH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by rw [← us]; rfl
  have assertOk (msg : String) : (ArmFull.assert true msg : SailM Unit) u = .ok () u := rfl
  simp only [virtualSErrorRoute, bind, EStateM.bind, hDraw, rP, el0, beq_self_eq_true, ite_true, en,
    assertOk, rH, tge, routed, pc, hRec, queryRas, rV, pure_apply, cleared]
  rfl

private theorem selectedInterrupt_log
    (s before entry : State) (req : InterruptReq) (kind : Exception) (virtual : Bool)
    (el : BitVec 2) (rec : ExceptionRecord) (off : Int)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError)
    (hChosen : TakePendingInterrupts req s =
      (ordinaryInterruptCaller kind virtual req.iesb_req >>= fun _ => pure true) before)
    (hRoute : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      ordinaryInterruptRoute kind virtual req.iesb_req next before = next el rec before.regs._PC off entry)
    (hCtx : Iesb.EntryCtx el entry) (hQuiet : CatchQuiet entry)
    {t : State} {ex : exception}
    (hr : TakePendingInterrupts req s = .error (.User ex) t) : t.events = entry.events := by
  have hOrd : ordinaryInterruptCaller kind virtual req.iesb_req before =
      AArch64_TakeException el rec before.regs._PC off entry := by
    rw [← ordinaryInterruptRoute_agrees kind virtual req.iesb_req supported]
    exact hRoute AArch64_TakeException
  simp only [hChosen, bind, EStateM.bind, hOrd] at hr
  cases hx : AArch64_TakeException el rec before.regs._PC off entry with
  | ok => rw [hx] at hr; cases hr
  | error e u =>
    rw [hx] at hr
    cases hr
    exact takeException_events _ _ _ _ _ _ hCtx hQuiet _ hx

/-- Every taken interrupt preserves the event log, including the HCR update on virtual SError. -/
theorem takePending_noDataV3 {s t : State} {req : InterruptReq} {ex : exception}
    (hExec : CycleExecReady s) (hInt : CycleInterruptEntryConfig s.regs)
    (hr : TakePendingInterrupts req s = .error (.User ex) t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  apply noDataV3_of_events_eq
  obtain ⟨step, _⟩ := (cycleExecReady_iff s).1 hExec
  obtain ⟨entryConfig, noNmi, noTme, ras⟩ := hInt
  obtain ⟨action, before, arm, same, result⟩ :=
    guardedInterruptHook s req step.user noNmi noTme
  have noRme : featureAt s.regs .FEAT_RME = false := entryConfig.2.2.2.2.1
  have user := userCtx_congr step.user same.1
  have halted : haltedAt before.regs = false := same.1 ▸ haltedAt_of_off step.off
  have ns : featureAt before.regs .FEAT_RME = false := same.1 ▸ noRme
  have tme : featureAt before.regs .FEAT_TME = false := same.1 ▸ noTme
  have beforeQuiet := Decode.catchQuiet_of_off s before step.off same
  have guard {route : BitVec 64 → BitVec 1} (h : VirtualGuard s route) : VirtualGuard before route := by
    unfold VirtualGuard at *
    have e2 := el2Enabled_congr s before same.1 step.user.noAArch32Above.2.2
    exact ⟨e2.trans h.1, by simpa only [same.1] using h.2.1, by simpa only [same.1] using h.2.2⟩
  have plainCtx {entry : State} {el : BitVec 2} (frame : Drive.Same before entry)
      (target : InterruptTarget entry el) : Iesb.EntryCtx el entry := by
    rcases target with ⟨higher, available, enabled⟩
    exact Decode.exceptionEntry_ctx_of_available entry entry (same_refl' entry)
      (userCtx_congr user frame.1) (frame.1 ▸ halted) (frame.1 ▸ ns) (frame.1 ▸ tme)
      el higher available enabled
  have plainQuiet {entry : State} (frame : Drive.Same before entry) : CatchQuiet entry := by
    unfold CatchQuiet at *; simpa only [frame.1] using beforeQuiet
  have firstLevel (entry : State) : InterruptTarget entry EL1 :=
    ⟨by decide, rfl, fun equal => by cases equal⟩
  cases arm with
  | quiet =>
    rw [result] at hr; cases hr
  | physicalIrq =>
    obtain ⟨entry, el, rec, frame, target, route⟩ := physicalIRQCut before user.el0 user.noAArch32Above.2.2
    have hCtx := plainCtx frame target
    exact (selectedInterrupt_log s before entry req .Exception_IRQ false el rec 0x80 (.inl rfl)
      result route hCtx (plainQuiet frame) hr).trans (frame.2.2.2.trans same.2.2.2)
  | physicalFiq =>
    obtain ⟨entry, el, rec, frame, target, route⟩ := physicalFIQCut before user.el0 user.noAArch32Above.2.2
    have hCtx := plainCtx frame target
    exact (selectedInterrupt_log s before entry req .Exception_FIQ false el rec 0x100 (.inr (.inl rfl))
      result route hCtx (plainQuiet frame) hr).trans (frame.2.2.2.trans same.2.2.2)
  | virtualIrq enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, frame, route⟩ := virtualIRQCut before user.el0 e2 tge routed
    have hCtx := plainCtx frame (firstLevel entry)
    exact (selectedInterrupt_log s before entry req .Exception_IRQ true EL1 rec 0x80 (.inl rfl)
      result route hCtx (plainQuiet frame) hr).trans (frame.2.2.2.trans same.2.2.2)
  | virtualFiq enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, frame, route⟩ := virtualFIQCut before user.el0 e2 tge routed
    have hCtx := plainCtx frame (firstLevel entry)
    exact (selectedInterrupt_log s before entry req .Exception_FIQ true EL1 rec 0x100 (.inr (.inl rfl))
      result route hCtx (plainQuiet frame) hr).trans (frame.2.2.2.trans same.2.2.2)
  | virtualSError enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, regs, logged, route⟩ :=
      virtualSErrorCut_log before user.el0 user.noAArch32Above (same.1 ▸ ras) e2 tge routed
    have entryUser : Debug.UserCtx entry := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [regs]
      · exact user.el0
      · exact user.aarch64
      · exact user.noAArch32Above
      · exact user.securityEncoding
      · exact user.aa64el0
      · exact user.pmuCounters
    have entryQuiet : CatchQuiet entry := by
      unfold CatchQuiet at *; rw [regs]; exact beforeQuiet
    have hCtx := Decode.exceptionEntry_ctx_of_halted entry entry (same_refl' entry) entryUser
      (by rw [regs]; exact halted) (by rw [regs]; exact ns) (by rw [regs]; exact tme)
      EL1 (.inl rfl) (fun equal => by cases equal)
    exact (selectedInterrupt_log s before entry req .Exception_SError true EL1 rec 0x180 (.inr (.inr rfl))
      result route hCtx entryQuiet hr).trans (logged.trans same.2.2.2)

end IsaWitness.Std.Cycle.Proof
end
