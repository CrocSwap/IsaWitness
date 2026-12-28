/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.S3CallSub
public import IsaWitness.Release.SvcOnly.CallRun
public import IsaWitness.Release.Export.ProfileCalls
public import IsaWitness.Release.Export.BranchCensus

@[expose] public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.InstructionFacts IsaWitness.Release.Export.Faults
open IsaWitness.Std.Forms.Branch

namespace IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

private theorem edscr_of_noHalt {s : State} (h : Debug.NoHaltConfig s) :
    _get_EDSCR_Type_HDE (Exception.edscrB s.regs) = 0#1 ∧
      (_get_EDSCR_Type_STATUS (Exception.edscrB s.regs) = 1#6 ∨
        _get_EDSCR_Type_STATUS (Exception.edscrB s.regs) = 2#6) := by
  obtain ⟨w, ans, hde, -, st⟩ := h.edscr
  obtain ⟨u, before, _⟩ := ans s ⟨rfl, rfl, rfl, rfl⟩
  have hr : EDSCR_read () s = .ok (Exception.edscrB s.regs) s := rfl
  rw [hr] at before
  have e := (EStateM.Result.ok.inj before).1
  subst e
  exact ⟨hde, st⟩

private theorem haltedAt_false_of_stepReady {s : State} (h : StepReady s) :
    haltedAt s.regs = false := by
  have st := (edscr_of_noHalt h.off.noHalt).2
  have eq : haltedAt s.regs =
      !(_get_EDSCR_Type_STATUS (Exception.edscrB s.regs) == 0b000001#6 ||
        _get_EDSCR_Type_STATUS (Exception.edscrB s.regs) == 0b000010#6) := rfl
  rw [eq]
  rcases st with st | st <;> rw [st] <;> decide

private theorem callHde_false_of_stepReady {s : State} (h : StepReady s) :
    callHde s.regs = false := by
  have hde := (edscr_of_noHalt h.off.noHalt).1
  have eq : callHde s.regs = (_get_EDSCR_Type_HDE (Exception.edscrB s.regs) != 0#1) := rfl
  rw [eq, hde]
  decide

theorem misc_nonSvcCalls {W : Footprint} {r : State} :
    NonSvcCalls W [.debug, .barrier, .failDsbTransaction, .gcsPush, .gcsPop,
      .defect .ldxpOverlap128] r := by
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | gcsPush v | gcsPop v _ =>
      have off : featureAt u.regs .FEAT_GCS = false := hi.1.1.2.1.1.1.2.2.2.2.2.2.2.1
      have disabled : gcsPushAt u.regs = false := by
        simp only [gcsPushAt, gcsSelected, off, Bool.false_and]
      have on : gcsPushAt u.regs = true := hq.scope
      exact absurd (disabled.symm.trans on) (by decide)
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | debug op =>
    have hst : StepReady u := hi.1.1.1.1
    cases op with
    | changeState t =>
      have h : haltedAt u.regs = true := hq.scope
      rw [haltedAt_false_of_stepReady hst] at h; cases h
    | haltInstruction =>
      have h : callHde u.regs = true := hq.scope
      rw [callHde_false_of_stepReady hst] at h; cases h
  | barrier b =>
    simp only [Call.run, PreSail.sail_barrier, PreSail.logEvent, modify, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, RunOK2]
    have h := IsaWitness.Cycle.Export.S3CallSub.callSub
    constructor
    · intro _; exact h.execInvW_same (s := u) rfl rfl rfl hi
    · intro hn; cases hn
  | failDsbTransaction =>
    have off : featureAt u.regs .FEAT_TME = false := hi.1.1.2.1.1.2.1
    have on : callInTransaction u.regs = true := hq.scope
    simp [callInTransaction, off] at on
  | defect _ => exact False.elim hq.1.1.1
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem profile_nonSvcCalls {f : Form} {w : FormWitness f} {r : State}
    (fp : CensusFpOK w) (has : CallKind.profile ∈ w.effects.calls) :
    NonSvcCalls (censusWritesFp w) [.profile] r := by
  intro α a u hk hi _
  cases a with
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | profile op =>
    obtain ⟨v, run, strong⟩ := IsaWitness.ModelIface.Step.S3Profile.Facts.profile_ok
      IsaWitness.Export.C2.cfgAtControlLocal fp.2.2.2.1 hi op (fun _ hl =>
        List.mem_insert_of_mem (List.mem_append_right _ (profile_mem_callWrites has hl)))
    rw [run]
    exact ⟨fun _ => strong, fun _ => strong.1.1⟩
  | _ => simp [Call.kind] at hk

end IsaWitness.Release.Export.SvcOnly
