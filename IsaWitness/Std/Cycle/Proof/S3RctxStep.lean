/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3EsbHint
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3EsbHint
import all IsaWitness.Std.Cycle.Proof.S3EsbStep
import Lean
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import IsaWitness.Std.Model.EndOfDecode
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Arch.Translate.Internal.Run

/-!
# S3: `AArch64_RestrictPrediction` at EL0 (stepper and prediction-restriction lemma)

At an EL0 strong state, `AArch64_RestrictPrediction val r` writes nothing: every path either returns, or leaves
through `EndOfInstruction` (`Error_ExceptionTaken` with no exception entry), and either way moves only occurrence
counters. The four RCTX system operations (CFP/CPP/DVP/COSP) reach it after `X_read`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

open IsaWitness.Std.Translate.Proof (Frame Frame.refl Frame.trans frame_bump)

variable {W : Footprint} {sX : IsaWitness.Std.State}

/-- Runs to `.ok`, or to the `EndOfInstruction` exit, moving only occurrence counters. -/
private def EQ (W : Footprint) (sX : IsaWitness.Std.State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → ∃ t,
    ((∃ v, m s = .ok v t) ∨ m s = .error (.User (.Error_ExceptionTaken ())) t) ∧ Frame s t

private theorem eq_of_dq {α : Type} {m : SailM α} (h : DQ W sX m) : EQ W sX m := fun s hs => by
  obtain ⟨v, t, hr, hf⟩ := h s hs
  exact ⟨t, Or.inl ⟨v, hr⟩, hf⟩

private theorem eq_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : EQ W sX m) (hk : ∀ v, EQ W sX (k v)) : EQ W sX (m >>= k) := fun s hs => by
  obtain ⟨t, hr, hf⟩ := hm s hs
  rcases hr with ⟨v, hv⟩ | he
  · obtain ⟨t2, hr2, hf2⟩ := hk v t (execInvW_frame hf hs)
    exact ⟨t2, by rw [IsaWitness.Std.Regime.bind_okS hv]; exact hr2, hf.trans hf2⟩
  · refine ⟨t, Or.inr ?_, hf⟩
    change EStateM.bind m k s = _
    simp only [EStateM.bind, he]

private theorem eq_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (h1 : EQ W sX a) (h2 : EQ W sX b) : EQ W sX (if c then a else b) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1
  · rw [if_neg hc]; exact h2

private theorem eq_endOfInstr : EQ W sX (EndOfInstruction ()) :=
  fun s _ => ⟨s, Or.inr rfl, Frame.refl s⟩

/-! ## Queries on the path -/

private theorem dq_pick {α : Type} (l : ChoiceLabel) (a : α) (xs : List α) :
    DQ W sX (internal_pick_at l (a :: xs) : SailM α) := fun s _ => ⟨_, s, rfl, Frame.refl s⟩

private theorem dq_apply {α : Type} {m : SailM α} {s t : IsaWitness.Std.State} (hm : DQ W sX m)
    (ht : ExecInvW W sX t) (hf : Frame s t) : ∃ v t2, m t = .ok v t2 ∧ Frame s t2 := by
  obtain ⟨v, t2, hr, hf2⟩ := hm t ht
  exact ⟨v, t2, hr, hf.trans hf2⟩

private theorem rq_elUsing (el : BitVec 2) (hne : el ≠ EL0) :
    RQ W sX (fun _ => false) (ELUsingAArch32 el) := fun s hs => by
  have hU := ((cycleExecReady_iff s).1 hs.1.1.1).1.user
  refine ⟨_, ?_, IsaWitness.Std.Translate.Proof.elUsing_frame el s⟩
  rw [Regime.elUsing_run el s hne, Regime.elUsing_false el s hU.noAArch32Above hne]

private theorem dq_bind_elUsing {β : Type} (el : BitVec 2) (hne : el ≠ EL0) {k : Bool → SailM β}
    (hk : DQ W sX (k false)) : DQ W sX (ELUsingAArch32 el >>= k) := fun s hs => by
  obtain ⟨t, hr, hf⟩ := rq_elUsing (W := W) (sX := sX) el hne s hs
  obtain ⟨v2, t2, hr2, hf2⟩ := hk t (execInvW_frame hf hs)
  exact ⟨v2, t2, by rw [IsaWitness.Std.Regime.bind_okS hr, hr2], hf.trans hf2⟩

private theorem dq_haveRME : DQ W sX (HaveRME ()) := dq_of_rq (rq_feat _)

private theorem dq_targetSec (ns nse : BitVec 1) : DQ W sX (TargetSecurityState ns nse) := fun s hs => by
  have hU := ((cycleExecReady_iff s).1 hs.1.1.1).1.user
  have hrme := ((cycleExecReady_iff s).1 hs.1.1.1).2.1
  have hel : (Register.PSTATE.get s.regs).EL = EL0 := el0_of_execInvW hs
  obtain ⟨v, t, hr, hf⟩ := secState_ok EL0 s hrme hU.noAArch32Above hU.aa64el0 (fun h => absurd h (by decide))
  unfold TargetSecurityState
  rw [IsaWitness.Std.Regime.bind_okS (PreSail.readReg_apply _ s), hel, IsaWitness.Std.Regime.bind_okS hr]
  refine dq_apply ?_ (execInvW_frame hf hs) hf
  repeat' (first
    | exact dq_occ _ | exact dq_haveRME | exact dq_pick _ _ _ | exact dq_of_rq (rq_pure _)
    | (unfold undefined_SecurityState) | apply dq_bind | apply dq_ite | split | intro _)

private theorem dq_ite' {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (h1 : c → DQ W sX a) (h2 : ¬c → DQ W sX b) : DQ W sX (if c then a else b) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

attribute [local irreducible] DQ EQ

/-- One step on a `DQ` goal: the local heads of this file, else `dqStep` (head-dispatched, no trial `exact`s). -/
meta def rcStep (g : Lean.MVarId) : Lean.Elab.Tactic.TacticM (List Lean.MVarId) := g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  if ty.isForall then return [(← g.intro1).2]
  if esbHead ty == "EQ" then
    let m := ty.getAppArgs.back!.consumeMData
    if !(m.find? fun e => e.isConstOf ``EndOfInstruction).isSome then
      return ← esbGo g (← `(tactic| apply eq_of_dq))
    match esbHead m with
    | "bind" => return ← esbGo g (← `(tactic| apply eq_bind))
    | "ite" => return ← esbGo g (← `(tactic| apply eq_ite))
    | "EndOfInstruction" => return ← esbGo g (← `(tactic| exact eq_endOfInstr))
    | _ => return ← esbGo g (← `(tactic| apply eq_of_dq))
  if esbHead ty == "DQ" then
    let m := ty.getAppArgs.back!.consumeMData
    match esbHead m with
    | "internal_pick_at" => return ← esbGo g (← `(tactic| exact dq_pick _ _ _))
    | "HaveRME" => return ← esbGo g (← `(tactic| exact dq_haveRME))
    | "TargetSecurityState" => return ← esbGo g (← `(tactic| exact dq_targetSec _ _))
    | "ELUsingAArch32" => return ← esbGo g (← `(tactic| exact dq_of_rq (rq_elUsing _ (by decide))))
    | "bind" =>
      if esbHead m.getAppArgs[4]! == "ELUsingAArch32" then
        return ← esbGo g (← `(tactic| apply dq_bind_elUsing _ (by decide)))
    | "ite" =>
      return ← esbGo g (← `(tactic| first
        | refine dq_ite' (fun h => absurd h (by decide)) fun _ => ?_
        | apply dq_ite))
    | _ => pure ()
  dqStep g

elab "dq_rp" : tactic => esbAll rcStep

private theorem dq_execCntxt (l : ChoiceLabel) : DQ W sX (undefined_ExecutionCntxt l ()) := by
  unfold undefined_ExecutionCntxt; dq_rp

private theorem dq_elIsInHost (el : BitVec 2) : DQ W sX (ELIsInHost el) := by
  unfold ELIsInHost
  apply dq_bind
  · dq_rp
  intro w2
  refine dq_ite' (fun _ => dq_of_rq (rq_pure _)) fun _ => ?_
  refine dq_ite' (fun _ => dq_of_rq (rq_pure _)) fun h3 => ?_
  refine dq_ite' (fun _ => by dq_rp) fun h2 => ?_
  refine dq_ite' (fun _ => dq_of_rq (rq_pure _)) fun h1 => ?_
  refine dq_ite' (fun _ => by dq_rp) fun h0 => ?_
  exfalso
  rcases Regime.bit2_cases el with rfl | rfl | rfl | rfl <;> revert h3 h2 h1 h0 <;> decide

private theorem dq_vmid : DQ W sX (VMID_read ()) := by unfold VMID_read; dq_rp
private theorem dq_asid : DQ W sX (ASID_read ()) := by
  unfold ASID_read
  apply dq_bind
  · dq_rp
  intro w5
  apply dq_ite
  · dq_rp
  apply dq_bind_elUsing EL1 (by decide)
  refine dq_ite' (fun _ => by dq_rp) fun h => (h rfl).elim

/-- `rcStep` plus this file's call-level leaves (proved above). -/
meta def rcStep2 (g : Lean.MVarId) : Lean.Elab.Tactic.TacticM (List Lean.MVarId) := g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  if esbHead ty == "DQ" then
    let m := ty.getAppArgs.back!.consumeMData
    match esbHead m with
    | "undefined_ExecutionCntxt" => return ← esbGo g (← `(tactic| exact dq_execCntxt _))
    | "ELIsInHost" => return ← esbGo g (← `(tactic| exact dq_elIsInHost _))
    | "VMID_read" => return ← esbGo g (← `(tactic| exact dq_vmid))
    | "ASID_read" => return ← esbGo g (← `(tactic| exact dq_asid))
    | _ => pure ()
  rcStep g

elab "rc_eq" : tactic => esbAll rcStep2

/-- `AArch64_RestrictPrediction` at EL0: `.ok` or the `EndOfInstruction` exit, writing nothing. -/
private theorem eq_restrictPrediction (val : BitVec 64) (r : RestrictType) :
    EQ W sX (AArch64_RestrictPrediction val r) := by
  unfold AArch64_RestrictPrediction
  simp only []
  rc_eq


end
end IsaWitness.Std.Cycle.Proof
