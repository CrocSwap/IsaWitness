/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbtP
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! # `AArch64_Abort` hands off to exception entry without a model error (census abort / gpc rows)

`abort_handoff`: on a translation fault (`TranslationFaultShape`) at a user-level AArch64 state
without FEAT_NV2 (GB10:
`IsaWitness.Chip.GB10` data), `AArch64_Abort` behaves as `take_exception (some fault)` followed by
`AArch64_TakeException`, from a state with the same registers, memory, tags and events. Nothing
before the hand-off
fails: the debug and granule-protection branches are not taken, and the instruction / data abort
routing and syndrome
run. `AArch64_TakeException` is a census root of its own; this theorem says nothing about it.

Pieces: `instrAbortEntry` (the instruction-abort twin of `dataAbortEntryV21`), the `RQ` query facts,
and
`keeps_absyn` (`abortSyndrome_runs` with the generated frame `absyn_frame`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.StepRuntime IsaWitness.Std.Debug.Off IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Exception
set_option maxRecDepth 100000
set_option autoImplicit false

theorem keeps_of_run {α : Type} {x : SailM α} {s : State} {v : α} (h : x s = .ok v s) : Keeps x s v
    :=
  ⟨s, h, rfl, rfl, rfl, rfl⟩

theorem rq_feature (r : State) (f : Feature) : RQ r (IsFeatureImplemented f) (featureAt r.regs f) :=
    by
  intro t e
  refine keeps_of_run ?_
  rw [IsaWitness.Std.Exception.isFeatureImplemented_run, e.1]

theorem rq_nv2 (r : State) : RQ r (HaveNV2Ext ()) (featureAt r.regs .FEAT_NV2) := rq_feature r _
theorem rq_rme (r : State) : RQ r (HaveRME ()) (featureAt r.regs .FEAT_RME) := rq_feature r _
theorem rq_dfault (r : State) : RQ r (HaveDoubleFaultExt ()) (featureAt r.regs .FEAT_DoubleFault) :=
    rq_feature r _

theorem rq_isSecondStage (r : State) (fault : FaultRecord) (hf : TranslationFaultShape fault) :
    RQ r (IsSecondStage fault) false := by
  intro t _
  refine keeps_of_run ?_
  rcases hf.code with hc | hc | hc | hc | hc <;>
    simp (config := {decide := true}) [IsSecondStage, ArmFull.assert, PreSail.assert, hc, hf.stage1,
        bind,
      EStateM.bind, pure, EStateM.pure]

theorem rq_isExternalAbort (r : State) (fault : FaultRecord) (hf : TranslationFaultShape fault) :
    RQ r (IsExternalAbort__1 fault) false := by
  intro t _
  refine keeps_of_run ?_
  rcases hf.code with hc | hc | hc | hc | hc <;>
    simp (config := {decide := true}) [IsExternalAbort__1, IsExternalAbort, ArmFull.assert,
        PreSail.assert, hc, hf.noGpc, bind, EStateM.bind,
      pure, EStateM.pure]

open IsaWitness.Std.Regime in
theorem el2Enabled_congr (s t : State) (h : t.regs = s.regs) (h3 : featureAt s.regs .FEAT_AA32EL3 =
    false) :
    (el2Enabled t).1 = (el2Enabled s).1 := by
  have hk : ∀ (sec : Bool) (u : State), u.regs = s.regs → (elK EL3 sec u).1 = (true, false) := by
    intro sec u hu
    have : haveAArch32EL u.regs EL3 = false := by
      rw [hu]; simp (config := {decide := true}) [haveAArch32EL, h3]
    simp [elK, this]
  have hs : ∀ u : State, u.regs = s.regs → (isSecureBelowEL3 u).2.regs = s.regs := by
    intro u hu; unfold isSecureBelowEL3; split <;> (try split) <;> simp [bump_regs, hu]
  unfold el2Enabled isSecureEL2Enabled elUsing
  have hk1 : ∀ (sec : Bool) (n m : Nat) (u : State), u.regs = s.regs →
      (elK EL3 (isSecureBelowEL3 u).1 (bumpState n (bumpState m (isSecureBelowEL3 u).2))).1 = (true,
          false) :=
    fun sec n m u hu => hk _ _ (by simp only [bump_regs]; exact hs u hu)
  have ht : (bumpState 490 t).regs = s.regs := by simp [bump_regs, h]
  have hs' : (bumpState 490 s).regs = s.regs := bump_regs _ _
  by_cases a : haveEL s.regs EL2 <;> by_cases b : haveEL s.regs EL3 <;>
    by_cases c : (_get_SCRType_NS (scrGen s.regs) == 1#1) <;> by_cases d : featureAt s.regs
        .FEAT_SEL2 <;>
    simp [a, b, c, d, h, bump_regs, hk1 true 488 487 _ ht, hk1 true 488 487 _ hs']

theorem rq_el2Enabled (r : State) (h3 : featureAt r.regs .FEAT_AA32EL3 = false) :
    RQ r (EL2Enabled ()) (IsaWitness.Std.Regime.el2Enabled r).1 := by
  intro t e
  have fr := IsaWitness.Std.Translate.Proof.el2Enabled_frame t
  refine ⟨(IsaWitness.Std.Regime.el2Enabled t).2, ?_, fr.1, fr.2.1, fr.2.2.2.2.2.2, fr.2.2.1⟩
  rw [IsaWitness.Std.Regime.el2Enabled_run, el2Enabled_congr r t e.1 h3]

-- A run of `AArch64_AbortSyndrome` keeps registers, memory, tags and events.
source_projection_frame absyn_frame : fun (exc : Exception) (fault : FaultRecord) (va : BitVec 64)
    (tel : BitVec 2) =>
  AArch64_AbortSyndrome exc fault va tel using (fun s : State => (s.regs, s.mem, s.tags, s.events))

theorem keeps_absyn (exc : Exception) (fault : FaultRecord) (va : BitVec 64) (tel : BitVec 2) (t :
    State)
    (hu : Debug.UserCtx t) (hf : TranslationFaultShape fault) :
    ∃ rec, Keeps (AArch64_AbortSyndrome exc fault va tel) t rec := by
  obtain ⟨rec, u, h⟩ := abortSyndrome_runs exc fault va tel t hu hf
  have hp := absyn_frame exc fault va tel t
  rw [h] at hp
  simp only [Kit.Core.ObservationFrame.stateOf] at hp
  exact ⟨rec, u, h, congrArg (·.1) hp, congrArg (·.2.1) hp, congrArg (·.2.2.1) hp, congrArg
      (·.2.2.2) hp⟩

theorem userCtx_congr {s t : State} (h : Debug.UserCtx s) (e : t.regs = s.regs) : Debug.UserCtx t :=
    by
  obtain ⟨a, b, c, d, f, g⟩ := h
  exact ⟨e ▸ a, e ▸ b, e ▸ c, e ▸ d, e ▸ f, e ▸ g⟩

set_option hygiene false in
local macro "wsimp" : tactic =>
    `(tactic| (try simp (config := { decide := true }) only [ite_true, ite_false,
  Bool.false_eq_true, pure_bind, bind_assoc, Bool.true_and, Bool.false_and, Bool.and_true,
      Bool.and_false, Bool.or_true,
  Bool.or_false, Bool.true_or, Bool.false_or, hEL, hcr_tge_beq, htg, hgpf, EL0, EL1, EL2, EL3,
      abortTarget,
  show (GPCF.GPCF_None == GPCF.GPCF_Fail) = false from rfl]))

set_option hygiene false in
local macro "kstep" : tactic => `(tactic| first
  | with_reducible exact keeps_pure _ _
  | with_reducible refine kr (by assumption) hE2 fun _ _ => ?_
  | with_reducible refine kr (by assumption) hS2 fun _ _ => ?_
  | with_reducible refine kr (by assumption) hRME fun _ _ => ?_
  | with_reducible refine kr (by assumption) hEA fun _ _ => ?_
  | with_reducible refine kr (by assumption) (rq_read_pstate s) fun _ _ => ?_
  | with_reducible refine kr (by assumption) (rq_read_hcr s) fun _ _ => ?_)

set_option maxHeartbeats 400000 in
/-- The instruction-abort twin of `dataAbortEntryV21`: a non-external, non-GPC abort from EL0 / EL1
hands off to
`AArch64_TakeException` at the routed level, with no model error before. -/
theorem instrAbortEntry (va : BitVec 64) (fault : FaultRecord) (s : State) (el2 s2 rme df : Bool)
    (hgpf : fault.gpcf.gpf = .GPCF_None) (hel : s.regs.PSTATE.EL = 0#2 ∨ s.regs.PSTATE.EL = 1#2)
    (hAE : fault.statuscode ≠ .Fault_AsyncExternal)
    (hEA : RQ s (IsExternalAbort__1 fault) false) (hDF : RQ s (HaveDoubleFaultExt ()) df)
    (hRME : RQ s (HaveRME ()) rme) (hE2 : RQ s (EL2Enabled ()) el2) (hS2 : RQ s (IsSecondStage
        fault) s2)
    (hAS : ∀ t, Same s t → ∃ rec, Keeps (AArch64_AbortSyndrome .Exception_InstructionAbort fault va
        (abortTarget el2 ((Register.HCR_EL2.get s.regs).getLsbD 27) s2)) t rec) :
    Lead (AArch64_InstructionAbort va fault) s (fun Y => ∃ (rec : ExceptionRecord) (u : State),
      Same s u ∧ Keeps (AArch64_AbortSyndrome .Exception_InstructionAbort fault va
        (abortTarget el2 ((Register.HCR_EL2.get s.regs).getLsbD 27) s2)) u rec ∧
      Y = (take_exception (some fault) >>= fun _ =>
        AArch64_TakeException (abortTarget el2 ((Register.HCR_EL2.get s.regs).getLsbD 27) s2) rec
            s.regs._PC 0)) := by
  generalize htg : (Register.HCR_EL2.get s.regs).getLsbD 27 = tge at hAS ⊢
  unfold AArch64_InstructionAbort
  refine lr_ex (same_refl' s) (draw_ex 875 _ (fun l t => ⟨_, rfl⟩) s) fun _ t1 e1 => ?_
  refine lr e1 hDF fun t2 e2 => ?_
  have hae : (fault.statuscode != Fault.Fault_AsyncExternal) = true := by
    have : (fault.statuscode == Fault.Fault_AsyncExternal) = false := by
      cases h : fault.statuscode <;> simp_all (config := {decide := true})
    simp [bne, this]
  cases df <;> simp only [ite_true, ite_false, Bool.false_eq_true, ArmFull.assert, PreSail.assert,
      hae, pure_bind]
  all_goals
    refine lr_ex e2 (draw_ex 876 _ (fun l t => ⟨_, rfl⟩) t2) fun _ t3 e3 => ?_
    refine lr e3 hEA fun t4 e4 => ?_
    simp only [Bool.false_eq_true, ite_false]
    refine lr_keep e4 (v := abortTarget el2 tge s2) ?_ fun t5 e5 => ?_
    · rcases hel with hEL | hEL
      all_goals
        cases el2
        · repeat (wsimp; kstep)
        · cases tge
          · cases s2 <;> repeat (wsimp; kstep)
          · repeat (wsimp; kstep)
    refine lr_keep e5 (thisInstrAddr_keeps t5) fun t6 e6 => ?_
    have hpc : t5.regs._PC = s.regs._PC := by rw [e5.1]
    rw [hpc]
    refine lr_ex e6 (draw_ex 877 _ (fun l t => ⟨_, rfl⟩) t6) fun _ t7 e7 => ?_
    refine lr (v := false) e7 (fun t et => kr et hEA fun u _ => by
      simp only [Bool.false_eq_true, ite_false]; exact keeps_pure _ _) fun t8 e8 => ?_
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨rec, hrec⟩ := hAS t8 e8
    refine lr_keep e8 hrec fun t9 e9 => ?_
    exact lead_refl _ _ _ ⟨rec, t8, e8, hrec, rfl⟩

theorem rq_isDebugException (r : State) (fault : FaultRecord) (hf : TranslationFaultShape fault) :
    RQ r (IsDebugException fault) false := by
  intro t _
  refine keeps_of_run ?_
  rcases hf.code with hc | hc | hc | hc | hc <;>
    simp (config := {decide := true}) [IsDebugException, ArmFull.assert, PreSail.assert, hc, bind,
      EStateM.bind, pure, EStateM.pure]

theorem lead_mono {X : SailM Unit} {s : State} {P Q : SailM Unit → Prop} (h : Lead X s P)
    (hq : ∀ Y, P Y → Q Y) : Lead X s Q := by
  obtain ⟨Y, s', hp, hs, hx⟩ := h
  exact ⟨Y, s', hq Y hp, hs, hx⟩

/-- **Abort hand-off (census basis, abort / gpc rows).** On a translation fault at a user-level
AArch64 state (no
FEAT_NV2, as on GB10), `AArch64_Abort` runs without a model error up to its hand-off: it behaves as
`take_exception (some fault)` followed by `AArch64_TakeException` (a census root of its own) at a
state with the
same registers, memory, tags and events. The granule-protection branch is not taken (`gpf =
GPCF_None`). -/
theorem abort_handoff (va : BitVec 64) (fault : FaultRecord) (s : State) (hu : Debug.UserCtx s)
    (hf : TranslationFaultShape fault) (hnv2 : featureAt s.regs .FEAT_NV2 = false) :
    Lead (AArch64_Abort va fault) s (fun Y => ∃ (el : BitVec 2) (rec : ExceptionRecord),
      Y = (take_exception (some fault) >>= fun _ => AArch64_TakeException el rec s.regs._PC 0)) :=
          by
  unfold AArch64_Abort
  refine lr (same_refl' s) (rq_isDebugException s fault hf) fun t1 e1 => ?_
  have hu1 : Debug.UserCtx t1 := userCtx_congr hu e1.1
  have hg : (fault.gpcf.gpf != GPCF.GPCF_None) = false := by rw [hf.noGpc]; rfl
  simp only [Bool.false_eq_true, ite_false, hg, pure_bind]
  have hpc : t1.regs._PC = s.regs._PC := by rw [e1.1]
  have hel : t1.regs.PSTATE.EL = 0#2 ∨ t1.regs.PSTATE.EL = 1#2 := Or.inl hu1.el0
  have h3 : featureAt t1.regs .FEAT_AA32EL3 = false := hu1.noAArch32Above.2.2
  split
  · refine lead_mono (instrAbortEntry va fault t1 _ false _ _ hf.noGpc hel ?_ (rq_isExternalAbort t1
      fault hf)
      (rq_dfault t1) (rq_rme t1) (rq_el2Enabled t1 h3) (rq_isSecondStage t1 fault hf)
      (fun t e => keeps_absyn _ _ _ _ t (userCtx_congr hu1 e.1) hf)) ?_
    · rcases hf.code with hc | hc | hc | hc | hc <;> rw [hc] <;> intro h <;> cases h
    · rintro Y ⟨rec, u, -, -, rfl⟩
      exact ⟨_, rec, by rw [hpc]⟩
  · have hn : RQ t1 (HaveNV2Ext ()) false := by
      have := rq_nv2 t1; rwa [show featureAt t1.regs .FEAT_NV2 = false by rw [e1.1]; exact hnv2]
          at this
    refine lead_mono (dataAbortEntryV21 va fault t1 _ false _ hf.noGpc hel (rq_isExternalAbort t1
        fault hf) hn
      (rq_rme t1) (rq_el2Enabled t1 h3) (rq_isSecondStage t1 fault hf)
      (fun t e => keeps_absyn _ _ _ _ t (userCtx_congr hu1 e.1) hf)) ?_
    rintro Y ⟨rec, u, -, -, rfl⟩
    exact ⟨_, rec, by rw [hpc]⟩

end IsaWitness.Std.Exception
