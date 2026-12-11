/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3EsbHint
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3EsbHint
import all IsaWitness.Std.Cycle.Proof.S3EsbStep
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Run
import IsaWitness.Std.Model.EndOfDecode
import all IsaWitness.Std.Arch.Translate.Internal.Run
import IsaWitness.Std.Cycle.Proof.S3EsbPoll
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME

/-!
# S3: the `ESB` hint at EL0 under the ESB-scoped field

With `PSTATE.A = 0`, no active virtual ESB (`¬(EL2 enabled ∧ TGE = 0 ∧ AMO = 1 ∧ VSE = 1)`) and `EDSCR.INTdis = 0b00`,
the `ESB` hint writes nothing: the physical SError is unmasked (so no `DISR` write), the virtual ESB finds no pending
virtual SError (so no `VDISR` write or `HCR_EL2.VSE` clear), and the closing SError poll takes nothing.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

open IsaWitness.Std.Translate.Proof (Frame Frame.refl Frame.trans frame_bump)

/-- The ESB-scoped field's virtual-ESB condition (decision 25), spelled out. -/
private def vEsbActiveB (r : Regs) : Bool :=
  SimdAccess.el2At r && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) == 0#1 &&
    _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get r) == 1#1 && _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get r) == 1#1

variable {W : Footprint} {sX : IsaWitness.Std.State}

/-! ## `EDSCR.INTdis` through the external EDSCR view -/

private theorem intdis_upd (x : BitVec 32) (y : BitVec (30 - 29 + 1)) :
    _get_EDSCR_Type_INTdis (Sail.BitVec.updateSubrange x 30 29 y) = _get_EDSCR_Type_INTdis x := by
  unfold _get_EDSCR_Type_INTdis Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange' Sail.BitVec.extractLsb
  ext i hi
  first
  | (simp [BitVec.extractLsb]; omega)
  | (simp [BitVec.extractLsb]; rcases i with _ | _ | i <;> simp_all <;> omega)
  | (simp [BitVec.extractLsb, BitVec.getElem_extractLsb', BitVec.getElem_setWidth, BitVec.getElem_shiftLeft]
     rcases i with _ | _ | i <;> simp_all <;> omega)

private theorem intdis_edscrB (r : Regs) :
    _get_EDSCR_Type_INTdis (Exception.edscrB r) = _get_EDSCR_Type_INTdis (Register._EDSCR.get r) := by
  unfold Exception.edscrB
  exact intdis_upd _ _

/-! ## The virtual ESB operation -/

private theorem dq_edid1 : DQ W sX (ExternalDebugInterruptsDisabled EL1) := fun s hs =>
  edid_ok EL1 s hs ((cycleExecReady_iff s).1 hs.1.1.1).2.1 (fun h => absurd h (by decide))

private theorem pq_bind_assert {β : Type} {P : Regs → Prop} {Q : Regs → β → Prop} (c : Bool) (msg : String)
    {k : Unit → SailM β} (hc : ∀ s, ExecInvW W sX s → P s.regs → c = true) (hk : PQ W sX P Q (k ())) :
    PQ W sX P Q (ArmFull.assert c msg >>= k) := fun s hs hP => by
  cases hc s hs hP
  exact hk s hs hP

macro "pq_stepV" : tactic => `(tactic| (first
  | (apply pq_pure; intro _ _; trivial)
  | (apply pq_absurd; intro s hs hP; have : (Register.PSTATE.get s.regs).EL = EL0 := el0_of_execInvW hs; simp_all (config := { decide := true }) [vEsbActiveB, EL0, EL1]; done)
  | (apply pq_bind; (case hm => rq_solve; done))
  | (with_reducible apply pq_bindD; (case hm => with_reducible exact dq_edid1))
  | (with_reducible apply pq_bind_assert; (case hc => (intro s hs hP; have : (Register.PSTATE.get s.regs).EL = EL0 := el0_of_execInvW hs; simp_all [EL0, EL1]; done)))
  | pq_stepI))

set_option maxHeartbeats 400000 in
private theorem pq_vesb :
    PQ W sX (fun r => vEsbActiveB r = false ∧ SimdAccess.el2At r = true) (fun _ _ => True)
      (AArch64_vESBOperation ()) := by
  unfold AArch64_vESBOperation
  apply pq_bind (hm := by rq_solve); intro v4
  apply pq_bind_assert
  · intro s hs hP
    have : (Register.PSTATE.get s.regs).EL = EL0 := el0_of_execInvW hs
    obtain ⟨⟨_, he⟩, hv⟩ := hP
    subst hv; simp [he]; exact Or.inl this
  apply pq_bind (hm := by rq_solve); intro en
  apply pq_bind (hm := by rq_solve); intro pend
  apply pq_bind_assoc
  apply pq_bind (hm := by rq_solve); intro hlt
  apply pq_bind_ite
  all_goals intro _
  all_goals first
    | apply pq_bindD (hm := dq_edid1)
    | apply pq_bind (hm := by rq_solve)
  all_goals intro vi
  all_goals apply pq_bindD (hm := dq_ite (dq_of_rq (rq_pure _)) (dq_of_rq (by rq_solve)))
  all_goals intro vm
  all_goals apply pq_ite
  all_goals intro hc
  all_goals first
    | (apply pq_pure; intro _ _; trivial)
    | (apply pq_absurd; intro s hs hP
       simp only [vEsbActiveB] at hP
       generalize (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 0#1) = bT at hP
       generalize (_get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) == 1#1) = bA at hP
       generalize (_get_HCR_EL2_Type_VSE (Register.HCR_EL2.get s.regs) == 1#1) = bV at hP
       generalize SimdAccess.el2At s.regs = bE at hP
       revert hc hP
       cases bT <;> cases bA <;> cases bV <;> cases bE <;>
         (simp only [and_imp]; intros; subst_vars; simp_all)
       done)

/-! ## The closing SError poll -/

private theorem cfg_parts {r : Regs} (h : CycleInterruptEntryConfig r) :
    featureAt r .FEAT_NMI = false ∧ featureAt r .FEAT_TME = false := by
  unfold CycleInterruptEntryConfig at h
  exact ⟨h.2.1, h.2.2.1⟩

private theorem tail_same (s : IsaWitness.Std.State) (hs : ExecInvW W sX s)
    (hCfg : CycleInterruptEntryConfig s.regs) (hV : vEsbActiveB s.regs = false) :
    ∃ t, TakeUnmaskedSErrorInterrupts () s = .ok () t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  unfold TakeUnmaskedSErrorInterrupts
  obtain ⟨req, s1, h1, f1⟩ : ∃ v t,
      (do let l ← PreSail.occLabel 2881; undefined_InterruptReq l () : SailM InterruptReq) s = .ok v t ∧ Frame s t :=
    ⟨_, _, rfl, frame_bump 2881 s⟩
  rw [Regime.bind_okS h1]
  have hs1 := execInvW_frame f1 hs
  have user := ((cycleExecReady_iff _).1 hs1.1.1.1).1.user
  have key : ∀ R : InterruptReq, R.take_IRQ = false → R.take_FIQ = false → R.take_vIRQ = false →
      R.take_vFIQ = false → ∃ t, (TakePendingInterrupts R >>= fun _ => (pure () : SailM Unit)) s1 = .ok () t ∧
        IsaWitness.Std.Exception.Drive.Same s1 t := by
    intro R a b c d
    obtain ⟨t, h, sm⟩ := Exception.serrorPoll_quiet s1 R user (f1.1 ▸ (cfg_parts hCfg).1)
      (f1.1 ▸ (cfg_parts hCfg).2) a b c d
      (by rw [f1.1]; exact hV)
    exact ⟨t, by rw [Regime.bind_okS h]; rfl, sm⟩
  exact Exists.imp (fun t ht => ⟨ht.1, ht.2.1.trans f1.1, ht.2.2.1.trans f1.2.1, ht.2.2.2.1.trans f1.2.2.2.2.2.2⟩)
    (key _ (by rfl) (by rfl) (by rfl) (by rfl))

/-! ## The `ESB` hint -/

private theorem pq_run {P : Regs → Prop} {Q : Regs → Unit → Prop} {m : SailM Unit} (h : PQ W sX P Q m)
    {s : IsaWitness.Std.State} (hs : ExecInvW W sX s) (hP : P s.regs) : ∃ t, m s = .ok () t ∧ Frame s t := by
  obtain ⟨⟨⟩, t, h1, h2, -⟩ := h s hs hP
  exact ⟨t, h1, h2⟩

private theorem bind_seq_split {B : SailM Bool} {C : Bool → SailM Unit} {T : SailM Unit} :
    (B >>= fun w => C w >>= fun _ => T) = ((B >>= C) >>= fun _ => T) := by
  rw [bind_assoc]

/-- A unit-valued run from strong states satisfying `P`, keeping registers, memory and tags. -/
private def RS (W : Footprint) (sX : IsaWitness.Std.State) (P : Regs → Prop) (m : SailM Unit) : Prop :=
  ∀ s, ExecInvW W sX s → P s.regs → ∃ t, m s = .ok () t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

private theorem rs_run {P : Regs → Prop} {m : SailM Unit} (h : RS W sX P m) {s : IsaWitness.Std.State}
    (hs : ExecInvW W sX s) (hP : P s.regs) :
    ∃ t, m s = .ok () t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := h s hs hP

private theorem rs_mono {P P' : Regs → Prop} {m : SailM Unit} (hP : ∀ r, P' r → P r) (h : RS W sX P m) :
    RS W sX P' m := fun s hs h' => h s hs (hP _ h')

private theorem rs_bind_rq {α : Type} {P : Regs → Prop} {f : Regs → α} {m : SailM α} {k : α → SailM Unit}
    (hm : RQ W sX f m) (hk : ∀ v, RS W sX (fun r => P r ∧ f r = v) (k v)) : RS W sX P (m >>= k) :=
  fun s hs hP => by
    obtain ⟨t, hrun, hf⟩ := hm s hs
    obtain ⟨t2, h2, r2, m2, g2⟩ := hk (f s.regs) t (execInvW_frame hf hs) ⟨hf.1 ▸ hP, by rw [hf.1]⟩
    exact ⟨t2, by rw [Regime.bind_okS hrun, h2], r2.trans hf.1, m2.trans hf.2.1, g2.trans hf.2.2.2.2.2.2⟩

private theorem rs_bind_pq {α : Type} {P P' : Regs → Prop} {Q : Regs → α → Prop} {m : SailM α}
    {k : α → SailM Unit} (hm : PQ W sX P' Q m) (hk : ∀ v, RS W sX P (k v)) (hP : ∀ r, P' r → P r) :
    RS W sX P' (m >>= k) := fun s hs hP' => by
  obtain ⟨v, t, hrun, hf, -⟩ := hm s hs hP'
  obtain ⟨t2, h2, r2, m2, g2⟩ := hk v t (execInvW_frame hf hs) (hf.1 ▸ hP _ hP')
  exact ⟨t2, by rw [Regime.bind_okS hrun, h2], r2.trans hf.1, m2.trans hf.2.1, g2.trans hf.2.2.2.2.2.2⟩

private theorem rs_ite {P : Regs → Prop} (c : Bool) {a b : SailM Unit}
    (h1 : c = true → RS W sX P a) (h2 : c = false → RS W sX P b) : RS W sX P (if c then a else b) := by
  cases c
  · exact h2 rfl
  · exact h1 rfl

private theorem rs_take :
    RS W sX (fun r => vEsbActiveB r = false ∧ CycleInterruptEntryConfig r) (TakeUnmaskedSErrorInterrupts ()) :=
  fun s hs hP => tail_same s hs hP.2 hP.1

/-- The `ESB` hint at an EL0 strong state under the ESB-scoped field changes no register, memory or tag. -/
theorem esb_hint_run {u : IsaWitness.Std.State} (hI : ExecInvW W sX u) (hCfg : CycleInterruptEntryConfig u.regs)
    (hA : (Register.PSTATE.get u.regs).A = 0#1)
    (hV : (SimdAccess.el2At u.regs && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 0#1 &&
      _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get u.regs) == 1#1 &&
      _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get u.regs) == 1#1) = false)
    (hInt : _get_EDSCR_Type_INTdis (Register._EDSCR.get u.regs) = 0#2) :
    ∃ t, execute_aarch64_instrs_system_hints .SystemHintOp_ESB u = .ok () t ∧
      t.regs = u.regs ∧ t.mem = u.mem ∧ t.tags = u.tags := by
  have hInt' : _get_EDSCR_Type_INTdis (Exception.edscrB u.regs) = 0#2 := by rw [intdis_edscrB]; exact hInt
  have hTme : HaveTME () u = .ok false u := by
    unfold HaveTME; rw [Exception.isFeatureImplemented_run, (cfg_parts hCfg).2]
  unfold execute_aarch64_instrs_system_hints
  simp only [bind_assoc]
  rw [Regime.bind_okS hTme]
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  obtain ⟨t1, h1, f1⟩ := esbOp_frame u hI hA hInt'
  rw [Regime.bind_okS h1]
  have hs1 := execInvW_frame f1 hI
  refine Exists.imp (fun t ht => ⟨ht.1, ht.2.1.trans f1.1, ht.2.2.1.trans f1.2.1,
    by first | trivial | exact ht.2.2.2.trans f1.2.2.2.2.2.2⟩) (rs_run ?_ hs1 (P := fun r => vEsbActiveB r = false ∧
      CycleInterruptEntryConfig r) ⟨f1.1 ▸ hV, f1.1 ▸ hCfg⟩)
  apply rs_bind_rq (hm := by rq_solve); intro x
  apply rs_bind_rq (hm := by rq_solve); intro w7
  apply rs_ite
  · intro hw
    apply rs_bind_pq (P := fun r => vEsbActiveB r = false ∧ CycleInterruptEntryConfig r) (Q := fun _ _ => True)
    case hP => intro r hP; exact hP.1.1
    case hk => intro _; exact rs_take
    case hm =>
        intro s hs hP
        have hEL : (Register.PSTATE.get s.regs).EL = EL0 := el0_of_execInvW hs
        obtain ⟨⟨⟨hVs, hc⟩, hx⟩, hrel⟩ := hP
        subst hw hx
        refine pq_vesb s hs ⟨hVs, ?_⟩
        simp_all [EL0, EL1]
  · intro _
    exact rs_mono (fun r hP => hP.1.1) rs_take

/-- **Gap 12T, `hint ESB` row**: under the ESB-scoped field (decision 25) at the call state. -/
theorem hintEsbCall_runOK2 {u : IsaWitness.Std.State} (hI : ExecInvW W sX u)
    (hCfg : CycleInterruptEntryConfig u.regs) (hA : (Register.PSTATE.get u.regs).A = 0#1)
    (hV : (SimdAccess.el2At u.regs && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 0#1 &&
      _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get u.regs) == 1#1 &&
      _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get u.regs) == 1#1) = false)
    (hInt : _get_EDSCR_Type_INTdis (Register._EDSCR.get u.regs) = 0#2) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.hint .SystemHintOp_ESB)).run u) := by
  obtain ⟨t, h, hr, hm, ht⟩ := esb_hint_run hI hCfg hA hV hInt
  have hrun : (Call.userSys (.hint .SystemHintOp_ESB)).run u = .ok () t := h
  rw [hrun]
  exact execW_same hr hm ht hI.1.1

/-! ## Satisfiability: the pilot state meets every premise, and the hint succeeds -/

private theorem witRegs_feat_ras' : featureAt witRegs .FEAT_RAS = true := by
  rw [witFeats_get _ (by decide)]; decide

theorem s3_esbHint_sat :
    ∃ (W : Footprint) (sX u : IsaWitness.Std.State),
      ExecInvW W sX u ∧ CycleInterruptEntryConfig u.regs ∧ (Register.PSTATE.get u.regs).A = 0#1 ∧
      (SimdAccess.el2At u.regs && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 0#1 &&
        _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get u.regs) == 1#1 &&
        _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get u.regs) == 1#1) = false ∧
      _get_EDSCR_Type_INTdis (Register._EDSCR.get u.regs) = 0#2 ∧
      (∃ t, execute_aarch64_instrs_system_hints .SystemHintOp_ESB u = .ok () t) ∧
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.hint .SystemHintOp_ESB)).run u) := by
  have nonSecure : NonSecureCycle (witState witMemMapped).regs :=
    ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  have hExec : ExecInv (witState witMemMapped) (witState witMemMapped) :=
    execInv_start _ ((cycleExecReady_iff _).2 ⟨witState_stepReady witMemMapped, nonSecure⟩)
      ⟨witRegs_syncCfg, thisInstrA64_iff.2 rfl⟩ witRegs_kernelCfg rfl
  have hStart : ExecInvW [.bInt .SEE] (witState witMemMapped) (witState witMemMapped) :=
    ⟨hExec, Exception.restore_self [.bInt .SEE] _⟩
  have hCfg : CycleInterruptEntryConfig (witState witMemMapped).regs := by
    unfold CycleInterruptEntryConfig
    exact ⟨Exception.EntryLivenessConfig.intro witRegs_feat_aa64el0
      (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      hExec.1.1.1.user.noAArch32Above
      (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      witRegs_implParams,
     witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     witRegs_feat_ras'⟩
  have hA : (Register.PSTATE.get (witState witMemMapped).regs).A = 0#1 := by decide +kernel
  have hV : (SimdAccess.el2At (witState witMemMapped).regs &&
      _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get (witState witMemMapped).regs) == 0#1 &&
      _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get (witState witMemMapped).regs) == 1#1 &&
      _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get (witState witMemMapped).regs) == 1#1) = false := by
    decide +kernel
  have hInt : _get_EDSCR_Type_INTdis (Register._EDSCR.get (witState witMemMapped).regs) = 0#2 := by
    decide +kernel
  obtain ⟨t, h, -⟩ := esb_hint_run hStart hCfg hA hV hInt
  exact ⟨_, _, _, hStart, hCfg, hA, hV, hInt, ⟨t, h⟩, hintEsbCall_runOK2 hStart hCfg hA hV hInt⟩


end

end IsaWitness.Std.Cycle.Proof
