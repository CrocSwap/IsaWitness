/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Exception.Internal.S3EsbStep
public import IsaWitness.ModelIface.Arch.Exception.Internal.S3EsbHint
public import IsaWitness.ModelIface.Arch.Exception.Internal.S3EsbPoll

/-!
# S3: the `ESB` hint at EL0 under the ESB-scoped field
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.ModelIface.Arch.S3Esb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false

@[expose] public noncomputable section

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open IsaWitness.Std.Translate.Proof (Frame Frame.refl Frame.trans frame_bump)

/-- The ESB-scoped field's virtual-ESB condition (decision 25), spelled out. -/
private def vEsbActiveB (r : Regs) : Bool :=
  SimdAccess.el2At r && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) == 0#1 &&
    _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get r) == 1#1 && _get_HCR_EL2_Type_VSE
      (Register.HCR_EL2.get r) == 1#1


/-! ## `EDSCR.INTdis` through the external EDSCR view -/

private theorem intdis_upd (x : BitVec 32) (y : BitVec (30 - 29 + 1)) :
    _get_EDSCR_Type_INTdis (Sail.BitVec.updateSubrange x 30 29 y) = _get_EDSCR_Type_INTdis x := by
  unfold _get_EDSCR_Type_INTdis Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
    Sail.BitVec.extractLsb
  ext i hi
  first
  | (simp [BitVec.extractLsb]; omega)
  | (simp [BitVec.extractLsb]; rcases i with _ | _ | i <;> simp_all <;> omega)
  | (simp [BitVec.extractLsb, BitVec.getElem_extractLsb', BitVec.getElem_setWidth,
    BitVec.getElem_shiftLeft]
     rcases i with _ | _ | i <;> simp_all <;> omega)

private theorem intdis_edscrB (r : Regs) :
    _get_EDSCR_Type_INTdis (IsaWitness.Std.Exception.edscrB r) = _get_EDSCR_Type_INTdis
      (Register._EDSCR.get r) := by
  unfold IsaWitness.Std.Exception.edscrB
  exact intdis_upd _ _

/-! ## The virtual ESB operation -/

private theorem dq_edid1 : DQ (ExternalDebugInterruptsDisabled EL1) := fun s hs =>
  edid_ok EL1 s hs hs.noRme (fun h => absurd h (by decide))

private theorem pq_bind_assert {β : Type} {P : Regs → Prop} {Q : Regs → β → Prop} (c : Bool) (msg :
  String)
    {k : Unit → SailM β} (hc : ∀ s, EsbInv s → P s.regs → c = true) (hk : PQ P Q (k ())) :
    PQ P Q (ArmFull.assert c msg >>= k) := fun s hs hP => by
  cases hc s hs hP
  exact hk s hs hP


set_option maxHeartbeats 400000 in
private theorem pq_vesb :
    PQ (fun r => vEsbActiveB r = false ∧ SimdAccess.el2At r = true) (fun _ _ => True)
      (AArch64_vESBOperation ()) := by
  unfold AArch64_vESBOperation
  apply pq_bind (hm := by rq_solve); intro v4
  apply pq_bind_assert
  · intro s hs hP
    have : (Register.PSTATE.get s.regs).EL = EL0 := el0_of_esbInv hs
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


private theorem tail_same (s : IsaWitness.Std.State) (hs : EsbInv s)
    (hCfg : featureAt s.regs .FEAT_NMI = false) (hV : vEsbActiveB s.regs = false) :
    ∃ t, TakeUnmaskedSErrorInterrupts () s = .ok () t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags =
      s.tags ∧ t.events = s.events := by
  unfold TakeUnmaskedSErrorInterrupts
  obtain ⟨req, s1, h1, f1⟩ : ∃ v t,
      (do let l ← PreSail.occLabel 2881; undefined_InterruptReq l () : SailM InterruptReq) s = .ok v
        t ∧ Frame s t :=
    ⟨_, _, rfl, frame_bump 2881 s⟩
  rw [Regime.bind_okS h1]
  have hs1 := esbInv_frame f1 hs
  have user := hs1.user
  have key : ∀ R : InterruptReq, R.take_IRQ = false → R.take_FIQ = false → R.take_vIRQ = false →
      R.take_vFIQ = false → ∃ t, (TakePendingInterrupts R >>= fun _ => (pure () : SailM Unit)) s1 =
        .ok () t ∧
        IsaWitness.Std.Exception.Drive.Same s1 t := by
    intro R a b c d
    obtain ⟨t, h, sm⟩ := serrorPoll_quiet s1 R user (f1.1 ▸ hCfg)
      a b c d
      (by rw [f1.1]; exact hV)
    exact ⟨t, by rw [Regime.bind_okS h]; rfl, sm⟩
  exact Exists.imp (fun t ht => ⟨ht.1, ht.2.1.trans f1.1, ht.2.2.1.trans f1.2.1,
    ht.2.2.2.1.trans f1.2.2.2.2.2.2, ht.2.2.2.2.trans f1.2.2.1⟩)
    (key _ (by rfl) (by rfl) (by rfl) (by rfl))

/-! ## The `ESB` hint -/

private theorem pq_run {P : Regs → Prop} {Q : Regs → Unit → Prop} {m : SailM Unit} (h : PQ P Q m)
    {s : IsaWitness.Std.State} (hs : EsbInv s) (hP : P s.regs) : ∃ t, m s = .ok () t ∧ Frame s t :=
      by
  obtain ⟨⟨⟩, t, h1, h2, -⟩ := h s hs hP
  exact ⟨t, h1, h2⟩

private theorem bind_seq_split {B : SailM Bool} {C : Bool → SailM Unit} {T : SailM Unit} :
    (B >>= fun w => C w >>= fun _ => T) = ((B >>= C) >>= fun _ => T) := by
  rw [bind_assoc]

/-- A unit-valued run from strong states satisfying `P`, keeping registers, memory and tags. -/
private def RS (P : Regs → Prop) (m : SailM Unit) : Prop :=
  ∀ s, EsbInv s → P s.regs → ∃ t, m s = .ok () t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags
    ∧ t.events = s.events

private theorem rs_run {P : Regs → Prop} {m : SailM Unit} (h : RS P m) {s : IsaWitness.Std.State}
    (hs : EsbInv s) (hP : P s.regs) :
    ∃ t, m s = .ok () t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events :=
      h s hs hP

private theorem rs_mono {P P' : Regs → Prop} {m : SailM Unit} (hP : ∀ r, P' r → P r) (h : RS P m) :
    RS P' m := fun s hs h' => h s hs (hP _ h')

private theorem rs_bind_rq {α : Type} {P : Regs → Prop} {f : Regs → α} {m : SailM α} {k : α → SailM
  Unit}
    (hm : RQ f m) (hk : ∀ v, RS (fun r => P r ∧ f r = v) (k v)) : RS P (m >>= k) :=
  fun s hs hP => by
    obtain ⟨t, hrun, hf⟩ := hm s hs
    obtain ⟨t2, h2, r2, m2, g2, e2⟩ := hk (f s.regs) t (esbInv_frame hf hs) ⟨hf.1 ▸ hP, by rw
      [hf.1]⟩
    exact ⟨t2, by rw [Regime.bind_okS hrun, h2], r2.trans hf.1, m2.trans hf.2.1, g2.trans
      hf.2.2.2.2.2.2, e2.trans hf.2.2.1⟩

private theorem rs_bind_pq {α : Type} {P P' : Regs → Prop} {Q : Regs → α → Prop} {m : SailM α}
    {k : α → SailM Unit} (hm : PQ P' Q m) (hk : ∀ v, RS P (k v)) (hP : ∀ r, P' r → P r) :
    RS P' (m >>= k) := fun s hs hP' => by
  obtain ⟨v, t, hrun, hf, -⟩ := hm s hs hP'
  obtain ⟨t2, h2, r2, m2, g2, e2⟩ := hk v t (esbInv_frame hf hs) (hf.1 ▸ hP _ hP')
  exact ⟨t2, by rw [Regime.bind_okS hrun, h2], r2.trans hf.1, m2.trans hf.2.1, g2.trans
    hf.2.2.2.2.2.2, e2.trans hf.2.2.1⟩

private theorem rs_ite {P : Regs → Prop} (c : Bool) {a b : SailM Unit}
    (h1 : c = true → RS P a) (h2 : c = false → RS P b) : RS P (if c then a else b) := by
  cases c
  · exact h2 rfl
  · exact h1 rfl

private theorem rs_take :
    RS (fun r => vEsbActiveB r = false ∧ featureAt r .FEAT_NMI = false)
      (TakeUnmaskedSErrorInterrupts ()) :=
  fun s hs hP => tail_same s hs hP.2 hP.1

/-- The `ESB` hint at an EL0 strong state under the ESB-scoped field changes no register, memory or
tag. -/
theorem esb_hint_run {u : IsaWitness.Std.State} (hI : EsbInv u) (hCfg : featureAt u.regs .FEAT_NMI =
  false) (hTme : featureAt u.regs .FEAT_TME = false)
    (hA : (Register.PSTATE.get u.regs).A = 0#1)
    (hV : (SimdAccess.el2At u.regs && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 0#1 &&
      _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get u.regs) == 1#1 &&
      _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get u.regs) == 1#1) = false)
    (hInt : _get_EDSCR_Type_INTdis (Register._EDSCR.get u.regs) = 0#2) :
    ∃ t, execute_aarch64_instrs_system_hints .SystemHintOp_ESB u = .ok () t ∧
      t.regs = u.regs ∧ t.mem = u.mem ∧ t.tags = u.tags ∧ t.events = u.events := by
  have hInt' : _get_EDSCR_Type_INTdis (IsaWitness.Std.Exception.edscrB u.regs) = 0#2 := by
    rw [intdis_edscrB]; exact hInt
  have hTmeRun : HaveTME () u = .ok false u := by
    unfold HaveTME; rw [IsaWitness.Std.feature_run, hTme]
  unfold execute_aarch64_instrs_system_hints
  simp only [bind_assoc]
  rw [Regime.bind_okS hTmeRun]
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  obtain ⟨t1, h1, f1⟩ := esbOp_frame u hI hA hInt'
  rw [Regime.bind_okS h1]
  have hs1 := esbInv_frame f1 hI
  refine Exists.imp (fun t ht => ⟨ht.1, ht.2.1.trans f1.1, ht.2.2.1.trans f1.2.1,
    by first | trivial | exact ht.2.2.2.1.trans f1.2.2.2.2.2.2, ht.2.2.2.2.trans f1.2.2.1⟩) (rs_run
      ?_ hs1 (P := fun r => vEsbActiveB r = false ∧
      featureAt r .FEAT_NMI = false) ⟨f1.1 ▸ hV, f1.1 ▸ hCfg⟩)
  apply rs_bind_rq (hm := by rq_solve); intro x
  apply rs_bind_rq (hm := by rq_solve); intro w7
  apply rs_ite
  · intro hw
    apply rs_bind_pq (P := fun r => vEsbActiveB r = false ∧ featureAt r .FEAT_NMI = false) (Q := fun
      _ _ => True)
    case hP => intro r hP; exact hP.1.1
    case hk => intro _; exact rs_take
    case hm =>
        intro s hs hP
        have hEL : (Register.PSTATE.get s.regs).EL = EL0 := el0_of_esbInv hs
        obtain ⟨⟨⟨hVs, hc⟩, hx⟩, hrel⟩ := hP
        subst hw hx
        refine pq_vesb s hs ⟨hVs, ?_⟩
        simp_all [EL0]
  · intro _
    exact rs_mono (fun r hP => hP.1.1) rs_take


end

end IsaWitness.ModelIface.Arch.S3Esb
