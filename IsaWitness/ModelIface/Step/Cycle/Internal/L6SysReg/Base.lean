/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.Base
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Base
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3ExecSet
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Debug IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.SysReg.Projected
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]


/-- At an empty footprint a non-taken error preserves the original user registers. -/
def Weak (W : Footprint) (x t : State) : Prop :=
  W = [] → projRegs t = projRegs x

theorem weakOfInv {W : Footprint} {x t : State} (h : ExecInvW W x t) : Weak W x t := by
  intro e
  subst W
  have hr : t.regs = x.regs := h.2
  unfold projRegs
  rw [hr]

/-- Terminal-mode `G` for system-register handlers and dispatch segments (D1011/D1022). -/
abbrev GT (W : Footprint) (sX : State) (E : State → Prop) {α : Type} (m : SailM α) : Prop :=
  G (ExecInvW W sX) (ExecW sX) (Weak W sX) E m

/-- Callback discharging `AArch64_SystemAccessTrap target ec` for EL1, EL2 (when `el2At sX.regs`),
and EL3 with `ec ∈ {0, 7, 24, 25, 29}`. -/
def SysTrapOk (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ (target : BitVec 2) (ec : Int),
    (target = EL1 ∨ (target = EL2 ∧ SimdAccess.el2At sX.regs = true) ∨ target = EL3) →
    (ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29) →
    GT W sX E (AArch64_SystemAccessTrap target ec)

/-- Bundled context passed to every batched SysReg handler proof and segment dispatcher. -/
structure SysRegCtx (W : Footprint) (sX : State) (E : State → Prop) : Prop where
  trap : SysTrapOk W sX E
  spmOff : ∀ u, ExecInvW W sX u →
    _get_MDSCR_EL1_Type_EnSPM (Register.MDSCR_EL1.get u.regs) = 0#1
  pmuSwOff : ∀ u, ExecInvW W sX u →
    _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get u.regs) = 0#1
  perfOff : ∀ u, ExecInvW W sX u →
    _get_PMUSERENR_EL0_Type_EN (Register.PMUSERENR_EL0.get u.regs) = 0#1 ∧
    _get_PMUSERENR_EL0_Type_ER (Register.PMUSERENR_EL0.get u.regs) = 0#1 ∧
    _get_PMUSERENR_EL0_Type_CR (Register.PMUSERENR_EL0.get u.regs) = 0#1 ∧
    _get_PMUSERENR_EL0_Type_UEN (Register.PMUSERENR_EL0.get u.regs) = 0#1
  noPie : featureAt sX.regs .FEAT_S1PIE = false
  noPoe : featureAt sX.regs .FEAT_S1POE = false
  tdcc : _get_MDSCR_EL1_Type_TDCC (Register.MDSCR_EL1.get sX.regs) = 1#1

theorem g_bind_psEL2 {W : Footprint} {sX : State} {E : State → Prop} {β : Type}
    {a : SailM Bool} {k : Bool → SailM β}
    (ha : PsEL2 W sX a)
    (hk : ∀ b, (b = true → SimdAccess.el2At sX.regs = true) → GT W sX E (k b)) :
    GT W sX E (a >>= k) := by
  intro s hs
  obtain ⟨v, t, h1, hr1, hm1, ht1, hv⟩ := ha s hs
  change StepOK (ExecW sX) (Weak W sX) E (EStateM.bind a k s)
  unfold EStateM.bind; rw [h1]
  exact hk v hv t (sI_same s t hr1 hm1 ht1 hs)

theorem g_bind_isHighestEL_el0 {W : Footprint} {sX : State} {E : State → Prop} {β : Type}
    (el : BitVec 2) (hel : el = EL0) (k : Bool → SailM β) (hk : GT W sX E (k false)) :
    GT W sX E (IsHighestEL el >>= k) := by
  subst hel
  intro s hs
  have hrun : IsHighestEL EL0 s = .ok false s := by
    unfold IsHighestEL HighestEL
    simp only [bind, EStateM.bind, pure, EStateM.pure, Regime.haveEL_run]
    cases h3 : haveEL s.regs EL3 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure, Regime.haveEL_run]
    · cases haveEL s.regs EL2 <;> rfl
    · rfl
  change StepOK (ExecW sX) (Weak W sX) E (EStateM.bind (IsHighestEL EL0) k s)
  unfold EStateM.bind; rw [hrun]; exact hk s hs

/-! ## `GT` leaf & control combinators -/

theorem g_pure_gt {W : Footprint} {sX : State} {E : State → Prop} {α : Type} (a : α) :
    GT W sX E (pure a : SailM α) :=
  g_pure a fun _ => execW_of_execInvW

theorem g_throw_undef {W : Footprint} {sX : State} {E : State → Prop} {α : Type} :
    GT W sX E (sailThrow (exception.Error_Undefined ()) : SailM α) := by
  intro s hs
  refine ⟨by decide, ?_⟩
  simp only [IsExceptionTaken, ↓reduceIte]
  exact weakOfInv hs

theorem g_throw_unpred {W : Footprint} {sX : State} {E : State → Prop} {α : Type} :
    GT W sX E (sailThrow (exception.Error_Unpredictable ()) : SailM α) := by
  intro s hs
  refine ⟨by decide, ?_⟩
  simp only [IsExceptionTaken, ↓reduceIte]
  exact weakOfInv hs

theorem g_bind_ps {W : Footprint} {sX : State} {E : State → Prop} {α β : Type}
    {a : SailM α} {k : α → SailM β} (ha : Ps W sX a) (hk : ∀ v, GT W sX E (k v)) :
    GT W sX E (a >>= k) :=
  g_bind (g_of_ps ha) hk

theorem g_bind_halted {W : Footprint} {sX : State} {E : State → Prop} {β : Type}
    (k : Bool → SailM β) (hk : GT W sX E (k false)) :
    GT W sX E (Halted () >>= k) := by
  intro s hs
  have hh : Halted () s = .ok false s := by
    rw [IsaWitness.Std.halted_run s, IsaWitness.Std.UserView.haltedAt_of_off hs.1.1.1.1.off]
  change StepOK (ExecW sX) (Weak W sX) E (EStateM.bind (Halted ()) k s)
  unfold EStateM.bind; rw [hh]; exact hk s hs

theorem g_bind_el2Enabled_gt {W : Footprint} {sX : State} {E : State → Prop} {β : Type}
    (k : Bool → SailM β)
    (hk : ∀ b, (b = true → SimdAccess.el2At sX.regs = true) → GT W sX E (k b)) :
    GT W sX E (EL2Enabled () >>= k) :=
  g_bind_el2Enabled fun b hb => hk b (fun h => by rw [hb, h])

theorem g_bind_readPSTATE {W : Footprint} {sX : State} {E : State → Prop} {β : Type}
    (k : ProcState → SailM β)
    (hk : ∀ p : ProcState, p.EL = EL0 → GT W sX E (k p)) :
    GT W sX E (readReg Register.PSTATE >>= k) := by
  intro s hs
  exact hk s.regs.PSTATE hs.1.1.1.1.user.el0 s hs

theorem g_bind_readMDSCR {W : Footprint} {sX : State} {E : State → Prop} {β : Type}
    (ctx : SysRegCtx W sX E) (k : BitVec 64 → SailM β)
    (hk : ∀ v : BitVec 64, _get_MDSCR_EL1_Type_EnSPM v = 0#1 → GT W sX E (k v)) :
    GT W sX E (readReg Register.MDSCR_EL1 >>= k) := by
  intro s hs
  exact hk (Register.MDSCR_EL1.get s.regs) (ctx.spmOff s hs) s hs

theorem g_bind_readPMUSERENR {W : Footprint} {sX : State} {E : State → Prop} {β : Type}
    (ctx : SysRegCtx W sX E) (k : BitVec 64 → SailM β)
    (hk : ∀ v : BitVec 64,
      _get_PMUSERENR_EL0_Type_SW v = 0#1 →
      _get_PMUSERENR_EL0_Type_EN v = 0#1 →
      _get_PMUSERENR_EL0_Type_ER v = 0#1 →
      _get_PMUSERENR_EL0_Type_CR v = 0#1 →
      _get_PMUSERENR_EL0_Type_UEN v = 0#1 → GT W sX E (k v)) :
    GT W sX E (readReg Register.PMUSERENR_EL0 >>= k) := by
  intro s hs
  obtain ⟨hen, her, hcr, huen⟩ := ctx.perfOff s hs
  exact hk (Register.PMUSERENR_EL0.get s.regs) (ctx.pmuSwOff s hs) hen her hcr huen s hs

theorem g_trap1 {W : Footprint} {sX : State} {E : State → Prop} (ctx : SysRegCtx W sX E)
    (ec : Int) (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29 := by decide) :
    GT W sX E (AArch64_SystemAccessTrap EL1 ec) :=
  ctx.trap EL1 ec (Or.inl rfl) hec

theorem g_trap2 {W : Footprint} {sX : State} {E : State → Prop} (ctx : SysRegCtx W sX E)
    (he2 : SimdAccess.el2At sX.regs = true)
    (ec : Int) (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29 := by decide) :
    GT W sX E (AArch64_SystemAccessTrap EL2 ec) :=
  ctx.trap EL2 ec (Or.inr (Or.inl ⟨rfl, he2⟩)) hec

theorem g_trap3 {W : Footprint} {sX : State} {E : State → Prop} (ctx : SysRegCtx W sX E)
    (ec : Int) (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29 := by decide) :
    GT W sX E (AArch64_SystemAccessTrap EL3 ec) :=
  ctx.trap EL3 ec (Or.inr (Or.inr rfl)) hec


/-! ## GPR write (`X_set`) preserves `ExecW` -/

private theorem gpr_disj_rd :
    ∀ (i : Fin 31) (l : Loc), l ∈ S3Narrow.branchReads ++ readyEqLocs →
      LocAlg.overlap l (.gpr i) = false := by decide

private theorem gpr_disj_tr :
    ∀ (i : Fin 31) (l : Loc), l ∈ ArchFacts.translationControlLocs →
      LocAlg.overlap l (.gpr i) = false := by decide

private theorem frames_ref_gpr (i : Fin 31) (v : BitVec 64) :
    Footprint.Frames [.gpr i] (fun r => (Regs.ref_gpr i.val i.isLt).set v r) := by
  intro r
  cases r with
  | mk gpr =>
    simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy, Regs.ref_gpr]
    congr 1
    apply Vector.ext
    intro j hj
    by_cases hji : j = i.val
    · subst hji; simp
    · simp [Ne.symm hji]

private theorem atom_holds_set_gpr (a : Atom) (r : Regs) (i : Fin 31) (v : BitVec 64) :
    a.holds ((Regs.ref_gpr i.val i.isLt).set v r) = a.holds r := by
  cases a <;> cases r <;> rfl

private theorem kmc_set_gpr (r : Regs) (i : Fin 31) (v : BitVec 64)
    (h : KernelMaintainedCfg r) :
    KernelMaintainedCfg ((Regs.ref_gpr i.val i.isLt).set v r) := by
  refine ⟨fun a ha => ?_, ?_, ?_, ?_⟩
  · rw [atom_holds_set_gpr]; exact h.atoms a ha
  · cases r; exact h.edscrNonDebug
  · cases r; exact h.mair
  · cases r; exact h.e0pd1

private theorem execW_write_gpr {sX s : State} (i : Fin 31) (v : BitVec 64) (hW : ExecW sX s) :
    ExecW sX { s with regs := (Regs.ref_gpr i.val i.isLt).set v s.regs } := by
  have hFr := frames_ref_gpr i v
  obtain ⟨hCER, hEF, hKmc, hIT, hCfg, hTI⟩ := hW
  have hCER' : CycleExecReady { s with regs := (Regs.ref_gpr i.val i.isLt).set v s.regs } :=
    hES.cycleExecReady_frames_value [.gpr i] (fun r => (Regs.ref_gpr i.val i.isLt).set v r) hFr s
      (fun l hl l' hl' => by cases List.mem_singleton.1 hl'; exact gpr_disj_rd i l hl)
      hCER.1.btt hCER
  have hCfg' : ∀ va,
      Translate.cfgAt { s with regs := (Regs.ref_gpr i.val i.isLt).set v s.regs } va =
      Translate.cfgAt sX va := fun va => by
    have hag : Agree ArchFacts.translationControlLocs s.regs
        ((Regs.ref_gpr i.val i.isLt).set v s.regs) :=
      hES.agree_of_disjoint hFr (fun l hl l' hl' => by
        cases List.mem_singleton.1 hl'; exact gpr_disj_tr i l hl) s.regs
    exact (ArchFacts.cfgAtControlLocal s _ va hag).trans (hCfg va)
  exact ⟨hCER', hEF, kmc_set_gpr s.regs i v hKmc, hIT, hCfg', hTI⟩

private theorem g_write_gpr_i {W : Footprint} {sX : State} {E : State → Prop}
    (i : Fin 31) (v : BitVec 64) :
    GT W sX E (writeReg (Regs.ref_gpr i.val i.isLt) v) := fun s hs =>
  execW_write_gpr i v (execW_of_execInvW hs)

theorem g_write_gpr {W : Footprint} {sX : State} {E : State → Prop} (n : Nat) (v : BitVec 64) :
    GT W sX E (write_gpr n v) := by
  unfold write_gpr
  split
  all_goals first | exact g_write_gpr_i ⟨_, by decide⟩ v | exact g_pure_gt ()

theorem g_xSet64 {W : Footprint} {sX : State} {E : State → Prop} (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) (v : BitVec 64) :
    GT W sX E (X_set t 64 v) := by
  unfold X_set set_R
  have h1 : ((t ≥b 0) && (t ≤b 31)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ht
  have h2 : (((64 : Nat) == 32) || ((64 : Nat) == 64)) = true := by decide
  refine g_bind_ps (ps_assert _ _ h1) fun _ =>
    g_bind_ps (ps_assert _ _ h2) fun _ =>
      g_ite _ (g_write_gpr _ _) (g_pure_gt ())

/-! ## Bridge from `burn-5-3007`'s `SystemEl0Undefined` theorems -/

theorem gt_of_el0_undef {W : Footprint} {sX : State} {E : State → Prop} {α : Type}
    {m : SailM α}
    (h : ∀ s, s.regs.PSTATE.EL = 0#2 → m s = .error (.User (.Error_Undefined ())) s) :
    GT W sX E m := by
  intro s hs
  rw [h s hs.1.1.1.1.user.el0]
  refine ⟨by decide, ?_⟩
  simp only [IsExceptionTaken, Bool.false_eq_true, ↓reduceIte]
  exact weakOfInv hs

theorem gt_of_el0_undef_ex {W : Footprint} {sX : State} {E : State → Prop} {α : Type}
    {m : SailM α}
    (h : ∀ s, s.regs.PSTATE.EL = 0#2 →
      ∃ s', m s = .error (.User (.Error_Undefined ())) s' ∧
        s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags) :
    GT W sX E m := by
  intro s hs
  obtain ⟨s', hrun, hr, hm, ht⟩ := h s hs.1.1.1.1.user.el0
  rw [hrun]
  refine ⟨by decide, ?_⟩
  simp only [IsExceptionTaken, Bool.false_eq_true, ↓reduceIte]
  exact weakOfInv (sI_same s s' hr hm ht hs)

end IsaWitness.ModelIface.Step.SysReg.Projected
