/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Mdselr
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedBumpGenerator
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.UserView.Decode.SystemEl0Undefined
open IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.SysReg.Projected.DbgUndef
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hFC : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]

private def PwDbg (sX : State) {α : Type} (m : SailM α) (s : State) : Prop :=
  ∃ v t, m s = .ok v t ∧ ExecW sX t ∧
    t.regs.PSTATE = s.regs.PSTATE ∧ t.regs.FeatureImpl = s.regs.FeatureImpl ∧ projRegs t = projRegs
      s

private def UndefDbg (sX : State) (m : SailM Unit) (s : State) : Prop :=
  ∃ t, m s = .error (.User (.Error_Undefined ())) t ∧ projRegs t = projRegs s

private theorem execW_of_sameRMT {sX s t : State} (hE : ExecW sX s) (hS : SameRMT t s) :
    ExecW sX t := by
  have hNil : ExecInvW [] s s := ⟨⟨⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, fun _ => rfl, ⟨rfl, fun _ h
    => absurd rfl h, fun _ _ _ _ _ _ => by unfold DescStep Translate.FlagsOnly; exact ⟨fun _ _ _ =>
    rfl, id, fun _ => rfl, Or.inr rfl⟩, fun _ h => h⟩⟩, fun l _ => UserView.LocAlg.copy_self l
    s.regs⟩, rfl⟩
  have hCER : CycleExecReady t := (sI_same s t hS.1 hS.2.1 hS.2.2 hNil).1.1.1
  obtain ⟨_, hEF, hKmc, hIT, hCfg0, hTI⟩ := hE
  have hCfgT : ∀ va, Translate.cfgAt t va = Translate.cfgAt sX va := fun va => by
    have hag : Agree ArchFacts.translationControlLocs s.regs t.regs := by
      intro l _; rw [hS.1]; exact UserView.LocAlg.copy_self l s.regs
    exact (ArchFacts.cfgAtControlLocal s t va hag).trans (hCfg0 va)
  have hTIt : Cycle.TakenInv sX t := by
    obtain ⟨h1, h2, h3, h4⟩ := hTI
    exact ⟨hS.2.2.trans h1, fun a ha => h2 a (hS.2.1 ▸ ha),
      fun va c acc hc d hd => by
        have hmo : Translate.memOf t = Translate.memOf s := by unfold Translate.memOf; rw [hS.2.1]
        rw [hmo]; exact h3 va c acc hc d hd,
      fun a ha => by rw [hS.2.1]; exact h4 a ha⟩
  exact ⟨hCER, by rw [hS.1]; exact hEF, by rw [hS.1]; exact hKmc, by rw [hS.1]; exact hIT,
    hCfgT, hTIt⟩

private theorem pwDbg_of_pureRMT {sX : State} {α : Type} {m : SailM α} {s : State}
    (hE : ExecW sX s) (hP : PureRMT m s) : PwDbg sX m s := by
  obtain ⟨v, t, hrun, hS⟩ := hP
  exact ⟨v, t, hrun, execW_of_sameRMT hE hS, congrArg Regs.PSTATE hS.1,
    congrArg Regs.FeatureImpl hS.1, by unfold projRegs; rw [hS.1]⟩

private theorem undefDbg_throw {sX : State} (s : State) (hE : ExecW sX s) :
    UndefDbg sX (throw (.User (.Error_Undefined ()))) s :=
  ⟨s, rfl, rfl⟩

private theorem undefDbg_bind {sX : State} {α : Type} {m : SailM α} {k : α → SailM Unit}
    {s : State} (hm : PwDbg sX m s)
    (hk : ∀ v t, ExecW sX t → t.regs.PSTATE = s.regs.PSTATE →
      t.regs.FeatureImpl = s.regs.FeatureImpl → UndefDbg sX (k v) t) :
    UndefDbg sX (m >>= k) s := by
  obtain ⟨v, t, hrun, hEt, hp, hf, eq⟩ := hm
  unfold UndefDbg
  rw [show (m >>= k) s = k v t by simp only [Bind.bind, EStateM.bind, hrun]]
  obtain ⟨u,hu,eu⟩ := hk v t hEt hp hf
  exact ⟨u,hu,eu.trans eq⟩

private theorem undefDbg_bind_same {sX : State} {α : Type} {m : SailM α} {k : α → SailM Unit}
    {s : State} (hm : PureRMT m s)
    (hk : ∀ v t, SameRMT t s → UndefDbg sX (k v) t) :
    UndefDbg sX (m >>= k) s := by
  obtain ⟨v, t, hrun, hS⟩ := hm
  unfold UndefDbg
  rw [show (m >>= k) s = k v t by simp only [Bind.bind, EStateM.bind, hrun]]
  obtain ⟨u,hu,eu⟩ := hk v t hS
  exact ⟨u,hu,eu.trans (by unfold projRegs; rw [hS.1])⟩

private theorem undefDbg_ite {sX : State} {c : Bool} {a b : SailM Unit} {s : State}
    (ha : c = true → UndefDbg sX a s) (hb : c = false → UndefDbg sX b s) :
    UndefDbg sX (if c = true then a else b) s := by
  cases hc : c
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hb hc
  · simp only [↓reduceIte]; exact ha hc

private theorem undefDbg_bind_pstate {sX : State} {k : ProcState → SailM Unit} {s : State}
    (hk : UndefDbg sX (k s.regs.PSTATE) s) :
    UndefDbg sX (readReg Register.PSTATE >>= k) s := hk

private theorem pwDbg_guard (n : Int) (reg : RegisterRef Regs Int) {sX s : State}
    (hE : ExecW sX s) (hd : DebugResourcesWellFormed s.regs) :
    PwDbg sX (do
      let w__6 ← IsFeatureImplemented .FEAT_Debugv8p9
      let __do_lift ← pure !w__6
      if __do_lift = true then do
        let __do_lift ← do let w__7 ← readReg reg; pure (n ≥b w__7)
        if __do_lift = true then pure true
        else do
          let __do_lift ← IsFeatureImplemented .FEAT_Debugv8p9
          if __do_lift = true then do
            let w__10 ← EffectiveMDSELR_EL1_BANK ()
            let w__11 ← readReg reg
            pure (n + ↑w__10.toNat * 16 ≥b w__11)
          else pure false
      else do
        let __do_lift ← pure false
        if __do_lift = true then pure true
        else do
          let __do_lift ← IsFeatureImplemented .FEAT_Debugv8p9
          if __do_lift = true then do
            let w__10 ← EffectiveMDSELR_EL1_BANK ()
            let w__11 ← readReg reg
            pure (n + ↑w__10.toNat * 16 ≥b w__11)
          else pure false) s := by
  cases h89 : featureAt s.regs .FEAT_Debugv8p9
  · exact pwDbg_of_pureRMT hE (pureRMT_dbg_guard n reg s h89)
  · have hrb {α β : Type} (r : RegisterRef Regs α) (k : α → SailM β) (u : State) :
        (readReg r >>= k) u = k (r.get u.regs) u := rfl
    simp only [PwDbg, pure_bind_at, Regime.bind_okS (feature_run .FEAT_Debugv8p9 s),
      h89, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨w10, t, hrun, hEt, hpt, hft, eq⟩ := effectiveMDSELR_ok hE hd
    rw [Regime.bind_okS hrun, hrb]
    exact ⟨_, t, rfl, hEt, hpt, hft, eq⟩

private theorem gt_of_undefDbg {W : Footprint} {sX : State} {E : State → Prop} {m : SailM Unit}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (hm : ∀ s, ExecW sX s → s.regs.PSTATE.EL = 0#2 → featureAt s.regs .FEAT_RME = false →
      DebugResourcesWellFormed s.regs → UndefDbg sX m s) :
    GT W sX E m := by
  intro s hs
  have hrme : featureAt s.regs .FEAT_RME = false := hs.1.1.2.1.1.1.2.2.2.2.1
  obtain ⟨t, hrun, hEt⟩ := hm s hs.1.1 hs.1.1.1.1.user.el0 hrme (hd s hs)
  rw [hrun]
  exact ⟨by decide, by simp only [IsExceptionTaken]; exact fun e => hEt.trans (weakOfInv hs e)⟩

macro "dbg_proj_undef_proof " h:ident handler:ident : tactic => `(tactic| (
  refine gt_of_undefDbg $h (fun s hE atEl0 hrme hdw => ?_)
  unfold $handler
  repeat first
    | (apply undefDbg_throw; assumption)
    | (apply undefDbg_bind_pstate; simp only [*,
        show ((0#2 : BitVec 2) == EL0) = true from rfl, ↓reduceIte])
    | (apply undefDbg_bind (pwDbg_guard _ _ (by assumption) (by assumption));
        intro _ _ _ _ _)
    | (apply undefDbg_bind_same;
        (first
          | exact pureRMT_pure _ _
          | exact pureRMT_readReg _ _
          | exact pureRMT_feature _ _
          | exact pureRMT_haveEL _ _
          | exact pureRMT_haveAArch32EL _ _
          | exact pureRMT_edscr _
          | exact pureRMT_halted _
          | exact pureRMT_el2Enabled _
          | exact pureRMT_elUsing EL1 (by decide) _
          | exact pureRMT_elUsing EL2 (by decide) _
          | exact pureRMT_elUsing EL3 Regime.el3_ne _
          | (apply pureRMT_haltingAllowed <;> try assumption <;> simp_all [SameRMT])
          | apply pureRMT_bind
          | apply pureRMT_ite);
        intro _ _ _)
    | (apply undefDbg_ite; intro _)
    | (intro _)))


theorem DBGBCR_EL1_SysRegRead_0eb0d62ea2fda071_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_0eb0d62ea2fda071 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_0eb0d62ea2fda071

theorem DBGBCR_EL1_SysRegRead_cf52c5b94cb6cfbc_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_cf52c5b94cb6cfbc el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_cf52c5b94cb6cfbc

theorem DBGBCR_EL1_SysRegRead_1e5042e13523fa5d_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_1e5042e13523fa5d el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_1e5042e13523fa5d

theorem DBGBCR_EL1_SysRegRead_25ce85c39c7f6fab_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_25ce85c39c7f6fab el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_25ce85c39c7f6fab

theorem DBGBCR_EL1_SysRegRead_4aa6676517b46c9d_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_4aa6676517b46c9d el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_4aa6676517b46c9d

theorem DBGBCR_EL1_SysRegRead_4819f7c1472ce09b_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_4819f7c1472ce09b el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_4819f7c1472ce09b

theorem DBGBCR_EL1_SysRegRead_8ee7203ab64efc9b_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_8ee7203ab64efc9b el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_8ee7203ab64efc9b

theorem DBGBCR_EL1_SysRegRead_cdb3eeaee7600974_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_cdb3eeaee7600974 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_cdb3eeaee7600974

theorem DBGBCR_EL1_SysRegRead_92bc7c55fdf9f90f_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_92bc7c55fdf9f90f el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_92bc7c55fdf9f90f

theorem DBGBCR_EL1_SysRegRead_34c274725a4c52be_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_34c274725a4c52be el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_34c274725a4c52be

theorem DBGBCR_EL1_SysRegRead_ee9d701f728184a3_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_ee9d701f728184a3 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_ee9d701f728184a3

theorem DBGBCR_EL1_SysRegRead_8fd16782f7a14e94_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_8fd16782f7a14e94 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_8fd16782f7a14e94

theorem DBGBCR_EL1_SysRegRead_351735ec7986860c_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_351735ec7986860c el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_351735ec7986860c

theorem DBGBCR_EL1_SysRegRead_dfb30cff5c993bc8_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_dfb30cff5c993bc8 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_dfb30cff5c993bc8

theorem DBGBCR_EL1_SysRegRead_9b50139a1fa842ce_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_9b50139a1fa842ce el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_9b50139a1fa842ce

theorem DBGBCR_EL1_SysRegRead_3fab4f560940f3bb_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegRead_3fab4f560940f3bb el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegRead_3fab4f560940f3bb

theorem DBGBVR_EL1_SysRegRead_d8b7590f7c00d19c_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_d8b7590f7c00d19c el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_d8b7590f7c00d19c

theorem DBGBVR_EL1_SysRegRead_c3ec1516735db5f7_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_c3ec1516735db5f7 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_c3ec1516735db5f7

theorem DBGBVR_EL1_SysRegRead_d4c2dcc933af38a7_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_d4c2dcc933af38a7 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_d4c2dcc933af38a7

theorem DBGBVR_EL1_SysRegRead_8a3cda8f4660427a_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_8a3cda8f4660427a el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_8a3cda8f4660427a

theorem DBGBVR_EL1_SysRegRead_351ab37f466f6889_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_351ab37f466f6889 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_351ab37f466f6889

theorem DBGBVR_EL1_SysRegRead_8c3e53570d26ce7a_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_8c3e53570d26ce7a el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_8c3e53570d26ce7a

theorem DBGBVR_EL1_SysRegRead_ab88cca85ec0eca9_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_ab88cca85ec0eca9 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_ab88cca85ec0eca9

theorem DBGBVR_EL1_SysRegRead_a18f410293f246c4_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_a18f410293f246c4 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_a18f410293f246c4

theorem DBGBVR_EL1_SysRegRead_755afa7df870d9ab_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_755afa7df870d9ab el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_755afa7df870d9ab

theorem DBGBVR_EL1_SysRegRead_c5088163afaa4276_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_c5088163afaa4276 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_c5088163afaa4276

theorem DBGBVR_EL1_SysRegRead_25b8861425ee4c26_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_25b8861425ee4c26 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_25b8861425ee4c26

theorem DBGBVR_EL1_SysRegRead_9deb23233bdb8631_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_9deb23233bdb8631 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_9deb23233bdb8631

theorem DBGBVR_EL1_SysRegRead_a6904466fe9c7a54_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_a6904466fe9c7a54 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_a6904466fe9c7a54

theorem DBGBVR_EL1_SysRegRead_7e4c0d4f3367d780_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_7e4c0d4f3367d780 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_7e4c0d4f3367d780

theorem DBGBVR_EL1_SysRegRead_08fe9aa719e4e44c_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_08fe9aa719e4e44c el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_08fe9aa719e4e44c

theorem DBGBVR_EL1_SysRegRead_5ed77d081c253be3_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegRead_5ed77d081c253be3 el op0 op1 crn op2 crm t) :=
      by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegRead_5ed77d081c253be3

theorem DBGBCR_EL1_SysRegWrite_2d22fdf5e1f2ca10_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_2d22fdf5e1f2ca10 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_2d22fdf5e1f2ca10

theorem DBGBCR_EL1_SysRegWrite_ffc42f78aa082453_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ffc42f78aa082453 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ffc42f78aa082453

theorem DBGBCR_EL1_SysRegWrite_5aacf61e65fbc833_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_5aacf61e65fbc833 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_5aacf61e65fbc833

theorem DBGBCR_EL1_SysRegWrite_ffdc1fc8f6c7fc45_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ffdc1fc8f6c7fc45 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ffdc1fc8f6c7fc45

theorem DBGBCR_EL1_SysRegWrite_61c83a14b45e16e7_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_61c83a14b45e16e7 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_61c83a14b45e16e7

theorem DBGBCR_EL1_SysRegWrite_35bdee83adebd0e9_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_35bdee83adebd0e9 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_35bdee83adebd0e9

theorem DBGBCR_EL1_SysRegWrite_88fc06956ff9a27d_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_88fc06956ff9a27d el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_88fc06956ff9a27d

theorem DBGBCR_EL1_SysRegWrite_5dfc64a898404c6e_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_5dfc64a898404c6e el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_5dfc64a898404c6e

theorem DBGBCR_EL1_SysRegWrite_8f8afc10abdec5e5_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_8f8afc10abdec5e5 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_8f8afc10abdec5e5

theorem DBGBCR_EL1_SysRegWrite_02aee1e0e30b8f1d_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_02aee1e0e30b8f1d el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_02aee1e0e30b8f1d

theorem DBGBCR_EL1_SysRegWrite_061098b9cf5c8fa1_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_061098b9cf5c8fa1 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_061098b9cf5c8fa1

theorem DBGBCR_EL1_SysRegWrite_ff386e82c1b05d03_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ff386e82c1b05d03 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ff386e82c1b05d03

theorem DBGBCR_EL1_SysRegWrite_744b1c8f0dd2fb3d_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_744b1c8f0dd2fb3d el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_744b1c8f0dd2fb3d

theorem DBGBCR_EL1_SysRegWrite_ded364def59ffa88_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ded364def59ffa88 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ded364def59ffa88

theorem DBGBCR_EL1_SysRegWrite_1e501456d6155d4d_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_1e501456d6155d4d el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_1e501456d6155d4d

theorem DBGBCR_EL1_SysRegWrite_6dec972069cd8973_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBCR_EL1_SysRegWrite_6dec972069cd8973 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBCR_EL1_SysRegWrite_6dec972069cd8973

theorem DBGBVR_EL1_SysRegWrite_0ffea2b5aaa11a7e_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_0ffea2b5aaa11a7e el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_0ffea2b5aaa11a7e

theorem DBGBVR_EL1_SysRegWrite_b07af68aa09a25a4_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_b07af68aa09a25a4 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_b07af68aa09a25a4

theorem DBGBVR_EL1_SysRegWrite_b6b7620b2590b0ed_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_b6b7620b2590b0ed el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_b6b7620b2590b0ed

theorem DBGBVR_EL1_SysRegWrite_d66d369f6bf3258b_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_d66d369f6bf3258b el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_d66d369f6bf3258b

theorem DBGBVR_EL1_SysRegWrite_29714f88a060e4b6_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_29714f88a060e4b6 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_29714f88a060e4b6

theorem DBGBVR_EL1_SysRegWrite_de9cae5804e73d5d_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_de9cae5804e73d5d el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_de9cae5804e73d5d

theorem DBGBVR_EL1_SysRegWrite_937d9c663e9c5fac_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_937d9c663e9c5fac el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_937d9c663e9c5fac

theorem DBGBVR_EL1_SysRegWrite_852dfd64d8177f24_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_852dfd64d8177f24 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_852dfd64d8177f24

theorem DBGBVR_EL1_SysRegWrite_01d1bc9e52696bd3_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_01d1bc9e52696bd3 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_01d1bc9e52696bd3

theorem DBGBVR_EL1_SysRegWrite_55cdacc69a298806_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_55cdacc69a298806 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_55cdacc69a298806

theorem DBGBVR_EL1_SysRegWrite_bdc011d5eec3120d_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_bdc011d5eec3120d el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_bdc011d5eec3120d

theorem DBGBVR_EL1_SysRegWrite_ff943c25599ed8a6_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_ff943c25599ed8a6 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_ff943c25599ed8a6

theorem DBGBVR_EL1_SysRegWrite_5c1b36bf1cfddcd3_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_5c1b36bf1cfddcd3 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_5c1b36bf1cfddcd3

theorem DBGBVR_EL1_SysRegWrite_bfd9ab96b75f8397_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_bfd9ab96b75f8397 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_bfd9ab96b75f8397

theorem DBGBVR_EL1_SysRegWrite_d9115397654925c1_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_d9115397654925c1 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_d9115397654925c1

theorem DBGBVR_EL1_SysRegWrite_fd95b8925256c672_gt {W : Footprint} {sX : State} {E : State → Prop}
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GT W sX E (ArmFull.Functions.DBGBVR_EL1_SysRegWrite_fd95b8925256c672 el op0 op1 crn op2 crm t)
      := by
  dbg_proj_undef_proof hd ArmFull.Functions.DBGBVR_EL1_SysRegWrite_fd95b8925256c672

end IsaWitness.ModelIface.Step.SysReg.Projected.DbgUndef
