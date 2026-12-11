/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysCore
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleFormPremises
public import IsaWitness.Std.Forms.System.Immediate
public import IsaWitness.Std.UserView.UserView.ReleaseProjection
public import IsaWitness.Std.UserView.UserView.ReleaseProjection.Part13
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysCore
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysDc
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysIc
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleFormPremises
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Forms.System.ImmediateComplete
import all IsaWitness.Std.UserView.UserView.ReleaseProjection
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part13
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSystemPrefix
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Translate
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.TakeException
import all IsaWitness.Std.Arch.Exception.Feat
import all IsaWitness.Std.Model.Closure.Core
import all ArmFull

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Forms.System
open IsaWitness.Std.Exception
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

/-! ### Paired `SysOpsWrite` combinator for the 14 EL0 cache maintenance ops -/

@[irreducible]
private def SysActOk (act : SailM Unit) : Prop :=
  ∀ {D : Nat → Prop} {s1 s2 t1 t2 : State},
    SysCtrl s1 s2 →
    LowEq D s1 s2 →
    act s1 = .ok () t1 →
    act s2 = .ok () t2 →
    (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
    maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

private theorem sysAct_pure : SysActOk (pure () : SailM Unit) := by
  unfold SysActOk at *
  intro D s1 s2 t1 t2 _ hlow h1 h2 _ _
  cases h1; cases h2
  have he1 : eventDelta s1 s1 = [] := by simp [eventDelta]
  have he2 : eventDelta s2 s2 = [] := by simp [eventDelta]
  rw [he1, he2]
  exact ⟨rfl, ⟨hlow.regs, fun pa hnot => hlow.mem pa (fun hd => hnot (.inl hd)), hlow.rest⟩⟩

private theorem sysAct_ite_true {c : Prop} [Decidable c] {a b : SailM Unit}
    (hc : c) (ha : SysActOk a) : SysActOk (if c then a else b) := by
  rw [ite_eq_left hc]; exact ha

private theorem sysAct_of_noOk {m : SailM Unit} (h : NoOk m) : SysActOk m := by
  unfold SysActOk; intro _ _ _ _ _ _ _ h1; exact absurd h1 (h _ () _)

private theorem sysAct_ite {c : Prop} [Decidable c] {a b : SailM Unit}
    (ha : SysActOk a) (hb : SysActOk b) : SysActOk (if c then a else b) := by
  split <;> assumption

private theorem sysAct_bind_sync {α : Type} {m : SailM α} {k : α → SailM Unit}
    (hm : SyncPair m) (hk : ∀ a, SysActOk (k a)) : SysActOk (m >>= k) := by
  unfold SysActOk at *
  intro D s1 s2 t1 t2 hctrl hlow h1 h2 hpub hmaint
  simp only [Bind.bind, EStateM.bind] at h1 h2
  cases hm1 : m s1 with
  | error e u => rw [hm1] at h1; cases h1
  | ok a1 u1 =>
    rw [hm1] at h1
    cases hm2 : m s2 with
    | error e u => rw [hm2] at h2; cases h2
    | ok a2 u2 =>
      rw [hm2] at h2
      obtain ⟨ha, he1, he2, hmm1, hmm2, hr1, hr2, hlow1⟩ := hm.apply hlow hm1 hm2
      subst ha
      have hctrl1 : SysCtrl u1 u2 := hctrl.of_same_regs_mem hr1 hmm1 hmm2
      have hed1 : eventDelta s1 t1 = eventDelta u1 t1 := by simp [eventDelta, he1]
      have hed2 : eventDelta s2 t2 = eventDelta u2 t2 := by simp [eventDelta, he2]
      rw [hed1, hed2]
      rw [hed1] at hpub
      rw [hed1, hed2] at hmaint
      exact hk a1 hctrl1 hlow1 h1 h2 hpub hmaint

private theorem get_R_no_state_change (n : Nat) (s u : State) (v : BitVec 64)
    (h : get_R n s = .ok v u) : u = s := by
  unfold get_R read_gpr at h
  split at h
  all_goals
    simp only [readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at h
    try (cases h; rfl)

private theorem x_read_no_state_change (t : Int) (s u : State) (v : BitVec 64)
    (h : X_read t 64 s = .ok v u) : u = s := by
  unfold X_read at h
  simp only [ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind, Pure.pure] at h
  have h64 : ((64 : Nat) == 8 || ((64 : Nat) == 16 || ((64 : Nat) == 32 || (64 : Nat) == 64))) = true := rfl
  by_cases ha1 : ((t ≥b 0) && t ≤b 31) = true
  · simp only [ha1, h64, ↓reduceIte, EStateM.pure] at h
    by_cases ht : (t != 31) = true
    · simp only [ht, ↓reduceIte, EStateM.bind] at h
      cases h1 : get_R (Int.toNatChecked t) s with
      | error e u' => rw [h1] at h; cases h
      | ok a u' =>
        rw [h1] at h; dsimp only at h; cases h
        exact get_R_no_state_change _ _ _ _ h1
    · simp only [ht] at h
      cases h; rfl
  · simp only [ha1] at h; cases h

private theorem sysAct_xread_dc (t : Int) (ct : CacheType) (co : CacheOp) (os : CacheOpScope)
    (hv : ValidEl0DcOp co os) :
    SysActOk (do let w ← X_read t 64; AArch64_DC w ct co os) := by
  unfold SysActOk at *
  intro D s1 s2 t1 t2 hctrl hlow h1 h2 hpub hmaint
  simp only [Bind.bind, EStateM.bind] at h1 h2
  cases hx1 : X_read t 64 s1 with
  | error e u => rw [hx1] at h1; cases h1
  | ok rv1 u1 =>
    rw [hx1] at h1
    cases hx2 : X_read t 64 s2 with
    | error e u => rw [hx2] at h2; cases h2
    | ok rv2 u2 =>
      rw [hx2] at h2
      have hu1 : u1 = s1 := x_read_no_state_change t s1 u1 rv1 hx1
      have hu2 : u2 = s2 := x_read_no_state_change t s2 u2 rv2 hx2
      subst hu1; subst hu2
      exact aarch64_dc_pair hv hctrl hlow h1 h2 hpub hmaint

private theorem sysAct_xread_ic_pou (t : Int) :
    SysActOk (do let w ← X_read t 64; AArch64_IC__1 w CacheOpScope.CacheOpScope_PoU) := by
  unfold SysActOk at *
  intro D s1 s2 t1 t2 hctrl hlow h1 h2 hpub hmaint
  simp only [Bind.bind, EStateM.bind] at h1 h2
  cases hx1 : X_read t 64 s1 with
  | error e u => rw [hx1] at h1; cases h1
  | ok rv1 u1 =>
    rw [hx1] at h1
    cases hx2 : X_read t 64 s2 with
    | error e u => rw [hx2] at h2; cases h2
    | ok rv2 u2 =>
      rw [hx2] at h2
      have hu1 : u1 = s1 := x_read_no_state_change t s1 u1 rv1 hx1
      have hu2 : u2 = s2 := x_read_no_state_change t s2 u2 rv2 hx2
      subst hu1; subst hu2
      exact aarch64_ic_pou_pair hctrl hlow h1 h2 hpub hmaint

private theorem sysAct_readPstate_el0 {k : ProcState → SailM Unit}
    (hk : ∀ (p : ProcState), p.EL = EL0 → SysActOk (k p))
    (heq : ∀ (p1 p2 : ProcState), p1.EL = p2.EL → k p1 = k p2) :
    SysActOk (readReg Register.PSTATE >>= k) := by
  unfold SysActOk at *
  intro D s1 s2 t1 t2 hctrl hlow h1 h2 hpub hmaint
  simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
    readReg, PreSail.readReg, Register.PSTATE, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get] at h1 h2
  have hel : s1.regs.PSTATE.EL = s2.regs.PSTATE.EL :=
    (by have hr := hlow.regs; unfold UserContentRegsEq at hr; rw [hr]; rfl)
  rw [heq s2.regs.PSTATE s1.regs.PSTATE hel.symm] at h2
  exact hk s1.regs.PSTATE hctrl.el0 hctrl hlow h1 h2 hpub hmaint

/-- Automated solver for `SyncPair` on boolean trap-condition subexpressions inside `*_SysOpsWrite_*`. -/
private theorem sync_let_jp {α β : Type} (f : α → SailM β) (body : (α → SailM β) → SailM β)
    (hf : ∀ a, SyncPair (f a))
    (hbody : ∀ (jp : α → SailM β), (∀ a, SyncPair (jp a)) → SyncPair (body jp)) :
    SyncPair (let jp := f; body jp) :=
  hbody f hf

local elab "ev_jp_sync" : tactic => do
  let tgt ← Lean.Elab.Tactic.getMainTarget
  if tgt.isApp then
    let arg := tgt.appArg!
    match arg with
    | .letE name ty val body _ =>
      if ty.isForall then
        let bodyFn := Lean.Expr.lam name ty body .default
        let g ← Lean.Elab.Tactic.getMainGoal
        let gs ← g.apply (← Lean.Meta.mkAppM ``sync_let_jp #[val, bodyFn])
        Lean.Elab.Tactic.replaceMainGoal gs
        return
    | .app (.lam name ty body bi) val =>
      if ty.isForall then
        let bodyFn := Lean.Expr.lam name ty body bi
        let g ← Lean.Elab.Tactic.getMainGoal
        let gs ← g.apply (← Lean.Meta.mkAppM ``sync_let_jp #[val, bodyFn])
        Lean.Elab.Tactic.replaceMainGoal gs
        return
    | _ => pure ()
  Lean.Elab.throwUnsupportedSyntax

local elab "ev_use_jp" : tactic => do
  let tgt ← Lean.Elab.Tactic.getMainTarget
  if tgt.isApp && tgt.appArg!.getAppFn.isFVar then
    let fvar := tgt.appArg!.getAppFn.fvarId!
    let lctx ← Lean.getLCtx
    for decl in lctx do
      if decl.type.isForall then
        let body := decl.type.bindingBody!
        if body.isApp && body.appArg!.isApp && body.appArg!.getAppFn.isFVar &&
           body.appArg!.getAppFn.fvarId! == fvar then
          let g ← Lean.Elab.Tactic.getMainGoal
          let appExpr := Lean.Expr.app decl.toExpr tgt.appArg!.appArg!
          g.assign appExpr
          Lean.Elab.Tactic.replaceMainGoal []
          return
  Lean.Elab.throwUnsupportedSyntax

local elab "ev_local_jp" : tactic => do
  let tgt ← Lean.Elab.Tactic.getMainTarget
  if tgt.isApp && tgt.appArg!.getAppFn.isFVar then
    let fvar := tgt.appArg!.getAppFn.fvarId!
    if let some val := (← fvar.getDecl).value? then
      let arg := tgt.appArg!
      let newArg := val.beta arg.getAppArgs
      let newTgt := tgt.appFn!.app newArg
      let g ← Lean.Elab.Tactic.getMainGoal
      Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq newTgt]
      return
  Lean.Elab.throwUnsupportedSyntax

local macro "solve_sync" : tactic =>
  `(tactic| (
    repeat' first
      | (ev_jp_sync; all_goals (try intro _; try intro _))
      | ev_use_jp
      | ev_beta
      | ev_use_jp
      | ev_jp
      | ev_local_jp
      | ev_hyp
      | (ev_head Pure.pure; exact sync_pure _)
      | (ev_head EL2Enabled; exact sync_el2Enabled)
      | (ev_head HaveEL; exact sync_haveEL _)
      | (ev_head IsFeatureImplemented; exact sync_feature _)
      | (ev_head ArmFull.readReg; refine sync_readReg _ (fun h => by unfold UserContentRegsEq at h; rw [h]; rfl))
      | (ev_head PreSail.readReg; refine sync_readReg _ (fun h => by unfold UserContentRegsEq at h; rw [h]; rfl))
      | (ev_head Bind.bind; refine sync_bind ?_ fun _ => ?_)
      | (ev_head ite; refine sync_ite ?_ ?_)))

local elab "ev_bind_xread" : tactic => do
  let tgt ← Lean.Elab.Tactic.getMainTarget
  if tgt.isApp && tgt.appArg!.isAppOfArity ``Bind.bind 6 then
    let lhs := tgt.appArg!.getArg! 4
    if lhs.getAppFn.isConstOf ``ArmFull.Functions.X_read then
      return
  Lean.Elab.throwUnsupportedSyntax

/-- Automated solver for `SysActOk` on the 14 EL0 VA-based cache maintenance `*_SysOpsWrite_*` functions. -/
local macro "solve_sys_wrapper" : tactic =>
  `(tactic| (
    refine sysAct_readPstate_el0 (fun _ hel0 => ?_) (fun _ _ h => by simp only [h])
    repeat' first
      | ev_beta
      | ev_jp
      | ev_local_jp
      | ev_hyp
      | (ev_head AArch64_SystemAccessTrap; exact sysAct_of_noOk (systemAccessTrap_noOk _ _))
      | (ev_head Pure.pure; exact sysAct_pure)
      | (ev_head AArch64_UndefinedFault; exact sysAct_of_noOk undefinedFault_noOk)
      | (ev_head ite; first | (refine sysAct_ite_true (by simp only [hel0]; rfl) ?_) | (refine sysAct_ite ?_ ?_))
      | (ev_bind_xread;
          first
          | (refine sysAct_xread_dc _ _ _ _ ?_;
             first
             | exact ⟨.inl rfl, .inl rfl⟩
             | exact ⟨.inl rfl, .inr (.inl rfl)⟩
             | exact ⟨.inl rfl, .inr (.inr (.inl rfl))⟩
             | exact ⟨.inl rfl, .inr (.inr (.inr rfl))⟩
             | exact ⟨.inr rfl, .inl rfl⟩)
          | exact sysAct_xread_ic_pou _)
      | (ev_head Bind.bind; refine sysAct_bind_sync (by solve_sync) fun _ => ?_)))

private theorem sysAct_ic_ivau (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    SysActOk (IC_IVAU_SysOpsWrite_f40d5c6453a840a5 el op0 op1 crn op2 crm t) := by
  unfold IC_IVAU_SysOpsWrite_f40d5c6453a840a5; solve_sys_wrapper

private theorem sysAct_dc_cvac (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    SysActOk (DC_CVAC_SysOpsWrite_a3e7839db596aa73 el op0 op1 crn op2 crm t) := by
  unfold DC_CVAC_SysOpsWrite_a3e7839db596aa73; solve_sys_wrapper

private theorem sysAct_dc_cgvac (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    SysActOk (DC_CGVAC_SysOpsWrite_c31db9a0c232aa17 el op0 op1 crn op2 crm t) := by
  unfold DC_CGVAC_SysOpsWrite_c31db9a0c232aa17; solve_sys_wrapper

private theorem sysAct_dc_cgdvac (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    SysActOk (DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3 el op0 op1 crn op2 crm t) := by
  unfold DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3; solve_sys_wrapper

private theorem sysAct_dc_cvau (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    SysActOk (DC_CVAU_SysOpsWrite_994be56e554e4f7c el op0 op1 crn op2 crm t) := by
  unfold DC_CVAU_SysOpsWrite_994be56e554e4f7c; solve_sys_wrapper

private theorem sysAct_dc_cvap (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    SysActOk (DC_CVAP_SysOpsWrite_6979d303ac43aa55 el op0 op1 crn op2 crm t) := by
  unfold DC_CVAP_SysOpsWrite_6979d303ac43aa55; solve_sys_wrapper

private theorem sysAct_dc_cgvap (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    SysActOk (DC_CGVAP_SysOpsWrite_884677eb0934135e el op0 op1 crn op2 crm t) := by
  unfold DC_CGVAP_SysOpsWrite_884677eb0934135e; solve_sys_wrapper

private theorem sysAct_dc_cgdvap (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    SysActOk (DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f el op0 op1 crn op2 crm t) := by
  unfold DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f; solve_sys_wrapper

private theorem sysAct_dc_cvadp (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    SysActOk (DC_CVADP_SysOpsWrite_2fe8e7b346963113 el op0 op1 crn op2 crm t) := by
  unfold DC_CVADP_SysOpsWrite_2fe8e7b346963113; solve_sys_wrapper

private theorem sysAct_dc_cgvadp (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    SysActOk (DC_CGVADP_SysOpsWrite_6e93030bf0a27352 el op0 op1 crn op2 crm t) := by
  unfold DC_CGVADP_SysOpsWrite_6e93030bf0a27352; solve_sys_wrapper

private theorem sysAct_dc_cgdvadp (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    SysActOk (DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3 el op0 op1 crn op2 crm t) := by
  unfold DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3; solve_sys_wrapper

private theorem sysAct_dc_civac (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    SysActOk (DC_CIVAC_SysOpsWrite_aa1291714e4724c8 el op0 op1 crn op2 crm t) := by
  unfold DC_CIVAC_SysOpsWrite_aa1291714e4724c8; solve_sys_wrapper

private theorem sysAct_dc_cigvac (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    SysActOk (DC_CIGVAC_SysOpsWrite_8404661bd642a412 el op0 op1 crn op2 crm t) := by
  unfold DC_CIGVAC_SysOpsWrite_8404661bd642a412; solve_sys_wrapper

private theorem sysAct_dc_cigdvac (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    SysActOk (DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f el op0 op1 crn op2 crm t) := by
  unfold DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f; solve_sys_wrapper

private theorem SysActOk.apply {act : SailM Unit} (h : SysActOk act) :
    ∀ {D : Nat → Prop} {s1 s2 t1 t2 : State},
      SysCtrl s1 s2 → LowEq D s1 s2 →
      act s1 = .ok () t1 → act s2 = .ok () t2 →
      (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
      maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
        LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  unfold SysActOk at h; exact h

/-! ### Dispatching `AArch64_SysInstr` to the 14 selected wrappers -/

private theorem sys_execute_actionLeak (x : Sys.Fields) :
    ActionLeakPreservedOn (SysEl0Entry x) (Sys.execute x) := by
  intro D s1 s2 t1 t2 hent hlow h1 h2 hpub _ hmaint _
  rcases hent with ⟨hsel, hel0, htlb, hrme, hel3, hreg, hmde, hhde, hgic⟩
  have hctrl : SysCtrl s1 s2 := ⟨hel0, htlb, hrme, hel3, hreg, hmde, hhde, hgic⟩
  unfold Sys.execute execute_aarch64_instrs_system_sysops AArch64_SysInstr at h1 h2
  simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure,
    readReg, PreSail.readReg, Register.PSTATE, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get] at h1 h2
  have helEq : s1.regs.PSTATE.EL = s2.regs.PSTATE.EL :=
    (by have hr := hlow.regs; unfold UserContentRegsEq at hr; rw [hr]; rfl)
  rw [hel0] at h1
  rw [← helEq, hel0] at h2
  have hop0 : (integer_subrange (↑(1 : Nat) : Int) 1 0 : BitVec 2) = 1#2 := rfl
  rw [hop0] at h1 h2
  unfold SysMaintSelector at hsel
  have hsub1 : (integer_subrange ((3#3).toNat : Int) 2 0 : BitVec 3) = 3#3 := rfl
  have hsub2 : (integer_subrange ((7#4).toNat : Int) 3 0 : BitVec 4) = 7#4 := rfl
  rcases hsel with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · injection h with ho1 ha; injection ha with hcrn hb; injection hb with hcrm ho2
    rw [ho1, hcrn, hcrm, ho2, hsub1, hsub2] at h1 h2
    have h3 : (integer_subrange ((5#4).toNat : Int) 3 0 : BitVec 4) = 5#4 := rfl
    have h4 : (integer_subrange ((1#3).toNat : Int) 2 0 : BitVec 3) = 1#3 := rfl
    rw [h3, h4] at h1 h2
    have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 1#3 5#4 (↑x.rt.toNat) =
        IC_IVAU_SysOpsWrite_f40d5c6453a840a5 EL0 1#2 3#3 7#4 1#3 5#4 (↑x.rt.toNat) := rfl
    rw [hauto] at h1 h2
    exact (sysAct_ic_ivau _ _ _ _ _ _ _).apply hctrl hlow h1 h2 hpub hmaint
  · injection h with ho1 ha; injection ha with hcrn hb; injection hb with hcrm ho2
    rw [ho1, hcrn, hcrm, ho2, hsub1, hsub2] at h1 h2
    have h3 : (integer_subrange ((10#4).toNat : Int) 3 0 : BitVec 4) = 10#4 := rfl
    have h4 : (integer_subrange ((1#3).toNat : Int) 2 0 : BitVec 3) = 1#3 := rfl
    rw [h3, h4] at h1 h2
    have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 1#3 10#4 (↑x.rt.toNat) =
        DC_CVAC_SysOpsWrite_a3e7839db596aa73 EL0 1#2 3#3 7#4 1#3 10#4 (↑x.rt.toNat) := rfl
    rw [hauto] at h1 h2
    exact (sysAct_dc_cvac _ _ _ _ _ _ _).apply hctrl hlow h1 h2 hpub hmaint
  · injection h with ho1 ha; injection ha with hcrn hb; injection hb with hcrm ho2
    rw [ho1, hcrn, hcrm, ho2, hsub1, hsub2] at h1 h2
    have h3 : (integer_subrange ((10#4).toNat : Int) 3 0 : BitVec 4) = 10#4 := rfl
    rw [h3] at h1 h2
    have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 3#3 10#4 (↑x.rt.toNat) =
        DC_CGVAC_SysOpsWrite_c31db9a0c232aa17 EL0 1#2 3#3 7#4 3#3 10#4 (↑x.rt.toNat) := rfl
    rw [hauto] at h1 h2
    exact (sysAct_dc_cgvac _ _ _ _ _ _ _).apply hctrl hlow h1 h2 hpub hmaint
  · injection h with ho1 ha; injection ha with hcrn hb; injection hb with hcrm ho2
    rw [ho1, hcrn, hcrm, ho2, hsub1, hsub2] at h1 h2
    have h3 : (integer_subrange ((10#4).toNat : Int) 3 0 : BitVec 4) = 10#4 := rfl
    have h4 : (integer_subrange ((5#3).toNat : Int) 2 0 : BitVec 3) = 5#3 := rfl
    rw [h3, h4] at h1 h2
    have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 5#3 10#4 (↑x.rt.toNat) =
        DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3 EL0 1#2 3#3 7#4 5#3 10#4 (↑x.rt.toNat) := rfl
    rw [hauto] at h1 h2
    exact (sysAct_dc_cgdvac _ _ _ _ _ _ _).apply hctrl hlow h1 h2 hpub hmaint
  · injection h with ho1 ha; injection ha with hcrn hb; injection hb with hcrm ho2
    rw [ho1, hcrn, hcrm, ho2, hsub1, hsub2] at h1 h2
    have h3 : (integer_subrange ((11#4).toNat : Int) 3 0 : BitVec 4) = 11#4 := rfl
    have h4 : (integer_subrange ((1#3).toNat : Int) 2 0 : BitVec 3) = 1#3 := rfl
    rw [h3, h4] at h1 h2
    have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 1#3 11#4 (↑x.rt.toNat) =
        DC_CVAU_SysOpsWrite_994be56e554e4f7c EL0 1#2 3#3 7#4 1#3 11#4 (↑x.rt.toNat) := rfl
    rw [hauto] at h1 h2
    exact (sysAct_dc_cvau _ _ _ _ _ _ _).apply hctrl hlow h1 h2 hpub hmaint
  · injection h with ho1 ha; injection ha with hcrn hb; injection hb with hcrm ho2
    rw [ho1, hcrn, hcrm, ho2, hsub1, hsub2] at h1 h2
    have h3 : (integer_subrange ((12#4).toNat : Int) 3 0 : BitVec 4) = 12#4 := rfl
    have h4 : (integer_subrange ((1#3).toNat : Int) 2 0 : BitVec 3) = 1#3 := rfl
    rw [h3, h4] at h1 h2
    have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 1#3 12#4 (↑x.rt.toNat) =
        DC_CVAP_SysOpsWrite_6979d303ac43aa55 EL0 1#2 3#3 7#4 1#3 12#4 (↑x.rt.toNat) := rfl
    rw [hauto] at h1 h2
    exact (sysAct_dc_cvap _ _ _ _ _ _ _).apply hctrl hlow h1 h2 hpub hmaint
  · injection h with ho1 ha; injection ha with hcrn hb; injection hb with hcrm ho2
    rw [ho1, hcrn, hcrm, ho2, hsub1, hsub2] at h1 h2
    have h3 : (integer_subrange ((12#4).toNat : Int) 3 0 : BitVec 4) = 12#4 := rfl
    rw [h3] at h1 h2
    have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 3#3 12#4 (↑x.rt.toNat) =
        DC_CGVAP_SysOpsWrite_884677eb0934135e EL0 1#2 3#3 7#4 3#3 12#4 (↑x.rt.toNat) := rfl
    rw [hauto] at h1 h2
    exact (sysAct_dc_cgvap _ _ _ _ _ _ _).apply hctrl hlow h1 h2 hpub hmaint
  · injection h with ho1 ha; injection ha with hcrn hb; injection hb with hcrm ho2
    rw [ho1, hcrn, hcrm, ho2, hsub1, hsub2] at h1 h2
    have h3 : (integer_subrange ((12#4).toNat : Int) 3 0 : BitVec 4) = 12#4 := rfl
    have h4 : (integer_subrange ((5#3).toNat : Int) 2 0 : BitVec 3) = 5#3 := rfl
    rw [h3, h4] at h1 h2
    have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 5#3 12#4 (↑x.rt.toNat) =
        DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f EL0 1#2 3#3 7#4 5#3 12#4 (↑x.rt.toNat) := rfl
    rw [hauto] at h1 h2
    exact (sysAct_dc_cgdvap _ _ _ _ _ _ _).apply hctrl hlow h1 h2 hpub hmaint
  · injection h with ho1 ha; injection ha with hcrn hb; injection hb with hcrm ho2
    rw [ho1, hcrn, hcrm, ho2, hsub1, hsub2] at h1 h2
    have h3 : (integer_subrange ((13#4).toNat : Int) 3 0 : BitVec 4) = 13#4 := rfl
    have h4 : (integer_subrange ((1#3).toNat : Int) 2 0 : BitVec 3) = 1#3 := rfl
    rw [h3, h4] at h1 h2
    have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 1#3 13#4 (↑x.rt.toNat) =
        DC_CVADP_SysOpsWrite_2fe8e7b346963113 EL0 1#2 3#3 7#4 1#3 13#4 (↑x.rt.toNat) := rfl
    rw [hauto] at h1 h2
    exact (sysAct_dc_cvadp _ _ _ _ _ _ _).apply hctrl hlow h1 h2 hpub hmaint
  · injection h with ho1 ha; injection ha with hcrn hb; injection hb with hcrm ho2
    rw [ho1, hcrn, hcrm, ho2, hsub1, hsub2] at h1 h2
    have h3 : (integer_subrange ((13#4).toNat : Int) 3 0 : BitVec 4) = 13#4 := rfl
    rw [h3] at h1 h2
    have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 3#3 13#4 (↑x.rt.toNat) =
        DC_CGVADP_SysOpsWrite_6e93030bf0a27352 EL0 1#2 3#3 7#4 3#3 13#4 (↑x.rt.toNat) := rfl
    rw [hauto] at h1 h2
    exact (sysAct_dc_cgvadp _ _ _ _ _ _ _).apply hctrl hlow h1 h2 hpub hmaint
  · injection h with ho1 ha; injection ha with hcrn hb; injection hb with hcrm ho2
    rw [ho1, hcrn, hcrm, ho2, hsub1, hsub2] at h1 h2
    have h3 : (integer_subrange ((13#4).toNat : Int) 3 0 : BitVec 4) = 13#4 := rfl
    have h4 : (integer_subrange ((5#3).toNat : Int) 2 0 : BitVec 3) = 5#3 := rfl
    rw [h3, h4] at h1 h2
    have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 5#3 13#4 (↑x.rt.toNat) =
        DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3 EL0 1#2 3#3 7#4 5#3 13#4 (↑x.rt.toNat) := rfl
    rw [hauto] at h1 h2
    exact (sysAct_dc_cgdvadp _ _ _ _ _ _ _).apply hctrl hlow h1 h2 hpub hmaint
  · injection h with ho1 ha; injection ha with hcrn hb; injection hb with hcrm ho2
    rw [ho1, hcrn, hcrm, ho2, hsub1, hsub2] at h1 h2
    have h3 : (integer_subrange ((14#4).toNat : Int) 3 0 : BitVec 4) = 14#4 := rfl
    have h4 : (integer_subrange ((1#3).toNat : Int) 2 0 : BitVec 3) = 1#3 := rfl
    rw [h3, h4] at h1 h2
    have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 1#3 14#4 (↑x.rt.toNat) =
        DC_CIVAC_SysOpsWrite_aa1291714e4724c8 EL0 1#2 3#3 7#4 1#3 14#4 (↑x.rt.toNat) := rfl
    rw [hauto] at h1 h2
    exact (sysAct_dc_civac _ _ _ _ _ _ _).apply hctrl hlow h1 h2 hpub hmaint
  · injection h with ho1 ha; injection ha with hcrn hb; injection hb with hcrm ho2
    rw [ho1, hcrn, hcrm, ho2, hsub1, hsub2] at h1 h2
    have h3 : (integer_subrange ((14#4).toNat : Int) 3 0 : BitVec 4) = 14#4 := rfl
    rw [h3] at h1 h2
    have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 3#3 14#4 (↑x.rt.toNat) =
        DC_CIGVAC_SysOpsWrite_8404661bd642a412 EL0 1#2 3#3 7#4 3#3 14#4 (↑x.rt.toNat) := rfl
    rw [hauto] at h1 h2
    exact (sysAct_dc_cigvac _ _ _ _ _ _ _).apply hctrl hlow h1 h2 hpub hmaint
  · injection h with ho1 ha; injection ha with hcrn hb; injection hb with hcrm ho2
    rw [ho1, hcrn, hcrm, ho2, hsub1, hsub2] at h1 h2
    have h3 : (integer_subrange ((14#4).toNat : Int) 3 0 : BitVec 4) = 14#4 := rfl
    have h4 : (integer_subrange ((5#3).toNat : Int) 2 0 : BitVec 3) = 5#3 := rfl
    rw [h3, h4] at h1 h2
    have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 5#3 14#4 (↑x.rt.toNat) =
        DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f EL0 1#2 3#3 7#4 5#3 14#4 (↑x.rt.toNat) := rfl
    rw [hauto] at h1 h2
    exact (sysAct_dc_cigdvac _ _ _ _ _ _ _).apply hctrl hlow h1 h2 hpub hmaint

/-! ### Prefix, EOD, and access-check wrappers -> `FormStepSoundOn` -/

private theorem prefix_actionLeakPreservedOn {entry : State → State → Prop}
    (see : Int) (sites : List Nat) (p : Prog)
    (hinv : ∀ s1 s2, entry s1 s2 →
      entry (BtiStep.bumpsState sites { s1 with regs := Register.SEE.set see s1.regs })
            (BtiStep.bumpsState sites { s2 with regs := Register.SEE.set see s2.regs }))
    (body : ActionLeakPreservedOn entry p.run) :
    ActionLeakPreservedOn entry (BtiStep.decodePrefix see sites p).run := by
  intro D s t a b hent low left right publicReads va maint pc
  let pref (before : State) :=
    BtiStep.bumpsState sites { before with regs := Register.SEE.set see before.regs }
  have doneLeft : p.run (pref s) = .ok () a := by
    simpa only [pref, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using left
  have doneRight : p.run (pref t) = .ok () b := by
    simpa only [pref, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using right
  have delta (before after : State) : eventDelta (pref before) after = eventDelta before after := by
    unfold eventDelta
    rw [prefix_events see sites before]
  rw [← delta s a] at publicReads va maint ⊢
  rw [← delta t b] at va maint ⊢
  exact body D (pref s) (pref t) a b (hinv s t hent) (lowEq_decodePrefix see sites low)
    doneLeft doneRight publicReads va maint pc

private theorem eod_actionLeakPreservedOn {entry : State → State → Prop}
    (bti : Bool) (p : Prog) (body : ActionLeakPreservedOn entry p.run) :
    ActionLeakPreservedOn entry (EodCases.eodW bti p).run := by
  cases bti
  · exact body
  · intro D s t a b hent low left right publicReads va maint pc
    exact body D s t a b hent low (btiTail_of_success p s a left)
      (btiTail_of_success p t b right) publicReads va maint pc

private theorem accessCheck_actionLeakPreservedOn {entry : State → State → Prop}
    (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3)
    (rt : BitVec 5) (dir : BitVec 1) (tail : SailM Unit) (rest : ActionLeakPreservedOn entry tail) :
    ActionLeakPreservedOn entry (do AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir; tail) := by
  have continuation {s t : State}
      (actual : (do AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir; tail) s = .ok () t) :
      tail s = .ok () t := by
    simp only [Bind.bind, EStateM.bind] at actual
    cases guard : AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir s with
    | error err u => rw [guard] at actual; cases actual
    | ok value u =>
      cases value
      have unchanged := MsrImmediate.checkSystemAccess_frame op0 op1 crn crm op2 rt dir s () u guard
      change u = s at unchanged
      simpa only [guard, unchanged] using actual
  intro D s t a b hent low left right reads va maint pc
  exact rest D s t a b hent low (continuation left) (continuation right) reads va maint pc

private theorem sysEl0Entry_see_inv (x : Sys.Fields) (i : Int) (s1 s2 : State)
    (hent : SysEl0Entry x s1 s2) :
    SysEl0Entry x (BtiStep.bumpsState [] { s1 with regs := Register.SEE.set i s1.regs })
                  (BtiStep.bumpsState [] { s2 with regs := Register.SEE.set i s2.regs }) := by
  rcases hent with ⟨hsel, hel0, htlb, hrme, hel3, hreg, hmde, hhde, hgic⟩
  refine ⟨hsel, hel0, htlb, hrme, hel3, ?_, hmde, hhde, hgic⟩
  exact (TScope.ofRegs (s := s1) (t := BtiStep.bumpsState [] { s1 with regs := Register.SEE.set i s1.regs })
    ⟨⟨htlb, hrme⟩, hreg, hmde, hhde⟩ rfl rfl rfl rfl rfl rfl rfl rfl).2.1

private theorem sys_fullBody_paired (bti : Bool) (x : Sys.Fields) :
    ActionLeakPreservedOn (SysEl0Entry x) (Sys.fullBody bti x).run := by
  unfold Sys.fullBody
  apply eod_actionLeakPreservedOn
  have hrun : (Sys.fullExec.prog x).run = (do Sys.access x; Sys.execute x) := by
    funext s; exact Sys.fullExec_run x s
  rw [hrun]
  unfold Sys.access
  exact accessCheck_actionLeakPreservedOn _ _ _ _ _ _ _ _ (sys_execute_actionLeak x)

/-- Paired EL0 step certificate (`FormStepSoundOn`) for `Sys.fullWitness`. -/
public theorem sys_formStepSoundOn :
    FormStepSoundOn (classifyForm Sys.fullWitness) Sys.fullWitness SysEl0Entry := by
  apply FormStepSoundOn.of_action rfl
  intro c hc real _ x
  change c ∈ EodCases.cases Sys.fullBody Sys.form.seeIndex [] at hc
  unfold EodCases.cases at hc
  rcases List.mem_cons.mp hc with rfl | ht
  · exact prefix_actionLeakPreservedOn _ _ _
      (sysEl0Entry_see_inv x _) (sys_fullBody_paired false x)
  · obtain rfl := List.mem_singleton.mp ht
    exact prefix_actionLeakPreservedOn _ _ _
      (sysEl0Entry_see_inv x _) (sys_fullBody_paired true x)

/-- Release-projection lookup certificate for `Sys.fullWitness` (`projectionInputs13`, index 3). -/
public theorem sys_releaseFormStepSoundOn :
    ∃ entry ∈ releaseFormInputs, entry.1 = Sys.form ∧
      ∃ h : entry.2.val.spec.Fields = Sys.Fields,
        FormStepSoundOn (classifyForm entry.2.val) entry.2.val
          (fun x => SysEl0Entry (h ▸ x)) := by
  let entry : Σ form : Form,
      { witness : FormWitness form // liftable systemProfile witness.spec witness.effects = true } :=
    ⟨Sys.form, ⟨Sys.fullWitness, by decide +kernel⟩⟩
  have inPart : entry ∈ projectionInputs13 :=
    List.mem_iff_getElem.mpr ⟨3, by decide +kernel, rfl⟩
  refine ⟨entry, ?_, rfl, rfl, sys_formStepSoundOn⟩
  simp only [releaseFormInputs_eq, List.mem_append, inPart, true_or, or_true]


end IsaWitness.Std.Leak
end
