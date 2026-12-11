/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg01
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg23
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg45
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg67
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ResetSelectors
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PmuCounterMask
public import IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.El0User
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg67
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ResetSelectors
import all IsaWitness.Std.UserView.Decode.Forms.Internal.PmuCounterMask
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite02

public section

/-! Full-selector `AArch64_AutoGen_SysRegWrite`, `AArch64_SysRegWrite`, and `Msr.execute`
EL0 safety (`El0UserOK`, hence `NoME`, `NoSee`, `AvoidsSErrorAt`) under family-agnostic
`SysEl0WriteCtx` + `Debug.UserCtx`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.SysTable IsaWitness.Std.Forms.System

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- Full `AArch64_AutoGen_SysRegWrite` preserves `El0UserOK` for all MSR selectors (`op0 ∈ {2, 3}`, `0 ≤ t ≤ 31`). -/
theorem kse_autoGen_sysRegWrite (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (hop0 : op0 = 2#2 ∨ op0 = 3#2) (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite
  exact kse_chain_seg (kseg_sysRegWrite_seg0 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegWrite_seg1 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegWrite_seg2 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegWrite_seg3 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegWrite_seg4 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegWrite_seg5 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_chain_seg (kseg_sysRegWrite_seg6 el op0 op1 CRn op2 CRm t ht0 ht31) <|
    kse_sysRegWrite_seg7 el op0 op1 CRn op2 CRm t hop0 ht0 ht31

/-- Pure register-file update corresponding to `write_gpr n v` (no-op for `n ≥ 31`). -/
def setGprRegs (n : Nat) (v : BitVec 64) (r : Regs) : Regs :=
  match n with
  | 0 => Register.R0.set v r | 1 => Register.R1.set v r | 2 => Register.R2.set v r
  | 3 => Register.R3.set v r | 4 => Register.R4.set v r | 5 => Register.R5.set v r
  | 6 => Register.R6.set v r | 7 => Register.R7.set v r | 8 => Register.R8.set v r
  | 9 => Register.R9.set v r | 10 => Register.R10.set v r | 11 => Register.R11.set v r
  | 12 => Register.R12.set v r | 13 => Register.R13.set v r | 14 => Register.R14.set v r
  | 15 => Register.R15.set v r | 16 => Register.R16.set v r | 17 => Register.R17.set v r
  | 18 => Register.R18.set v r | 19 => Register.R19.set v r | 20 => Register.R20.set v r
  | 21 => Register.R21.set v r | 22 => Register.R22.set v r | 23 => Register.R23.set v r
  | 24 => Register.R24.set v r | 25 => Register.R25.set v r | 26 => Register.R26.set v r
  | 27 => Register.R27.set v r | 28 => Register.R28.set v r | 29 => Register.R29.set v r
  | 30 => Register.R30.set v r | _ => r

private theorem write_gpr_eq (n : Nat) (v : BitVec 64) (hn : n ≤ 30) (s : State) :
    write_gpr n v s = .ok () { s with regs := setGprRegs n v s.regs } := by
  unfold write_gpr setGprRegs
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ => rfl
  | _ + 31, h => omega

private theorem x_set_64_eq (t : BitVec 5) (v : BitVec 64) (s : State) :
    X_set t.toNat 64 v s = .ok () { s with regs := setGprRegs t.toNat v s.regs } := by
  unfold X_set set_R
  have h1 : (((t.toNat : Int) ≥b 0) && ((t.toNat : Int) ≤b 31)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have h2 : ((64 == 32) || (64 == 64)) = true := by decide
  simp only [bind, EStateM.bind, ArmFull.assert, PreSail.assert, h1, h2, ite_true, pure, EStateM.pure]
  by_cases h31 : t.toNat = 31
  · rw [h31]
    simp only [show (((31 : Nat) : Int) != 31) = false from rfl, Bool.false_eq_true, ite_false, setGprRegs]; rfl
  · have hne : ((t.toNat : Int) != 31) = true := by
      simp only [bne_iff_ne, ne_eq]; omega
    have hto : Sail.Int.toNatChecked (t.toNat : Int) = t.toNat := by
      unfold Sail.Int.toNatChecked; simp
    have hze : Sail.BitVec.zeroExtend v 64 = v := by
      unfold Sail.BitVec.zeroExtend; exact BitVec.setWidth_eq v
    simp only [hne, ite_true, hto, hze]
    exact write_gpr_eq t.toNat v (by omega) s

private inductive WriteReachAux (t : BitVec 5) (r0 : Regs) : Regs → Prop where
  | base : WriteReachAux t r0 r0
  | cd {r} : WriteReachAux t r0 r → WriteReachAux t r0 (Register.__clock_divider.set 63 r)
  | gpr {r} (v : BitVec 64) : WriteReachAux t r0 r → WriteReachAux t r0 (setGprRegs t.toNat v r)

/-- Closure of `r0` under `__clock_divider := 63` and GPR `t` updates performed by `AArch64_SysRegWrite`
before calling `AArch64_AutoGen_SysRegWrite`. -/
def WriteReach (t : BitVec 5) (r0 : Regs) (r : Regs) : Prop :=
  WriteReachAux t r0 r

theorem WriteReach.base {t : BitVec 5} {r0 : Regs} : WriteReach t r0 r0 :=
  WriteReachAux.base

theorem WriteReach.cd {t : BitVec 5} {r0 r : Regs} (h : WriteReach t r0 r) :
    WriteReach t r0 (Register.__clock_divider.set 63 r) :=
  WriteReachAux.cd h

theorem WriteReach.gpr {t : BitVec 5} {r0 r : Regs} (v : BitVec 64) (h : WriteReach t r0 r) :
    WriteReach t r0 (setGprRegs t.toNat v r) :=
  WriteReachAux.gpr v h

theorem WriteReach.ind {t : BitVec 5} {r0 : Regs} {P : Regs → Prop}
    (hbase : P r0)
    (hcd : ∀ {r}, WriteReach t r0 r → P r → P (Register.__clock_divider.set 63 r))
    (hgpr : ∀ {r} (v : BitVec 64), WriteReach t r0 r → P r → P (setGprRegs t.toNat v r))
    {r : Regs} (h : WriteReach t r0 r) : P r := by
  induction h with
  | base => exact hbase
  | cd hr ih => exact hcd hr ih
  | gpr v hr ih => exact hgpr v hr ih

/-- Family-agnostic EL0 context for full `AArch64_SysRegWrite`: every register state reachable via
the optional `__clock_divider` and GPR `t` updates satisfies `SysEl0Ctx`, `noAArch32Above`, and `aa64el0`. -/
def SysEl0WriteCtx (t : BitVec 5) (r0 : Regs) : Prop :=
  ∀ r, WriteReach t r0 r →
    SysEl0Ctx r ∧
    (featureAt r .FEAT_AA32EL1 = false ∧ featureAt r .FEAT_AA32EL2 = false ∧
      featureAt r .FEAT_AA32EL3 = false) ∧
    featureAt r .FEAT_AA64EL0 = true

/-! ### `KeepsEl0UserME` for the post-handler tail of `AArch64_SysRegWrite` -/

def KeepsEl0UserME {α : Type} (m : SailME Unit α) : Prop :=
  ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 →
    match m s with
    | .ok (.ok _) t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1
    | .ok (.error (.inr _)) t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1
    | .ok (.error (.inl (.User e))) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .ok (.error (.inl _)) _ => False
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

theorem kume_of_ku {α : Type} {m : SailM α} (hm : KeepsEl0User m) :
    KeepsEl0UserME (liftM m : SailME Unit α) := by
  intro s h0 hn
  have h := hm s h0 hn
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
    bind, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok a t => rw [o] at h; exact h
  | error e t => rw [o] at h; cases e <;> exact h

theorem kume_pure {α : Type} (a : α) : KeepsEl0UserME (pure a : SailME Unit α) :=
  fun _ h0 hn => ⟨h0, hn⟩

theorem kume_throw {α : Type} : KeepsEl0UserME (SailME.throw () : SailME Unit α) :=
  fun _ h0 hn => ⟨h0, hn⟩

theorem kume_bind {α β : Type} {m : SailME Unit α} {k : α → SailME Unit β}
    (hm : KeepsEl0UserME m) (hk : ∀ a, KeepsEl0UserME (k a)) : KeepsEl0UserME (m >>= k) := by
  intro s h0 hn
  have h1 := hm s h0 hn
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok r t =>
    rw [o] at h1; dsimp only
    cases r with
    | error e => dsimp only; cases e with
      | inr _ => exact h1
      | inl err => cases err <;> exact h1
    | ok a => dsimp only; exact hk a t h1.1 h1.2
  | error e t => rw [o] at h1; cases e <;> exact h1

theorem kume_ite {α : Type} {c : Prop} [Decidable c] {a b : SailME Unit α}
    (ha : c → KeepsEl0UserME a) (hb : ¬ c → KeepsEl0UserME b) : KeepsEl0UserME (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

/-! ### Single-predicate `KeepsSysWriteME` / `KeepsSysWritePres` (O(N) with `ev_jp`!) -/

def KeepsSysWriteME (t : BitVec 5) (r0 : Regs) {α : Type} (m : SailME Unit α) : Prop :=
  ∀ s, SysEl0WriteCtx t r0 → WriteReach t r0 s.regs →
    match m s with
    | .ok (.ok _) u => u.regs.PSTATE.EL = 0#2 ∧ u.regs.PSTATE.nRW = 0#1
    | .ok (.error (.inr _)) u => u.regs.PSTATE.EL = 0#2 ∧ u.regs.PSTATE.nRW = 0#1
    | .ok (.error (.inl (.User e))) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .ok (.error (.inl _)) _ => False
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

def KeepsSysWritePres (t : BitVec 5) (r0 : Regs) {α : Type} (m : SailME Unit α) : Prop :=
  ∀ s, SysEl0WriteCtx t r0 → WriteReach t r0 s.regs →
    match m s with
    | .ok (.ok _) u => WriteReach t r0 u.regs
    | .ok (.error (.inr _)) u => u.regs.PSTATE.EL = 0#2 ∧ u.regs.PSTATE.nRW = 0#1
    | .ok (.error (.inl (.User e))) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .ok (.error (.inl _)) _ => False
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

private theorem kswp_of_ksmer (t : BitVec 5) (r0 : Regs) {α : Type} {m : SailME Unit α}
    (hm : KeepsSysEl0MERead m) : KeepsSysWritePres t r0 m := by
  intro s ctx hr
  have hctx := (ctx s.regs hr).1
  have h := hm s hctx
  cases o : m s with
  | ok r u =>
    rw [o] at h
    cases r with
    | ok _ => dsimp only; exact h.symm ▸ hr
    | error e => cases e with
      | inr _ => exact ⟨h ▸ hctx.el0, h ▸ hctx.a64⟩
      | inl err => cases err <;> exact h
  | error e u => rw [o] at h; cases e <;> exact h

private theorem kswp_pmuCounterMask (t : BitVec 5) (r0 : Regs) :
    KeepsSysWritePres t r0 (liftM (PMUCounterMask ()) : SailME Unit (BitVec 64)) := by
  intro s ctx hr
  obtain ⟨hctx, hno32, haa64⟩ := ctx s.regs hr
  obtain ⟨mask, hrun⟩ := pmuMask_run s hctx.el0 hctx.a64 hno32 haa64 hctx.pmu
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
    bind, EStateM.bind, pure, EStateM.pure, hrun]
  rw [skipState_regs]; exact hr

private theorem kswp_writeCd (t : BitVec 5) (r0 : Regs) :
    KeepsSysWritePres t r0 (liftM (writeReg Register.__clock_divider 63) : SailME Unit Unit) := by
  intro s _ hr
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
    writeReg, PreSail.writeReg_apply]
  exact .cd hr

private theorem kswp_x_set (t : BitVec 5) (r0 : Regs) (v : BitVec 64) :
    KeepsSysWritePres t r0 (liftM (X_set t.toNat 64 v) : SailME Unit Unit) := by
  intro s _ hr
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
    x_set_64_eq]
  exact .gpr v hr

private theorem kswp_pure (t : BitVec 5) (r0 : Regs) {α : Type} (a : α) :
    KeepsSysWritePres t r0 (pure a : SailME Unit α) := fun _ _ hr => hr

private theorem kswp_throwUndef (t : BitVec 5) (r0 : Regs) {α : Type} :
    KeepsSysWritePres t r0 (sailThrow (.Error_Undefined ()) : SailME Unit α) := fun _ _ _ => Or.inl rfl

private theorem kswp_bind (t : BitVec 5) (r0 : Regs) {α β : Type} {m : SailME Unit α} {k : α → SailME Unit β}
    (hm : KeepsSysWritePres t r0 m) (hk : ∀ a, KeepsSysWritePres t r0 (k a)) :
    KeepsSysWritePres t r0 (m >>= k) := by
  intro s ctx hr
  have h1 := hm s ctx hr
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok r u =>
    rw [o] at h1; dsimp only
    cases r with
    | error e => dsimp only; cases e with
      | inr _ => exact h1
      | inl err => cases err <;> exact h1
    | ok a => dsimp only; exact hk a u ctx h1
  | error e u => rw [o] at h1; cases e <;> exact h1

private theorem kswp_ite (t : BitVec 5) (r0 : Regs) {α : Type} {c : Prop} [Decidable c] {a b : SailME Unit α}
    (ha : c → KeepsSysWritePres t r0 a) (hb : ¬ c → KeepsSysWritePres t r0 b) :
    KeepsSysWritePres t r0 (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

private theorem ksw_ite (t : BitVec 5) (r0 : Regs) {α : Type} {c : Prop} [Decidable c] {a b : SailME Unit α}
    (ha : c → KeepsSysWriteME t r0 a) (hb : ¬ c → KeepsSysWriteME t r0 b) :
    KeepsSysWriteME t r0 (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

private theorem ksw_bind_pres (t : BitVec 5) (r0 : Regs) {α β : Type} {m : SailME Unit α} {k : α → SailME Unit β}
    (hm : KeepsSysWritePres t r0 m) (hk : ∀ a, KeepsSysWriteME t r0 (k a)) :
    KeepsSysWriteME t r0 (m >>= k) := by
  intro s ctx hr
  have h1 := hm s ctx hr
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok r u =>
    rw [o] at h1; dsimp only
    cases r with
    | error e => dsimp only; cases e with
      | inr _ => exact h1
      | inl err => cases err <;> exact h1
    | ok a => dsimp only; exact hk a u ctx h1
  | error e u => rw [o] at h1; cases e <;> exact h1

private theorem ksw_bind_kse (t : BitVec 5) (r0 : Regs) {α β : Type} {m : SailM α} {f : α → SailME Unit β}
    (hm : KeepsSysEl0 m) (hk : ∀ a, KeepsEl0UserME (f a)) :
    KeepsSysWriteME t r0 ((liftM m : SailME Unit α) >>= f) := by
  intro s ctx hr
  have hctx := (ctx s.regs hr).1
  have h1 := hm s hctx
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
    bind, ExceptT.bind, ExceptT.bindCont, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok a u => rw [o] at h1; dsimp only; exact hk a u h1.1 h1.2
  | error e u => rw [o] at h1; cases e <;> exact h1

private theorem ksw_sailME_run (t : BitVec 5) (s : State) (ctx : SysEl0WriteCtx t s.regs)
    {m : SailME Unit Unit} (h : KeepsSysWriteME t s.regs m) : El0UserOK (SailME.run m s) := by
  have h1 := h s ctx WriteReach.base
  unfold SailME.run PreSail.PreSailME.run
  simp only [bind, EStateM.bind, pure, EStateM.pure, ExceptT.run]
  cases o : m s with
  | ok r u =>
    rw [o] at h1
    cases r with
    | ok a => simp only [El0UserOK]; exact h1
    | error e =>
      cases e with
      | inr a => simp only [El0UserOK]; exact h1
      | inl err =>
        simp only [throw, MonadExceptOf.throw, EStateM.throw]
        cases err <;> exact h1
  | error e u => rw [o] at h1; cases e <;> exact h1

private theorem ksr_currentSecurityState : KeepsSysEl0Read (CurrentSecurityState ()) := by
  intro s ctx
  have h := kr_currentSecurityState_at s ctx.el0 ctx.noRme
  cases o : CurrentSecurityState () s with
  | ok a u => rw [o] at h; exact h
  | error e u => rw [o] at h; cases e <;> exact h

private theorem ksr_getNumEventCounters : KeepsSysEl0Read (GetNumEventCounters ()) := by
  rw [getNumEventCounters_eq]; exact ksr_of_kr (kr_readReg _)

private theorem ksmer_throwUndef {α : Type} :
    KeepsSysEl0MERead (sailThrow (.Error_Undefined ()) : SailME Unit α) := fun _ _ => Or.inl rfl

open Lean Elab Tactic Meta in
elab "ev_bind_lift_const " c:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let prog := t.getAppArgs.back!.consumeMData
  guard (prog.getAppFn.isConstOf ``Bind.bind)
  let args := prog.getAppArgs
  guard (args.size >= 5)
  let lhs := args[args.size - 2]!.consumeMData
  guard (lhs.getAppFn.isConstOf ``liftM || lhs.getAppFn.isConstOf ``MonadLiftT.monadLift ||
         lhs.getAppFn.isConstOf ``MonadLift.monadLift)
  let inner := lhs.getAppArgs.back!.consumeMData
  let name ← resolveGlobalConstNoOverload c
  guard (inner.getAppFn.isConstOf name)

open Lean Elab Tactic Meta in
elab "ev_lift_const " c:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let lhs := t.getAppArgs.back!.consumeMData
  guard (lhs.getAppFn.isConstOf ``liftM || lhs.getAppFn.isConstOf ``MonadLiftT.monadLift ||
         lhs.getAppFn.isConstOf ``MonadLift.monadLift)
  let inner := lhs.getAppArgs.back!.consumeMData
  let name ← resolveGlobalConstNoOverload c
  guard (inner.getAppFn.isConstOf name)

macro "kswp_step" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine kswp_bind _ _ ?_ (fun _ => ?_))
  | (ev_head ite; refine kswp_ite _ _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact kswp_pure _ _ _)
  | (ev_head ArmFull.sailThrow; exact kswp_throwUndef _ _)
  | (ev_lift_const ArmFull.Functions.PMUCounterMask; exact kswp_pmuCounterMask _ _)
  | (ev_lift_const ArmFull.writeReg; exact kswp_writeCd _ _)
  | (ev_lift_const Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact kswp_writeCd _ _)
  | (ev_lift_const ArmFull.Functions.X_set; exact kswp_x_set _ _ _)
  | (apply kswp_of_ksmer; first
      | ksmer_step_no_unfold
      | (apply ksmer_of_ksr; exact ksr_currentSecurityState)
      | (apply ksmer_of_ksr; exact ksr_getNumEventCounters)))

/-- `OSLAR_EL1` (`op0=2, op1=0, crn=1, crm=0, op2=4`) raises Undefined at EL0 before reaching `CheckOSUnlockCatch`. -/
private theorem kr_dbgdscrint_read : KeepsEl0Read (DBGDSCRint_read ()) := by
  unfold DBGDSCRint_read; repeat' kr_step_no_unfold

private theorem ku_dbgdscrint_write (v : BitVec 32) : KeepsEl0User (DBGDSCRint_write v) := by
  unfold DBGDSCRint_write; dsimp only
  repeat' (first
    | ev_beta
    | (ev_head Bind.bind; refine ku_bind ?_ fun _ => ?_)
    | (ev_head ArmFull.readReg; exact kr_to_ku (kr_readReg _))
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact kr_to_ku (kr_readReg _))
    | (ev_head ArmFull.writeReg; exact ku_writeReg_nonPstate _ _ (fun _ => rfl))
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact ku_writeReg_nonPstate _ _ (fun _ => rfl)))

private theorem ku_edscr_write (v : BitVec 32) : KeepsEl0User (EDSCR_write v) := by
  unfold EDSCR_write; dsimp only
  repeat' (first
    | ev_beta
    | (ev_head Bind.bind; refine ku_bind ?_ fun _ => ?_)
    | (ev_head ArmFull.readReg; exact kr_to_ku (kr_readReg _))
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact kr_to_ku (kr_readReg _))
    | (ev_head ArmFull.writeReg; exact ku_writeReg_nonPstate _ _ (fun _ => rfl))
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact ku_writeReg_nonPstate _ _ (fun _ => rfl)))

private theorem kr_dbgdscrext_read : KeepsEl0Read (DBGDSCRext_read ()) := by
  unfold DBGDSCRext_read
  repeat' (first
    | kr_step_no_unfold
    | (ev_head ArmFull.Functions.DBGDSCRint_read; exact kr_dbgdscrint_read))

private theorem ku_dbgdscrext_write (v : BitVec 32) : KeepsEl0User (DBGDSCRext_write v) := by
  unfold DBGDSCRext_write; dsimp only
  repeat' (first
    | ev_beta
    | (ev_head Bind.bind; refine ku_bind ?_ fun _ => ?_)
    | (ev_head ArmFull.readReg; exact kr_to_ku (kr_readReg _))
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact kr_to_ku (kr_readReg _))
    | (ev_head ArmFull.writeReg; exact ku_writeReg_nonPstate _ _ (fun _ => rfl))
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact ku_writeReg_nonPstate _ _ (fun _ => rfl))
    | (ev_head ArmFull.Functions.DBGDSCRint_read; exact kr_to_ku kr_dbgdscrint_read)
    | (ev_head ArmFull.Functions.DBGDSCRint_write; exact ku_dbgdscrint_write _))

private theorem kr_dbgdtr_el0_read__1 : KeepsEl0Read (DBGDTR_EL0_read__1 ()) := by
  unfold DBGDTR_EL0_read__1
  repeat' (first | kr_step_no_unfold | (ev_head ArmFull.Functions.__IMPDEF_boolean; exact kr_impdef_bool_read))

private theorem kume_pmxevtyper_tail (tempxt : BitVec 64) :
    KeepsEl0UserME (do
      let w__92 ← ((do readReg Register.PMSELR_EL0) : SailME Unit (BitVec 64))
      if (((_get_PMSELR_EL0_Type_SEL w__92) == 0b11111#5) : Bool) then
        (do writeReg Register.PMCCFILTR_EL0 (__get_PMCCFILTR_EL0 (Mk_PMCCFILTR_EL0_Type tempxt)))
      else
        (do
          let w__93 ← ((do readReg Register.PMSELR_EL0) : SailME Unit (BitVec 64))
          let pmselr_el0 : Int := (BitVec.toNat (_get_PMSELR_EL0_Type_SEL w__93))
          ArmFull.assert (pmselr_el0 <b 31) "sail-inputs/12-sysregs.sail:748.38-748.39"
          let w__94 ← ((do readReg Register.PMEVTYPER_EL0) : SailME Unit (Vector (BitVec 64) 32))
          writeReg Register.PMEVTYPER_EL0 (vectorUpdate w__94 (Sail.Int.toNatChecked pmselr_el0)
            (__get_PMEVTYPER_EL0 (Mk_PMEVTYPER_EL0_Type tempxt))))) := by
  intro s h0 hn
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map,
    readReg, PreSail.readReg_apply, writeReg, PreSail.writeReg_apply]
  cases hsel : (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs) == 0b11111#5) with
  | true =>
    simp only [ite_true]
    exact ⟨h0, hn⟩
  | false =>
    have hlt : (BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs)) : Int) < 31 := by
      have hne : _get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs) ≠ 0b11111#5 := by
        intro heq; rw [heq] at hsel; exact Bool.false_ne_true (by simpa using hsel.symm)
      have hlt32 := (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs)).isLt
      have hne31 : (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs)).toNat ≠ 31 := by
        intro h31; exact hne (BitVec.eq_of_toNat_eq h31)
      omega
    have hass : ((BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs)) : Int) <b 31) = true := by
      simp only [decide_eq_true_eq]; exact hlt
    simp only [Bool.false_eq_true, ite_false, ArmFull.assert, PreSail.assert, hass, ite_true,
      bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure,
      liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map,
      readReg, PreSail.readReg_apply, writeReg, PreSail.writeReg_apply]
    exact ⟨h0, hn⟩

private def KeepsEl0ReadPost {α : Type} (P : α → Prop) (m : SailM α) : Prop :=
  ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 →
    match m s with
    | .ok a t => t.regs = s.regs ∧ P a
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

private theorem krp_pure {α : Type} {P : α → Prop} (a : α) (ha : P a) :
    KeepsEl0ReadPost P (pure a : SailM α) :=
  fun _ _ _ => ⟨rfl, ha⟩

private theorem krp_bind_read {α β : Type} {P : β → Prop} {m : SailM α} {k : α → SailM β}
    (hm : KeepsEl0Read m) (hk : ∀ a, KeepsEl0ReadPost P (k a)) :
    KeepsEl0ReadPost P (m >>= k) := by
  intro s h0 hn
  have h1 := hm s h0 hn
  simp only [bind, EStateM.bind]
  cases o : m s with
  | ok a u =>
    rw [o] at h1; dsimp only
    have h2 := hk a u (h1 ▸ h0) (h1 ▸ hn)
    cases o2 : k a u with
    | ok b w => rw [o2] at h2; exact ⟨h2.1.trans h1, h2.2⟩
    | error e w => rw [o2] at h2; cases e <;> exact h2
  | error e u => rw [o] at h1; cases e <;> exact h1

private theorem krp_bind_post {α β : Type} {Q : α → Prop} {P : β → Prop} {m : SailM α} {k : α → SailM β}
    (hm : KeepsEl0ReadPost Q m) (hk : ∀ a, Q a → KeepsEl0ReadPost P (k a)) :
    KeepsEl0ReadPost P (m >>= k) := by
  intro s h0 hn
  have h1 := hm s h0 hn
  simp only [bind, EStateM.bind]
  cases o : m s with
  | ok a u =>
    rw [o] at h1; dsimp only
    have h2 := hk a h1.2 u (h1.1 ▸ h0) (h1.1 ▸ hn)
    cases o2 : k a u with
    | ok b w => rw [o2] at h2; exact ⟨h2.1.trans h1.1, h2.2⟩
    | error e w => rw [o2] at h2; cases e <;> exact h2
  | error e u => rw [o] at h1; cases e <;> exact h1

private theorem krp_ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsEl0ReadPost P a) (hb : ¬ c → KeepsEl0ReadPost P b) :
    KeepsEl0ReadPost P (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

private theorem krp_undef_range (ℓ : ChoiceLabel) (lo hi : Int) (hlo : lo ≤ hi) :
    KeepsEl0ReadPost (fun n => lo ≤ n ∧ n ≤ hi) (undefined_range_at ℓ lo hi) := by
  intro s _ _
  unfold undefined_range_at PreSail.undefined_range_at
  simp only [ite_eq_left hlo, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.chooseAt, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get]
  have hlt : ((oracleChoiceSource.chooseAt (.fin (hi - lo).toNat) ℓ s.choiceState : Fin ((hi - lo).toNat + 1)) : Nat) < (hi - lo).toNat + 1 :=
    (oracleChoiceSource.chooseAt (.fin (hi - lo).toNat) ℓ s.choiceState).isLt
  exact ⟨trivial, by omega, by omega⟩

private theorem krp_constrainUnpredictableInteger (lo hi : Int) (w : Unpredictable) (hlo : lo ≤ hi) :
    KeepsEl0ReadPost (fun p => lo ≤ p.2 ∧ p.2 ≤ hi) (ConstrainUnpredictableInteger lo hi w) := by
  unfold ConstrainUnpredictableInteger undefined_Constraint
  have hok : (lo ≤b hi) = true := by simp only [decide_eq_true_eq]; exact hlo
  refine krp_bind_read (kr_assert _ _ hok) fun _ => ?_
  refine krp_bind_read (by
    repeat' (first
      | kr_step_no_unfold
      | (ev_head ArmFull.undefined_range_at; exact kr_undef_range _ _ _ (by decide))
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact kr_chooseAt _ _))) fun _ => ?_
  refine krp_bind_read (by
    repeat' (first
      | kr_step_no_unfold
      | (ev_head ArmFull.undefined_range_at; exact kr_undef_range _ _ _ (by decide))
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact kr_chooseAt _ _))) fun c => ?_
  refine krp_bind_post (krp_bind_read (kr_occLabel _) fun ℓ => krp_undef_range ℓ lo hi hlo) fun v hv => ?_
  exact krp_pure (c, v) hv

private theorem accessible_counters_bounds (s : State) (hel : s.regs.PSTATE.EL = 0#2)
    (hn : s.regs.PSTATE.nRW = 0#1) (hpmu : PmuCountersWellFormed s.regs) :
    match AArch64_GetNumEventCountersAccessible () s with
    | .ok n t => t.regs = s.regs ∧ 0 ≤ n ∧ n ≤ 31
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False := by
  have hstep : ∀ (m : SailM Int) (k : Int → SailM Int),
      KeepsEl0Read m →
      (∀ a u, u.regs = s.regs →
        match k a u with
        | .ok n t => t.regs = u.regs ∧ 0 ≤ n ∧ n ≤ 31
        | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
        | .error _ _ => False) →
      match (m >>= k) s with
      | .ok n t => t.regs = s.regs ∧ 0 ≤ n ∧ n ≤ 31
      | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
      | .error _ _ => False := by
    intro m k hm hk
    have h1 := hm s hel hn
    simp only [bind, EStateM.bind]
    cases o : m s with
    | ok a u =>
      rw [o] at h1; dsimp only
      have h2 := hk a u h1
      cases o2 : k a u with
      | ok n t => rw [o2] at h2; exact ⟨h2.1.trans h1, h2.2⟩
      | error e t => rw [o2] at h2; cases e <;> exact h2
    | error e u => rw [o] at h1; cases e <;> exact h1
  unfold AArch64_GetNumEventCountersAccessible
  rw [getNumEventCounters_eq]
  refine hstep _ _ (kr_bind (kr_occLabel _) fun _ => kr_undef_int _) fun _ u1 hu1 => ?_
  have hpmu1 : PmuCountersWellFormed u1.regs := hu1 ▸ hpmu
  have hread_num : ∀ (k : Int → SailM Int),
      KeepsEl0ReadPost (fun (n : Int) => 0 ≤ n ∧ n ≤ 31) (k (Register.NUM_PMU_COUNTERS.get u1.regs)) →
      match (readReg Register.NUM_PMU_COUNTERS >>= k) u1 with
      | .ok n t => t.regs = u1.regs ∧ 0 ≤ n ∧ n ≤ 31
      | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
      | .error _ _ => False := by
    intro k hk
    simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply]
    have h := hk u1 (hu1 ▸ hel) (hu1 ▸ hn)
    cases o : k (Register.NUM_PMU_COUNTERS.get u1.regs) u1 with
    | ok _ t => rw [o] at h; exact h
    | error e t => rw [o] at h; cases e <;> exact h
  refine hread_num _ ?_
  refine krp_bind_read (by repeat' kr_step_no_unfold) fun w4 => ?_
  refine krp_bind_post ?_ fun (n' : Int) hn' => krp_pure n' hn'
  refine krp_ite (fun _ => ?_) (fun _ => krp_pure _ hpmu1)
  refine krp_bind_read (kr_readReg _) fun w5 => ?_
  refine krp_bind_read (by repeat' kr_step_no_unfold) fun w8 => ?_
  refine krp_ite (fun _ => ?_) (fun _ => krp_pure _ ⟨by omega, by have := (_get_MDCR_EL2_Type_HPMN w5).isLt; omega⟩)
  refine krp_bind_post (krp_constrainUnpredictableInteger 0 _ _ hpmu1.1) fun p hp => ?_
  exact krp_pure p.2 ⟨hp.1, by have := hpmu1.2; omega⟩

private theorem ku_forIn_intRange_pres {P : Regs → Prop} {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β))
    (hstep : ∀ i ∈ range, ∀ b, ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → P s.regs →
      match body i b s with
      | .ok _ t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1 ∧ P t.regs
      | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
      | .error _ _ => False) :
    ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → P s.regs →
      match (forIn (m := SailM) range init body) s with
      | .ok _ t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1 ∧ P t.regs
      | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
      | .error _ _ => False := by
  have hloop : ∀ (b : β) (idx : Int) (aligned : (idx - range.start) % range.step = 0),
      ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → P s.regs →
      match IntRange.forIn'.loop range (fun i _ x => body i x) b idx aligned s with
      | .ok _ t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1 ∧ P t.regs
      | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
      | .error _ _ => False := by
    intro b idx aligned
    induction b, idx, aligned using IntRange.forIn'.loop.induct range with
    | case1 b idx aligned hin ih =>
      intro s h0 hn hp
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left hin]
      have h1 := hstep idx hin b s h0 hn hp
      simp only [bind, EStateM.bind]
      cases o : body idx b s with
      | ok res u =>
        rw [o] at h1
        cases res with
        | done b' => exact h1
        | yield b' => exact ih b' u h1.1 h1.2.1 h1.2.2
      | error e u =>
        rw [o] at h1
        cases e <;> exact h1
    | case2 b idx aligned hout =>
      intro s h0 hn hp
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right hout]
      exact ⟨h0, hn, hp⟩
  intro s h0 hn hp
  exact hloop init range.start (by simp) s h0 hn hp

private theorem ku_pmuEvent__2_pres (pmuevent : BitVec 16) (inc idx : Int) (h0 : 0 ≤ idx) (h31 : idx < 31) :
    ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 →
      (PmuCountersWellFormed s.regs ∧ featureAt s.regs .FEAT_AA64EL0 = true) →
      match PMUEvent__2 pmuevent inc idx s with
      | .ok _ t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1 ∧
          (PmuCountersWellFormed t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true)
      | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
      | .error _ _ => False := by
  intro s hel hn hp
  unfold PMUEvent__2
  have ha32 : ((0 ≤b idx) && (idx <b 32)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have ha31 : ((0 ≤b idx) && (idx <b 31)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hpmu3 : KeepsEl0Read (HavePMUv3 ()) := by unfold HavePMUv3; exact kr_isFeatureImplemented _
  have hb := hpmu3 s hel hn
  simp only [bind, EStateM.bind]
  cases o : HavePMUv3 () s with
  | error e u => rw [o] at hb; cases e <;> exact hb
  | ok b0 u =>
    rw [o] at hb
    cases b0 with
    | false =>
      simp only [Bool.not_false, ite_true, pure, EStateM.pure]
      exact ⟨hb ▸ hel, hb ▸ hn, hb ▸ hp⟩
    | true =>
      have hu32 : UsingAArch32 () u = .ok false u :=
        IsaWitness.Std.usingAArch32_run u (hb ▸ hn) (hb ▸ hp.2)
      simp only [bind, EStateM.bind, Bool.not_true, Bool.false_eq_true, ite_false, hu32,
        ArmFull.assert, PreSail.assert, ha32, ha31, ite_true, pure, EStateM.pure,
        readReg, PreSail.readReg_apply, writeReg, PreSail.writeReg_apply]
      by_cases hc : ((_get_PMEVTYPER_EL0_Type_evtCount (GetElem?.getElem! (Register.PMEVTYPER_EL0.get u.regs) (Sail.Int.toNatChecked idx))) == pmuevent) = true
      · simp only [hc, ite_true, writeReg, PreSail.writeReg_apply, readReg, PreSail.readReg_apply,
          bind, EStateM.bind, pure, EStateM.pure]
        exact ⟨hb ▸ hel, hb ▸ hn, hb ▸ hp⟩
      · simp only [hc, Bool.false_eq_true, ite_false]
        exact ⟨hb ▸ hel, hb ▸ hn, hb ▸ hp⟩

private theorem ku_clearEventCounters_pres (s : State) (hel : s.regs.PSTATE.EL = 0#2)
    (hn : s.regs.PSTATE.nRW = 0#1) (hpmu : PmuCountersWellFormed s.regs) :
    match AArch64_ClearEventCounters () s with
    | .ok _ t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1 ∧ PmuCountersWellFormed t.regs
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False := by
  unfold AArch64_ClearEventCounters
  have hacc := accessible_counters_bounds s hel hn hpmu
  simp only [bind, EStateM.bind]
  cases o : AArch64_GetNumEventCountersAccessible () s with
  | ok counters u =>
    rw [o] at hacc
    by_cases hnz : (counters != 0) = true
    · simp only [hnz, ite_true]
      let rng : IntRange := [0:(counters -i 1):1]i
      let body : Int → Unit → SailM (ForInStep Unit) := fun idx _ => do
        ArmFull.assert ((0 ≤b idx) && (idx <b 32)) "sail-inputs/03-v8_base.sail:34407.64-34407.65"
        let w__0 ← ((do readReg Register.PMEVCNTR_EL0) : SailM (Vector (BitVec 64) 32))
        writeReg Register.PMEVCNTR_EL0 (vectorUpdate w__0 (Sail.Int.toNatChecked idx) (Zeros (n := 64)))
        pure (.yield ())
      have hloop := ku_forIn_intRange_pres (P := PmuCountersWellFormed) rng () body (fun i hi _ u' h0' hn' hp' => by
        simp only [rng, Membership.mem, show (1 : Int) > 0 by decide, ite_true] at hi
        have hi0 : 0 ≤ i := hi.1.1
        have hi32 : i < 32 := by have := hi.1.2; omega
        have ha : ((0 ≤b i) && (i <b 32)) = true := by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        simp only [body, bind, EStateM.bind, pure, EStateM.pure, ArmFull.assert, PreSail.assert, ha, ite_true,
          readReg, PreSail.readReg_apply, writeReg, PreSail.writeReg_apply]
        exact ⟨h0', hn', hp'⟩) u (hacc.1 ▸ hel) (hacc.1 ▸ hn) (hacc.1 ▸ hpmu)
      simp only [bind, EStateM.bind, pure, EStateM.pure]
      cases o2 : forIn (m := SailM) rng () body u with
      | ok _ w => rw [o2] at hloop; exact hloop
      | error e w => rw [o2] at hloop; cases e <;> exact hloop
    · simp only [hnz, Bool.false_eq_true, ite_false, pure, EStateM.pure]
      exact ⟨hacc.1 ▸ hel, hacc.1 ▸ hn, hacc.1 ▸ hpmu⟩
  | error e u =>
    rw [o] at hacc; cases e <;> exact hacc

private theorem ku_pmuSwIncrement_pres (sw_incr : BitVec 32) (s : State) (hel : s.regs.PSTATE.EL = 0#2)
    (hn : s.regs.PSTATE.nRW = 0#1) (hp : PmuCountersWellFormed s.regs ∧ featureAt s.regs .FEAT_AA64EL0 = true) :
    match AArch64_PMUSwIncrement sw_incr s with
    | .ok _ t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1 ∧
        (PmuCountersWellFormed t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true)
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False := by
  unfold AArch64_PMUSwIncrement
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, pure, EStateM.pure]
  have hbody : match (AArch64_GetNumEventCountersAccessible () >>= fun counters =>
      if ((counters != 0) : Bool) then
        (do
          let mut loop_vars := ()
          for idx in [0:(counters -i 1):1]i do
            let () := loop_vars
            loop_vars ← do
              ArmFull.assert ((0 ≤b idx) && (idx <b 32)) "sail-inputs/03-v8_base.sail:34423.64-34423.65"
              if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access sw_incr (Sail.Int.toNatChecked idx))])) == 1#1) : Bool) then
                PMUEvent__2 PMU_EVENT_SW_INCR 1 idx
              else pure ()
          pure loop_vars)
      else pure ()) s with
    | .ok _ t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1 ∧
        (PmuCountersWellFormed t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true)
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False := by
    have hacc := accessible_counters_bounds s hel hn hp.1
    simp only [bind, EStateM.bind]
    cases o : AArch64_GetNumEventCountersAccessible () s with
    | ok counters u =>
      rw [o] at hacc
      by_cases hnz : (counters != 0) = true
      · simp only [hnz, ite_true]
        let rng : IntRange := [0:(counters -i 1):1]i
        let body : Int → Unit → SailM (ForInStep Unit) := fun idx _ => do
          ArmFull.assert ((0 ≤b idx) && (idx <b 32)) "sail-inputs/03-v8_base.sail:34423.64-34423.65"
          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access sw_incr (Sail.Int.toNatChecked idx))])) == 1#1) : Bool) then
            PMUEvent__2 PMU_EVENT_SW_INCR 1 idx
          else pure ()
          pure (.yield ())
        have hloop := ku_forIn_intRange_pres
          (P := fun r => PmuCountersWellFormed r ∧ featureAt r .FEAT_AA64EL0 = true) rng () body
          (fun i hi _ u' h0' hn' hp' => by
            simp only [rng, Membership.mem, show (1 : Int) > 0 by decide, ite_true] at hi
            have hi0 : 0 ≤ i := hi.1.1
            have hi31 : i < 31 := by have := hi.1.2; omega
            have ha : ((0 ≤b i) && (i <b 32)) = true := by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
            simp only [body, bind, EStateM.bind, pure, EStateM.pure, ArmFull.assert, PreSail.assert, ha, ite_true]
            by_cases hbit : (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access sw_incr (Sail.Int.toNatChecked i))])) == 1#1) : Bool) = true
            · simp only [hbit, ite_true, bind, EStateM.bind, pure, EStateM.pure]
              have hev := ku_pmuEvent__2_pres PMU_EVENT_SW_INCR 1 i hi0 hi31 u' h0' hn' hp'
              cases o3 : PMUEvent__2 PMU_EVENT_SW_INCR 1 i u' with
              | ok _ w => rw [o3] at hev; exact hev
              | error e w => rw [o3] at hev; cases e <;> exact hev
            · simp only [hbit, Bool.false_eq_true, ite_false]
              exact ⟨h0', hn', hp'⟩) u (hacc.1 ▸ hel) (hacc.1 ▸ hn) (hacc.1 ▸ hp)
        simp only [bind, EStateM.bind, pure, EStateM.pure]
        cases o2 : forIn (m := SailM) rng () body u with
        | ok _ w => rw [o2] at hloop; exact hloop
        | error e w => rw [o2] at hloop; cases e <;> exact hloop
      · simp only [hnz, Bool.false_eq_true, ite_false, pure, EStateM.pure]
        exact ⟨hacc.1 ▸ hel, hacc.1 ▸ hn, hacc.1 ▸ hp⟩
    | error e u =>
      rw [o] at hacc; cases e <;> exact hacc
  by_cases h1 : ((_get_PMCR_EL0_Type_E (Register.PMCR_EL0.get s.regs) == 0#1) : Bool) = true
  · simp only [h1, ite_true, bind, EStateM.bind, pure, EStateM.pure, readReg, PreSail.readReg_apply]
    by_cases h2 : ((_get_MDCR_EL2_Type_HPME (Register.MDCR_EL2.get s.regs) == 0#1) : Bool) = true
    · simp only [h2, ite_true]
      exact ⟨hel, hn, hp⟩
    · simp only [h2, Bool.false_eq_true, ite_false]
      exact hbody
  · simp only [h1, Bool.false_eq_true, ite_false, bind, EStateM.bind, pure, EStateM.pure]
    exact hbody

private theorem ksw_ite_true (t : BitVec 5) (r0 : Regs) {α : Type} {c : Prop} [Decidable c]
    {a b : SailME Unit α} (hc : c) (ha : KeepsSysWriteME t r0 a) :
    KeepsSysWriteME t r0 (if c then a else b) := by
  simpa only [ite_eq_left hc] using ha

private theorem ksw_ite_false (t : BitVec 5) (r0 : Regs) {α : Type} {c : Prop} [Decidable c]
    {a b : SailME Unit α} (hc : ¬ c) (hb : KeepsSysWriteME t r0 b) :
    KeepsSysWriteME t r0 (if c then a else b) := by
  simpa only [ite_eq_right hc] using hb

theorem sysRegWriteOslarEl1_el0UserOK (t : BitVec 5) (s : State) (ctx : SysEl0WriteCtx t s.regs) :
    El0UserOK (AArch64_SysRegWrite 2 0 1 0 4 t.toNat s) := by
  have hauto : ∀ el u, u.regs.PSTATE.EL = 0#2 →
      AArch64_AutoGen_SysRegWrite el 2#2 0#3 1#4 4#3 0#4 t.toNat u =
        .error (.User (.Error_Undefined ())) u := by
    intro el u hel
    unfold AArch64_AutoGen_SysRegWrite
    have hs0 : AArch64_AutoGen_SysRegWrite__seg0 el 2#2 0#3 1#4 4#3 0#4 t.toNat u =
        .error (.User (.Error_Undefined ())) u := by
      unfold AArch64_AutoGen_SysRegWrite__seg0
      have hleaf := SystemEl0Undefined.OSLAR_EL1_SysRegWrite_749a6107662da2a0_el0 el 2#2 0#3 1#4 4#3 0#4 t.toNat u hel
      simp (config := {decide := true}) only [Bool.false_eq_true, ite_false, ite_true]
      simp only [bind, EStateM.bind, pure, EStateM.pure, hleaf]
    simp only [bind, EStateM.bind, hs0]
  have hauto_err : ∀ el (f : Unit → SailME Unit Unit), KeepsSysWriteME t s.regs
      ((liftM (AArch64_AutoGen_SysRegWrite el (integer_subrange 2 1 0) (integer_subrange 0 2 0)
        (integer_subrange 1 3 0) (integer_subrange 4 2 0) (integer_subrange 0 3 0) t.toNat) : SailME Unit Unit) >>= f) := by
    intro el f s' ctx' hr'
    have hctx' := (ctx' s'.regs hr').1
    have h1 : integer_subrange 2 1 0 = 2#2 := rfl
    have h2 : integer_subrange 0 2 0 = 0#3 := rfl
    have h3 : integer_subrange 1 3 0 = 1#4 := rfl
    have h4 : integer_subrange 4 2 0 = 4#3 := rfl
    have h5 : integer_subrange 0 3 0 = 0#4 := rfl
    simp only [h1, h2, h3, h4, h5, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, ExceptT.mk,
      Functor.map, EStateM.map, bind, ExceptT.bind, ExceptT.bindCont, EStateM.bind, pure, EStateM.pure,
      hauto el s' hctx'.el0]
    exact Or.inl trivial
  have ht0 : (0 : Int) ≤ t.toNat := by omega
  have ht31 : (t.toNat : Int) ≤ 31 := by omega
  unfold AArch64_SysRegWrite
  refine ksw_sailME_run t s ctx ?_
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | (ev_bind_lift_const ArmFull.Functions.AArch64_AutoGen_SysRegWrite; exact hauto_err _ _)
        | (refine ksw_bind_pres t s.regs ?_ (fun _ => ?_); focus ((repeat' kswp_step); done)))
    | (ev_head ite; first
        | refine ksw_ite_false t s.regs (by decide) ?_
        | refine ksw_ite_true t s.regs (by decide) ?_
        | refine ksw_ite t s.regs (fun _ => ?_) (fun _ => ?_))
    | split)

private def KeepsSysEl0Pres (P : Regs → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s, SysEl0Ctx s.regs → P s.regs →
    match m s with
    | .ok _ t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1 ∧ P t.regs
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

private theorem ksep_pure {P : Regs → Prop} {α : Type} (a : α) :
    KeepsSysEl0Pres P (pure a : SailM α) :=
  fun _ ctx hp => ⟨ctx.el0, ctx.a64, hp⟩

private theorem ksep_throwUndef {P : Regs → Prop} {α : Type} :
    KeepsSysEl0Pres P (sailThrow (.Error_Undefined ()) : SailM α) :=
  fun _ _ _ => Or.inl rfl

private theorem ksep_bind_read {P : Regs → Prop} {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsSysEl0Read m) (hk : ∀ a, KeepsSysEl0Pres P (k a)) :
    KeepsSysEl0Pres P (m >>= k) := by
  intro s ctx hp
  have h1 := hm s ctx
  simp only [bind, EStateM.bind]
  cases o : m s with
  | ok a u => rw [o] at h1; exact hk a u (h1 ▸ ctx) (h1 ▸ hp)
  | error e u => rw [o] at h1; cases e <;> exact h1

private theorem ksep_ite {P : Regs → Prop} {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsSysEl0Pres P a) (hb : ¬ c → KeepsSysEl0Pres P b) :
    KeepsSysEl0Pres P (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

private theorem ksep_trap {P : Regs → Prop} (target : BitVec 2) (ec : Int)
    (ht : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29) :
    KeepsSysEl0Pres P (AArch64_SystemAccessTrap target ec) := by
  intro s ctx _
  have h := ksr_trap target ec ht hec s ctx
  cases o : AArch64_SystemAccessTrap target ec s with
  | ok a u => exact False.elim (systemAccessTrap_noOk target ec s a u o)
  | error e u => rw [o] at h; cases e <;> exact h

private theorem ksep_writeReg {P : Regs → Prop} {α : Type} (r : RegisterRef Regs α) (v : α)
    (hpstate : ∀ regs, (r.set v regs).PSTATE = regs.PSTATE)
    (hP : ∀ regs, P regs → P (r.set v regs)) :
    KeepsSysEl0Pres P (writeReg r v) := by
  intro s ctx hp
  simp only [writeReg, PreSail.writeReg_apply]
  exact ⟨(congrArg (·.EL) (hpstate s.regs)).trans ctx.el0,
         (congrArg (·.nRW) (hpstate s.regs)).trans ctx.a64,
         hP s.regs hp⟩

private theorem ksep_bind_readPstate {P : Regs → Prop} {α : Type} {k : ProcState → SailM α}
    (hk : ∀ p : ProcState, p.EL = 0#2 → p.nRW = 0#1 → KeepsSysEl0Pres P (k p)) :
    KeepsSysEl0Pres P (readReg Register.PSTATE >>= k) := by
  intro s ctx hp
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, Std.pstate_get]
  exact hk s.regs.PSTATE ctx.el0 ctx.a64 s ctx hp

private theorem ksep_of_ksr {P : Regs → Prop} {α : Type} {m : SailM α}
    (hm : KeepsSysEl0Read m) : KeepsSysEl0Pres P m := by
  intro s ctx hp
  have h := hm s ctx
  cases o : m s with
  | ok a u => rw [o] at h; exact ⟨h ▸ ctx.el0, h ▸ ctx.a64, h ▸ hp⟩
  | error e u => rw [o] at h; cases e <;> exact h

private def KeepsEl0UserPresME (P : Regs → Prop) {α : Type} (m : SailME Unit α) : Prop :=
  ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → P s.regs →
    match m s with
    | .ok (.ok _) u => u.regs.PSTATE.EL = 0#2 ∧ u.regs.PSTATE.nRW = 0#1 ∧ P u.regs
    | .ok (.error (.inr _)) u => u.regs.PSTATE.EL = 0#2 ∧ u.regs.PSTATE.nRW = 0#1
    | .ok (.error (.inl (.User e))) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .ok (.error (.inl _)) _ => False
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

private theorem kupme_pure {P : Regs → Prop} {α : Type} (a : α) :
    KeepsEl0UserPresME P (pure a : SailME Unit α) :=
  fun _ h0 hn hp => ⟨h0, hn, hp⟩

private theorem kupme_bind {P : Regs → Prop} {α β : Type} {m : SailME Unit α} {k : α → SailME Unit β}
    (hm : KeepsEl0UserPresME P m) (hk : ∀ a, KeepsEl0UserPresME P (k a)) :
    KeepsEl0UserPresME P (m >>= k) := by
  intro s h0 hn hp
  have h1 := hm s h0 hn hp
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok r u =>
    rw [o] at h1; dsimp only
    cases r with
    | error e => dsimp only; cases e with
      | inr _ => exact h1
      | inl err => cases err <;> exact h1
    | ok a => dsimp only; exact hk a u h1.1 h1.2.1 h1.2.2
  | error e u => rw [o] at h1; cases e <;> exact h1

private theorem kupme_ite {P : Regs → Prop} {α : Type} {c : Prop} [Decidable c] {a b : SailME Unit α}
    (ha : c → KeepsEl0UserPresME P a) (hb : ¬ c → KeepsEl0UserPresME P b) :
    KeepsEl0UserPresME P (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

private theorem kupme_of_kr {P : Regs → Prop} {α : Type} {m : SailM α}
    (hm : KeepsEl0Read m) : KeepsEl0UserPresME P (liftM m : SailME Unit α) := by
  intro s h0 hn hp
  have h := hm s h0 hn
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map]
  cases o : m s with
  | ok a u => rw [o] at h; exact ⟨h ▸ h0, h ▸ hn, h ▸ hp⟩
  | error e u => rw [o] at h; cases e <;> exact h

private theorem kupme_writeReg {P : Regs → Prop} {α : Type} (r : RegisterRef Regs α) (v : α)
    (hpstate : ∀ regs, (r.set v regs).PSTATE = regs.PSTATE)
    (hP : ∀ regs, P regs → P (r.set v regs)) :
    KeepsEl0UserPresME P (liftM (writeReg r v) : SailME Unit Unit) := by
  intro s h0 hn hp
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
    writeReg, PreSail.writeReg_apply]
  exact ⟨(congrArg (·.EL) (hpstate s.regs)).trans h0,
         (congrArg (·.nRW) (hpstate s.regs)).trans hn,
         hP s.regs hp⟩

private theorem kupme_x_set {P : Regs → Prop} (t : Int) (v : BitVec 64) (ht0 : 0 ≤ t) (ht31 : t ≤ 31)
    (hP : ∀ (t' : BitVec 5) (r : Regs), P r → P (setGprRegs t'.toNat v r)) :
    KeepsEl0UserPresME P (liftM (X_set t 64 v) : SailME Unit Unit) := by
  intro s h0 hn hp
  let bv : BitVec 5 := BitVec.ofNat 5 t.toNat
  have hbv : (bv.toNat : Int) = t := by
    change ((t.toNat % 32 : Nat) : Int) = t; omega
  have heq := x_set_64_eq bv v s
  rw [hbv] at heq
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map, heq]
  have hpst : (setGprRegs bv.toNat v s.regs).PSTATE = s.regs.PSTATE := by
    unfold setGprRegs; split <;> rfl
  exact ⟨(congrArg (·.EL) hpst).trans h0, (congrArg (·.nRW) hpst).trans hn, hP bv s.regs hp⟩

private theorem ksw_bind_ksep {P : Regs → Prop} (t : BitVec 5) (r0 : Regs) {α β : Type}
    {m : SailM α} {f : α → SailME Unit β}
    (hP_pre : ∀ r, WriteReach t r0 r → P r)
    (hm : KeepsSysEl0Pres P m) (hk : ∀ a, KeepsEl0UserPresME P (f a)) :
    KeepsSysWriteME t r0 ((liftM m : SailME Unit α) >>= f) := by
  intro s ctx hr
  have hctx := (ctx s.regs hr).1
  have h1 := hm s hctx (hP_pre s.regs hr)
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
    bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok a u =>
    rw [o] at h1; dsimp only
    have h2 := hk a u h1.1 h1.2.1 h1.2.2
    cases o2 : f a u with
    | ok res w =>
      rw [o2] at h2
      cases res with
      | ok _ => exact ⟨h2.1, h2.2.1⟩
      | error e => cases e with
        | inr _ => exact h2
        | inl err => cases err <;> exact h2
    | error e w => rw [o2] at h2; cases e <;> exact h2
  | error e u => rw [o] at h1; cases e <;> exact h1

private theorem kupme_of_pmu_tail {m : SailM Unit}
    (hm : ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → PmuCountersWellFormed s.regs →
      El0UserOK (m s))
    (hpmu : ∀ s u, m s = .ok () u → PmuCountersWellFormed s.regs → PmuCountersWellFormed u.regs) :
    KeepsEl0UserPresME PmuCountersWellFormed (liftM m : SailME Unit Unit) := by
  intro s h0 hn hp
  have h := hm s h0 hn hp
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map]
  cases o : m s with
  | ok _ u => rw [o] at h; exact ⟨h.1, h.2, hpmu s u o hp⟩
  | error e u => rw [o] at h; cases e <;> exact h

private theorem ksw_bind_ksep_ku {P : Regs → Prop} (t : BitVec 5) (r0 : Regs) {α β : Type}
    {m : SailM α} {f : α → SailME Unit β}
    (hP_pre : ∀ r, WriteReach t r0 r → P r)
    (hm : KeepsSysEl0Pres P m)
    (hk : ∀ a, ∀ u, u.regs.PSTATE.EL = 0#2 → u.regs.PSTATE.nRW = 0#1 → P u.regs →
      match f a u with
      | .ok (.ok _) w => w.regs.PSTATE.EL = 0#2 ∧ w.regs.PSTATE.nRW = 0#1
      | .ok (.error (.inr _)) w => w.regs.PSTATE.EL = 0#2 ∧ w.regs.PSTATE.nRW = 0#1
      | .ok (.error (.inl (.User e))) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
      | .ok (.error (.inl _)) _ => False
      | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
      | .error _ _ => False) :
    KeepsSysWriteME t r0 ((liftM m : SailME Unit α) >>= f) := by
  intro s ctx hr
  have hctx := (ctx s.regs hr).1
  have h1 := hm s hctx (hP_pre s.regs hr)
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
    bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok a u => rw [o] at h1; dsimp only; exact hk a u h1.1 h1.2.1 h1.2.2
  | error e u => rw [o] at h1; cases e <;> exact h1

private theorem kupme_tail_to_el0 {P : Regs → Prop} {α β : Type} {m : SailME Unit α} {k : α → SailME Unit β}
    (hm : ∀ u, u.regs.PSTATE.EL = 0#2 → u.regs.PSTATE.nRW = 0#1 → P u.regs →
      match m u with
      | .ok (.ok _) w => w.regs.PSTATE.EL = 0#2 ∧ w.regs.PSTATE.nRW = 0#1
      | .ok (.error (.inr _)) w => w.regs.PSTATE.EL = 0#2 ∧ w.regs.PSTATE.nRW = 0#1
      | .ok (.error (.inl (.User e))) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
      | .ok (.error (.inl _)) _ => False
      | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
      | .error _ _ => False)
    (hk : ∀ a, KeepsEl0UserME (k a)) :
    ∀ u, u.regs.PSTATE.EL = 0#2 → u.regs.PSTATE.nRW = 0#1 → P u.regs →
      match (m >>= k) u with
      | .ok (.ok _) w => w.regs.PSTATE.EL = 0#2 ∧ w.regs.PSTATE.nRW = 0#1
      | .ok (.error (.inr _)) w => w.regs.PSTATE.EL = 0#2 ∧ w.regs.PSTATE.nRW = 0#1
      | .ok (.error (.inl (.User e))) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
      | .ok (.error (.inl _)) _ => False
      | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
      | .error _ _ => False := by
  intro u h0 hn hp
  have h1 := hm u h0 hn hp
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure]
  cases o : m u with
  | ok r w =>
    rw [o] at h1; dsimp only
    cases r with
    | error e => dsimp only; cases e with
      | inr _ => exact h1
      | inl err => cases err <;> exact h1
    | ok a => dsimp only; exact hk a w h1.1 h1.2
  | error e w => rw [o] at h1; cases e <;> exact h1

private def KeepsEl0Pres (P : Regs → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → P s.regs →
    match m s with
    | .ok _ t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1 ∧ P t.regs
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

private theorem kep_pure {P : Regs → Prop} {α : Type} (a : α) :
    KeepsEl0Pres P (pure a : SailM α) :=
  fun _ h0 hn hp => ⟨h0, hn, hp⟩

private theorem kep_of_kr {P : Regs → Prop} {α : Type} {m : SailM α} (hm : KeepsEl0Read m) :
    KeepsEl0Pres P m := by
  intro s h0 hn hp
  have h := hm s h0 hn
  cases o : m s with
  | ok _ t => rw [o] at h; exact ⟨h ▸ h0, h ▸ hn, h ▸ hp⟩
  | error e t => rw [o] at h; cases e <;> exact h

private theorem kep_bind {P : Regs → Prop} {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsEl0Pres P m) (hk : ∀ a, KeepsEl0Pres P (k a)) :
    KeepsEl0Pres P (m >>= k) := by
  intro s h0 hn hp
  have h1 := hm s h0 hn hp
  simp only [bind, EStateM.bind]
  cases o : m s with
  | ok a u => rw [o] at h1; exact hk a u h1.1 h1.2.1 h1.2.2
  | error e u => rw [o] at h1; cases e <;> exact h1

private theorem kep_ite {P : Regs → Prop} {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsEl0Pres P a) (hb : ¬ c → KeepsEl0Pres P b) :
    KeepsEl0Pres P (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

private theorem kep_writeReg {P : Regs → Prop} {α : Type} (r : RegisterRef Regs α) (v : α)
    (hpst : ∀ regs, (r.set v regs).PSTATE = regs.PSTATE)
    (hP : ∀ regs, P regs → P (r.set v regs)) :
    KeepsEl0Pres P (writeReg r v) := by
  intro s h0 hn hp
  simp only [writeReg, PreSail.writeReg_apply]
  exact ⟨(congrArg (·.EL) (hpst s.regs)).trans h0, (congrArg (·.nRW) (hpst s.regs)).trans hn, hP s.regs hp⟩

private theorem ksep_set_PMCR_EL0 (v : BitVec 64) : KeepsSysEl0Pres PmuCountersWellFormed (__set_PMCR_EL0 v) := by
  have h : KeepsEl0Pres PmuCountersWellFormed (__set_PMCR_EL0 v) := by
    unfold __set_PMCR_EL0; dsimp only
    repeat' (first
      | ev_beta
      | ev_jp
      | ev_hyp
      | (ev_head Bind.bind; refine kep_bind ?_ fun _ => ?_)
      | (ev_head ite; refine kep_ite (fun _ => ?_) (fun _ => ?_))
      | (ev_head Pure.pure; exact kep_pure _)
      | (ev_head ArmFull.readReg; exact kep_of_kr (kr_readReg _))
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact kep_of_kr (kr_readReg _))
      | (ev_head ArmFull.Functions.IsFeatureImplemented; exact kep_of_kr (kr_isFeatureImplemented _))
      | (ev_head ArmFull.writeReg; exact kep_writeReg _ _ (fun _ => rfl) (fun _ hp => hp))
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact kep_writeReg _ _ (fun _ => rfl) (fun _ hp => hp)))
  exact fun s ctx hp => h s ctx.el0 ctx.a64 hp

private theorem ksep_pmcr (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0Pres PmuCountersWellFormed (PMCR_EL0_SysRegWrite_2f94c2f617db2cff el op0 op1 CRn op2 CRm t) := by
  unfold PMCR_EL0_SysRegWrite_2f94c2f617db2cff
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | refine ksep_bind_readPstate fun _ _ _ => ?_
        | (refine ksep_bind_read ?_ fun _ => ?_; focus ((repeat' ksr_step_no_unfold); done)))
    | (ev_head ite; refine ksep_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head Pure.pure; exact ksep_pure _)
    | (ev_head ArmFull.sailThrow; exact ksep_throwUndef)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.throw; exact ksep_throwUndef)
    | (ev_head ArmFull.Functions.AArch64_SystemAccessTrap;
        exact ksep_trap _ _ (by decide) (by decide))
    | (ev_head ArmFull.Functions.__set_PMCR_EL0; exact ksep_set_PMCR_EL0 _)
    | (ev_head ArmFull.writeReg;
        exact ksep_writeReg _ _ (fun _ => rfl) (fun _ h => h))
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
        exact ksep_writeReg _ _ (fun _ => rfl) (fun _ h => h))
    | (apply ksep_of_ksr; focus ((repeat' ksr_step_no_unfold); done)))

private theorem ksep_pmswinc (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0Pres (fun r => PmuCountersWellFormed r ∧ featureAt r .FEAT_AA64EL0 = true) (PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a el op0 op1 CRn op2 CRm t) := by
  unfold PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | refine ksep_bind_readPstate fun _ _ _ => ?_
        | (refine ksep_bind_read ?_ fun _ => ?_; focus ((repeat' ksr_step_no_unfold); done)))
    | (ev_head ite; refine ksep_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head Pure.pure; exact ksep_pure _)
    | (ev_head ArmFull.sailThrow; exact ksep_throwUndef)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.throw; exact ksep_throwUndef)
    | (ev_head ArmFull.Functions.AArch64_SystemAccessTrap;
        exact ksep_trap _ _ (by decide) (by decide))
    | (ev_head ArmFull.writeReg;
        exact ksep_writeReg _ _ (fun _ => rfl) (fun _ h => h))
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
        exact ksep_writeReg _ _ (fun _ => rfl) (fun _ h => h))
    | (apply ksep_of_ksr; focus ((repeat' ksr_step_no_unfold); done)))

private theorem pmxevcntr_pres (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (ht0 : 0 ≤ t) (ht31 : t ≤ 31)
    (s : State) (ctx : SysEl0Ctx s.regs) (hfgt : featureAt s.regs .FEAT_FGT = true) :
    match PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534 el op0 op1 CRn op2 CRm t s with
    | .ok _ u => u.regs.PSTATE.EL = 0#2 ∧ u.regs.PSTATE.nRW = 0#1 ∧
        (BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get u.regs)) : Int) < 31
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False := by
  let P : Regs → Prop := fun r =>
    (BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get r)) : Int) < 31
  have hmain : KeepsSysEl0Pres (fun r => featureAt r .FEAT_FGT = true)
      (PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534 el op0 op1 CRn op2 CRm t) → True := fun _ => trivial
  by_cases hsel : P s.regs
  · have hlt_pres : KeepsSysEl0Pres P (PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534 el op0 op1 CRn op2 CRm t) := by
      unfold PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534
      repeat' (first
        | ev_beta
        | ev_jp
        | ev_hyp
        | (ev_head Bind.bind; first
            | refine ksep_bind_readPstate fun _ _ _ => ?_
            | (refine ksep_bind_read ?_ fun _ => ?_; focus ((repeat' ksr_step_no_unfold); done)))
        | (ev_head ite; refine ksep_ite (fun _ => ?_) (fun _ => ?_))
        | (ev_head Pure.pure; exact ksep_pure _)
        | (ev_head ArmFull.sailThrow; exact ksep_throwUndef)
        | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.throw; exact ksep_throwUndef)
        | (ev_head ArmFull.Functions.AArch64_SystemAccessTrap;
            exact ksep_trap _ _ (by decide) (by decide))
        | (ev_head ArmFull.writeReg;
            exact ksep_writeReg _ _ (fun _ => rfl) (fun _ h => h))
        | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
            exact ksep_writeReg _ _ (fun _ => rfl) (fun _ h => h))
        | (apply ksep_of_ksr; focus ((repeat' ksr_step_no_unfold); done)))
    have hres := hlt_pres s ctx hsel
    cases o : PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534 el op0 op1 CRn op2 CRm t s with
    | ok _ u => rw [o] at hres; exact hres
    | error e u => rw [o] at hres; cases e <;> exact hres
  · have hge : ((BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs)) ≥b 31) : Bool) = true := by
      simp only [decide_eq_true_eq]; change ¬ ((BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs)) : Int) < 31) at hsel; omega
    let Q : {α : Type} → SailM α → Prop := fun m =>
      ∀ u, u.regs = s.regs →
        match m u with
        | .ok _ w => w.regs.PSTATE.EL = 0#2 ∧ w.regs.PSTATE.nRW = 0#1 ∧ P w.regs
        | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
        | .error _ _ => False
    have hread_step : ∀ {α β : Type} {m : SailM α} {k : α → SailM β},
        KeepsEl0Read m → (∀ a, Q (k a)) → Q (m >>= k) := by
      intro α β m k hm hk u hu
      have h1 := hm u (hu ▸ ctx.el0) (hu ▸ ctx.a64)
      simp only [bind, EStateM.bind]
      cases o : m u with
      | ok a w => rw [o] at h1; exact hk a w (h1.trans hu)
      | error e w => rw [o] at h1; cases e <;> exact h1
    have hge_pres : Q (PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534 el op0 op1 CRn op2 CRm t) := by
      unfold PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534
      refine hread_step (kr_readReg _) fun _ => ?_; try dsimp only
      refine hread_step kr_edscr_read fun _ => ?_; try dsimp only
      refine hread_step (kr_readReg _) fun _ => ?_; try dsimp only
      refine hread_step (kr_readReg _) fun _ => ?_; try dsimp only
      refine hread_step (kr_readReg _) fun _ => ?_; try dsimp only
      refine hread_step (kr_readReg _) fun _ => ?_; try dsimp only
      refine hread_step (kr_readReg _) fun _ => ?_; try dsimp only
      refine hread_step (kr_readReg _) fun _ => ?_; try dsimp only
      intro u hu
      simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, hu, hge, ite_true,
        IsaWitness.Std.feature_run, hfgt]
      simp [sailThrow, PreSail.sailThrow, throw, MonadExceptOf.throw, EStateM.throw]
    have h := hge_pres s rfl
    cases o : PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534 el op0 op1 CRn op2 CRm t s with
    | ok _ u => rw [o] at h; exact h
    | error e u => rw [o] at h; cases e <;> exact h

private theorem seg_ite_false {c : Bool} {a b : SailM Bool} {u : State}
    {res : EStateM.Result (Error exception) State Bool} (hc : c = false) (hb : b u = res) :
    (if (c : Bool) then a else b) u = res := by rw [hc]; exact hb

private theorem seg_ite_true {c : Bool} {a b : SailM Bool} {u : State}
    {res : EStateM.Result (Error exception) State Bool} (hc : c = true) (ha : a u = res) :
    (if (c : Bool) then a else b) u = res := by rw [hc]; exact ha

private theorem autoGen_pmcr_eq (el : BitVec 2) (t : Int) (u : State) :
    AArch64_AutoGen_SysRegWrite el 3#2 3#3 9#4 0#3 12#4 t u =
      PMCR_EL0_SysRegWrite_2f94c2f617db2cff el 3#2 3#3 9#4 0#3 12#4 t u := by
  have hs0 : AArch64_AutoGen_SysRegWrite__seg0 el 3#2 3#3 9#4 0#3 12#4 t u = .ok true u := rfl
  have hs1 : AArch64_AutoGen_SysRegWrite__seg1 el 3#2 3#3 9#4 0#3 12#4 t u = .ok true u := rfl
  have hs2 : AArch64_AutoGen_SysRegWrite__seg2 el 3#2 3#3 9#4 0#3 12#4 t u = .ok true u := rfl
  have hs3 : AArch64_AutoGen_SysRegWrite__seg3 el 3#2 3#3 9#4 0#3 12#4 t u = .ok true u := rfl
  have hs4 : AArch64_AutoGen_SysRegWrite__seg4 el 3#2 3#3 9#4 0#3 12#4 t u =
      (PMCR_EL0_SysRegWrite_2f94c2f617db2cff el 3#2 3#3 9#4 0#3 12#4 t >>= fun _ => pure false) u := by
    unfold AArch64_AutoGen_SysRegWrite__seg4
    repeat' (first | refine seg_ite_false rfl ?_ | refine seg_ite_true rfl ?_)
    rfl
  unfold AArch64_AutoGen_SysRegWrite
  simp only [bind, EStateM.bind, hs0, hs1, hs2, hs3, hs4, ite_true]
  cases PMCR_EL0_SysRegWrite_2f94c2f617db2cff el 3#2 3#3 9#4 0#3 12#4 t u <;> rfl

private theorem autoGen_pmswinc_eq (el : BitVec 2) (t : Int) (u : State) :
    AArch64_AutoGen_SysRegWrite el 3#2 3#3 9#4 4#3 12#4 t u =
      PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a el 3#2 3#3 9#4 4#3 12#4 t u := by
  have hs0 : AArch64_AutoGen_SysRegWrite__seg0 el 3#2 3#3 9#4 4#3 12#4 t u = .ok true u := rfl
  have hs1 : AArch64_AutoGen_SysRegWrite__seg1 el 3#2 3#3 9#4 4#3 12#4 t u = .ok true u := rfl
  have hs2 : AArch64_AutoGen_SysRegWrite__seg2 el 3#2 3#3 9#4 4#3 12#4 t u = .ok true u := rfl
  have hs3 : AArch64_AutoGen_SysRegWrite__seg3 el 3#2 3#3 9#4 4#3 12#4 t u =
      (PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a el 3#2 3#3 9#4 4#3 12#4 t >>= fun _ => pure false) u := by
    unfold AArch64_AutoGen_SysRegWrite__seg3
    repeat' (first | refine seg_ite_false rfl ?_ | refine seg_ite_true rfl ?_)
    rfl
  unfold AArch64_AutoGen_SysRegWrite
  simp only [bind, EStateM.bind, hs0, hs1, hs2, hs3, ite_true]
  cases PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a el 3#2 3#3 9#4 4#3 12#4 t u <;> rfl

private theorem autoGen_pmxevcntr_eq (el : BitVec 2) (t : Int) (u : State) :
    AArch64_AutoGen_SysRegWrite el 3#2 3#3 9#4 2#3 13#4 t u =
      PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534 el 3#2 3#3 9#4 2#3 13#4 t u := by
  have hs0 : AArch64_AutoGen_SysRegWrite__seg0 el 3#2 3#3 9#4 2#3 13#4 t u = .ok true u := rfl
  have hs1 : AArch64_AutoGen_SysRegWrite__seg1 el 3#2 3#3 9#4 2#3 13#4 t u = .ok true u := rfl
  have hs2 : AArch64_AutoGen_SysRegWrite__seg2 el 3#2 3#3 9#4 2#3 13#4 t u = .ok true u := rfl
  have hs3 : AArch64_AutoGen_SysRegWrite__seg3 el 3#2 3#3 9#4 2#3 13#4 t u = .ok true u := rfl
  have hs4 : AArch64_AutoGen_SysRegWrite__seg4 el 3#2 3#3 9#4 2#3 13#4 t u =
      (PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534 el 3#2 3#3 9#4 2#3 13#4 t >>= fun _ => pure false) u := by
    unfold AArch64_AutoGen_SysRegWrite__seg4
    repeat' (first | refine seg_ite_false rfl ?_ | refine seg_ite_true rfl ?_)
    rfl
  unfold AArch64_AutoGen_SysRegWrite
  simp only [bind, EStateM.bind, hs0, hs1, hs2, hs3, hs4, ite_true]
  cases PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534 el 3#2 3#3 9#4 2#3 13#4 t u <;> rfl

private theorem kupme_ite_true {P : Regs → Prop} {α : Type} {c : Prop} [Decidable c]
    {a b : SailME Unit α} (hc : c) (ha : KeepsEl0UserPresME P a) :
    KeepsEl0UserPresME P (if c then a else b) := by
  simpa only [ite_eq_left hc] using ha

private theorem kupme_ite_false {P : Regs → Prop} {α : Type} {c : Prop} [Decidable c]
    {a b : SailME Unit α} (hc : ¬ c) (hb : KeepsEl0UserPresME P b) :
    KeepsEl0UserPresME P (if c then a else b) := by
  simpa only [ite_eq_right hc] using hb

private theorem kupme_clearEventCounters :
    KeepsEl0UserPresME PmuCountersWellFormed (liftM (AArch64_ClearEventCounters ()) : SailME Unit Unit) := by
  intro s h0 hn hp
  have hc := ku_clearEventCounters_pres s h0 hn hp
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map]
  cases o : AArch64_ClearEventCounters () s with
  | ok _ w => rw [o] at hc; exact hc
  | error e w => rw [o] at hc; cases e <;> exact hc

private theorem kupme_pmuSwIncrement (sw_incr : BitVec 32) :
    KeepsEl0UserPresME (fun r => PmuCountersWellFormed r ∧ featureAt r .FEAT_AA64EL0 = true) (liftM (AArch64_PMUSwIncrement sw_incr) : SailME Unit Unit) := by
  intro s h0 hn hp
  have hc := ku_pmuSwIncrement_pres sw_incr s h0 hn hp
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map]
  cases o : AArch64_PMUSwIncrement sw_incr s with
  | ok _ w => rw [o] at hc; exact hc
  | error e w => rw [o] at hc; cases e <;> exact hc

private theorem sysRegWritePmcr_el0UserOK (t : BitVec 5) (s : State)
    (ctx : SysEl0WriteCtx t s.regs) :
    El0UserOK (AArch64_SysRegWrite 3 3 9 12 0 t.toNat s) := by
  have ht0 : (0 : Int) ≤ t.toNat := by omega
  have ht31 : (t.toNat : Int) ≤ 31 := by omega
  have hauto : ∀ el, KeepsSysEl0Pres PmuCountersWellFormed
      (AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0) (integer_subrange 3 2 0)
        (integer_subrange 9 3 0) (integer_subrange 0 2 0) (integer_subrange 12 3 0) t.toNat) := by
    intro el u hctx hpmu
    have h1 : integer_subrange 3 1 0 = 3#2 := rfl
    have h2 : integer_subrange 3 2 0 = 3#3 := rfl
    have h3 : integer_subrange 9 3 0 = 9#4 := rfl
    have h4 : integer_subrange 0 2 0 = 0#3 := rfl
    have h5 : integer_subrange 12 3 0 = 12#4 := rfl
    rw [h1, h2, h3, h4, h5, autoGen_pmcr_eq]
    exact ksep_pmcr el 3#2 3#3 9#4 0#3 12#4 t.toNat ht0 ht31 u hctx hpmu
  have hpmu_pre : ∀ r, WriteReach t s.regs r → PmuCountersWellFormed r :=
    fun r hr => (ctx r hr).1.pmu
  have hpmu_gpr : ∀ (t' : BitVec 5) (v : BitVec 64) (r : Regs),
      PmuCountersWellFormed r → PmuCountersWellFormed (setGprRegs t'.toNat v r) := by
    intro t' v r h; unfold setGprRegs; split <;> exact h
  unfold AArch64_SysRegWrite
  refine ksw_sailME_run t s ctx ?_
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | (ev_bind_lift_const ArmFull.Functions.AArch64_AutoGen_SysRegWrite;
            refine ksw_bind_ksep t s.regs hpmu_pre (hauto _) fun _ => ?_)
        | (refine ksw_bind_pres t s.regs ?_ (fun _ => ?_); focus ((repeat' kswp_step); done))
        | (refine kupme_bind ?_ (fun _ => ?_)))
    | (ev_head ite; first
        | refine ksw_ite_false t s.regs (by decide) ?_
        | refine ksw_ite_true t s.regs (by decide) ?_
        | refine ksw_ite t s.regs (fun _ => ?_) (fun _ => ?_)
        | refine kupme_ite_false (by decide) ?_
        | refine kupme_ite_true (by decide) ?_
        | refine kupme_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head Pure.pure; exact kupme_pure _)
    | (ev_lift_const ArmFull.Functions.X_set; exact kupme_x_set _ _ ht0 ht31 (fun t' r h => hpmu_gpr t' _ r h))
    | (ev_lift_const ArmFull.Functions.AArch64_ClearEventCounters; exact kupme_clearEventCounters)
    | (ev_lift_const ArmFull.writeReg; exact kupme_writeReg _ _ (fun _ => rfl) (fun _ h => h))
    | (ev_lift_const Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact kupme_writeReg _ _ (fun _ => rfl) (fun _ h => h))
    | (ev_lift_const ArmFull.readReg; exact kupme_of_kr (kr_readReg _))
    | (ev_lift_const Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact kupme_of_kr (kr_readReg _))
    | split)
  all_goals (exfalso; rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨⟨⟨_, hcrn⟩, _⟩, _⟩, _⟩, _⟩; revert hcrn; decide)

private theorem sysRegWritePmswinc_el0UserOK (t : BitVec 5) (s : State)
    (ctx : SysEl0WriteCtx t s.regs) (haa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    El0UserOK (AArch64_SysRegWrite 3 3 9 12 4 t.toNat s) := by
  have ht0 : (0 : Int) ≤ t.toNat := by omega
  have ht31 : (t.toNat : Int) ≤ 31 := by omega
  let P : Regs → Prop := fun r => PmuCountersWellFormed r ∧ featureAt r .FEAT_AA64EL0 = true
  have hauto : ∀ el, KeepsSysEl0Pres P
      (AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0) (integer_subrange 3 2 0)
        (integer_subrange 9 3 0) (integer_subrange 4 2 0) (integer_subrange 12 3 0) t.toNat) := by
    intro el u hctx hpmu
    have h1 : integer_subrange 3 1 0 = 3#2 := rfl
    have h2 : integer_subrange 3 2 0 = 3#3 := rfl
    have h3 : integer_subrange 9 3 0 = 9#4 := rfl
    have h4 : integer_subrange 4 2 0 = 4#3 := rfl
    have h5 : integer_subrange 12 3 0 = 12#4 := rfl
    rw [h1, h2, h3, h4, h5, autoGen_pmswinc_eq]
    exact ksep_pmswinc el 3#2 3#3 9#4 4#3 12#4 t.toNat ht0 ht31 u hctx hpmu
  have hpmu_pre : ∀ r, WriteReach t s.regs r → P r := by
    intro r hr
    refine ⟨(ctx r hr).1.pmu, ?_⟩
    unfold WriteReach at hr
    induction hr with
    | base => exact haa64
    | cd _ ih => exact ih
    | gpr v _ ih =>
      have hfeat : ∀ r', featureAt (setGprRegs t.toNat v r') .FEAT_AA64EL0 = featureAt r' .FEAT_AA64EL0 := by
        intro r'; unfold setGprRegs; split <;> rfl
      rw [hfeat]; exact ih
  have hpmu_gpr : ∀ (t' : BitVec 5) (v : BitVec 64) (r : Regs),
      P r → P (setGprRegs t'.toNat v r) := by
    intro t' v r h; unfold setGprRegs; split <;> exact h
  unfold AArch64_SysRegWrite
  refine ksw_sailME_run t s ctx ?_
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | (ev_bind_lift_const ArmFull.Functions.AArch64_AutoGen_SysRegWrite;
            refine ksw_bind_ksep t s.regs hpmu_pre (hauto _) fun _ => ?_)
        | (refine ksw_bind_pres t s.regs ?_ (fun _ => ?_); focus ((repeat' kswp_step); done))
        | (refine kupme_bind ?_ (fun _ => ?_)))
    | (ev_head ite; first
        | refine ksw_ite_false t s.regs (by decide) ?_
        | refine ksw_ite_true t s.regs (by decide) ?_
        | refine ksw_ite t s.regs (fun _ => ?_) (fun _ => ?_)
        | refine kupme_ite_false (by decide) ?_
        | refine kupme_ite_true (by decide) ?_
        | refine kupme_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head Pure.pure; exact kupme_pure _)
    | (ev_lift_const ArmFull.Functions.X_set; exact kupme_x_set _ _ ht0 ht31 (fun t' r h => hpmu_gpr t' _ r h))
    | (ev_lift_const ArmFull.Functions.AArch64_PMUSwIncrement; exact kupme_pmuSwIncrement _)
    | (ev_lift_const ArmFull.writeReg; exact kupme_writeReg _ _ (fun _ => rfl) (fun _ h => h))
    | (ev_lift_const Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact kupme_writeReg _ _ (fun _ => rfl) (fun _ h => h))
    | (ev_lift_const ArmFull.readReg; exact kupme_of_kr (kr_readReg _))
    | (ev_lift_const Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact kupme_of_kr (kr_readReg _))
    | split)
  all_goals (exfalso; rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨⟨⟨_, hcrn⟩, _⟩, _⟩, _⟩, _⟩; revert hcrn; decide)

private theorem sysRegWritePmxevcntr_el0UserOK (t : BitVec 5) (s : State)
    (ctx : SysEl0WriteCtx t s.regs) (hfgt : featureAt s.regs .FEAT_FGT = true) :
    El0UserOK (AArch64_SysRegWrite 3 3 9 13 2 t.toNat s) := by
  have ht0 : (0 : Int) ≤ t.toNat := by omega
  have ht31 : (t.toNat : Int) ≤ 31 := by omega
  let P : Regs → Prop := fun r =>
    (BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get r)) : Int) < 31
  have hfgt_reach : ∀ r, WriteReach t s.regs r → featureAt r .FEAT_FGT = true := by
    intro r hr
    unfold WriteReach at hr
    induction hr with
    | base => exact hfgt
    | cd _ ih => exact ih
    | gpr v _ ih =>
      have hfeat : ∀ r', featureAt (setGprRegs t.toNat v r') .FEAT_FGT = featureAt r' .FEAT_FGT := by
        intro r'; unfold setGprRegs; split <;> rfl
      rw [hfeat]; exact ih
  have hauto : ∀ el (f : Unit → SailME Unit Unit),
      (∀ a, KeepsEl0UserPresME P (f a)) →
      KeepsSysWriteME t s.regs
        ((liftM (AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0) (integer_subrange 3 2 0)
          (integer_subrange 9 3 0) (integer_subrange 2 2 0) (integer_subrange 13 3 0) t.toNat) : SailME Unit Unit) >>= f) := by
    intro el f hf s' ctx' hr'
    have hctx' := (ctx' s'.regs hr').1
    have h1 := pmxevcntr_pres el 3#2 3#3 9#4 2#3 13#4 t.toNat ht0 ht31 s' hctx' (hfgt_reach s'.regs hr')
    have h2 : AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0) (integer_subrange 3 2 0)
        (integer_subrange 9 3 0) (integer_subrange 2 2 0) (integer_subrange 13 3 0) t.toNat s' =
        PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534 el 3#2 3#3 9#4 2#3 13#4 t.toNat s' :=
      autoGen_pmxevcntr_eq el t.toNat s'
    simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
      bind, ExceptT.bind, ExceptT.bindCont, EStateM.bind, pure, EStateM.pure, h2]
    cases o : PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534 el 3#2 3#3 9#4 2#3 13#4 t.toNat s' with
    | ok _ u =>
      rw [o] at h1; dsimp only
      have h3 := hf () u h1.1 h1.2.1 h1.2.2
      cases o2 : f () u with
      | ok res w =>
        rw [o2] at h3
        cases res with
        | ok _ => exact ⟨h3.1, h3.2.1⟩
        | error e => cases e with
          | inr _ => exact h3
          | inl err => cases err <;> exact h3
      | error e w => rw [o2] at h3; cases e <;> exact h3
    | error e u => rw [o] at h1; cases e <;> exact h1
  have hP_gpr : ∀ (t' : BitVec 5) (v : BitVec 64) (r : Regs), P r → P (setGprRegs t'.toNat v r) := by
    intro t' v r h; unfold setGprRegs; split <;> exact h
  have htail_op2 : ∀ (tempxt : BitVec 64), KeepsEl0UserPresME P (do
      let w__95 ← ((do readReg Register.PMSELR_EL0) : SailME Unit (BitVec 64))
      let pmselr_el0 : Int := (BitVec.toNat (_get_PMSELR_EL0_Type_SEL w__95))
      ArmFull.assert (pmselr_el0 <b 31) "sail-inputs/12-sysregs.sail:754.34-754.35"
      let w__96 ← ((do readReg Register.PMEVCNTR_EL0) : SailME Unit (Vector (BitVec 64) 32))
      writeReg Register.PMEVCNTR_EL0 (vectorUpdate w__96 (Sail.Int.toNatChecked pmselr_el0) tempxt)) := by
    intro tempxt u h0 hn hp
    have hass : ((BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get u.regs)) : Int) <b 31) = true := by
      simp only [decide_eq_true_eq]; exact hp
    simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure,
      liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map,
      readReg, PreSail.readReg_apply, writeReg, PreSail.writeReg_apply,
      ArmFull.assert, PreSail.assert, hass, ite_true]
    exact ⟨h0, hn, hp⟩
  unfold AArch64_SysRegWrite
  refine ksw_sailME_run t s ctx ?_
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | (ev_bind_lift_const ArmFull.Functions.AArch64_AutoGen_SysRegWrite;
            refine hauto _ _ fun _ => ?_)
        | (refine ksw_bind_pres t s.regs ?_ (fun _ => ?_); focus ((repeat' kswp_step); done))
        | (exact htail_op2 _)
        | (refine kupme_bind ?_ (fun _ => ?_)))
    | (ev_head ite; first
        | refine ksw_ite_false t s.regs (by decide) ?_
        | refine ksw_ite_true t s.regs (by decide) ?_
        | refine ksw_ite t s.regs (fun _ => ?_) (fun _ => ?_)
        | refine kupme_ite_false (by decide) ?_
        | refine kupme_ite_true (by decide) ?_
        | refine kupme_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head Pure.pure; exact kupme_pure _)
    | (ev_lift_const ArmFull.Functions.X_set; exact kupme_x_set _ _ ht0 ht31 (fun t' r h => hP_gpr t' _ r h))
    | (ev_lift_const ArmFull.writeReg; exact kupme_writeReg _ _ (fun _ => rfl) (fun _ h => h))
    | (ev_lift_const Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact kupme_writeReg _ _ (fun _ => rfl) (fun _ h => h))
    | (ev_lift_const ArmFull.readReg; exact kupme_of_kr (kr_readReg _))
    | (ev_lift_const Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact kupme_of_kr (kr_readReg _))
    | split)
  all_goals (exfalso; rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨⟨⟨_, hcrn⟩, _⟩, _⟩, _⟩, _⟩; revert hcrn; decide)

/-- Full-selector `AArch64_SysRegWrite` preserves `El0UserOK` at EL0 for every MSR selector
(`op0 ∈ {2, 3}`, arbitrary `op1, crn, crm, op2`, `t : BitVec 5`). -/
theorem sysRegWrite_el0UserOK (op0 op1 crn crm op2 : Int) (t : BitVec 5) (s : State)
    (hop0 : op0 = 2 ∨ op0 = 3)
    (ctx : SysEl0WriteCtx t s.regs)
    (user : Debug.UserCtx s)
    (hfgt : featureAt s.regs .FEAT_FGT = true) :
    El0UserOK (AArch64_SysRegWrite op0 op1 crn crm op2 t.toNat s) := by
  by_cases hreset : op0 = 3 ∧ crn = 12 ∧ (op1 = 0 ∨ op1 = 4 ∨ op1 = 6) ∧ op2 = 2 ∧ crm = 0
  · rcases hreset with ⟨rfl, rfl, hop1, rfl, rfl⟩
    rw [sysRegWrite_resetSelectors_el0 op1 t s user hop1]
    exact Or.inl rfl
  by_cases hoslar : op0 = 2 ∧ op1 = 0 ∧ crn = 1 ∧ crm = 0 ∧ op2 = 4
  · rcases hoslar with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact sysRegWriteOslarEl1_el0UserOK t s ctx
  by_cases hpmcr : op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 12 ∧ op2 = 0
  · rcases hpmcr with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact sysRegWritePmcr_el0UserOK t s ctx
  by_cases hpmswinc : op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 12 ∧ op2 = 4
  · rcases hpmswinc with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact sysRegWritePmswinc_el0UserOK t s ctx user.aa64el0
  by_cases hpmxevcntr : op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 13 ∧ op2 = 2
  · rcases hpmxevcntr with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact sysRegWritePmxevcntr_el0UserOK t s ctx hfgt
  have hnot_reset_b : ∀ x : BitVec 64,
      ((((((op0 == 3) && ((crn == (BitVec.toNat 0xC#4)) : Bool)) && (((op1 == 6) || (op1 == 4)) || (op1 == 0))) && (op2 == 2)) && (crm == 0)) && ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access x 1)])) == 1#1)) = false := by
    intro x
    cases htrue : ((((((op0 == 3) && ((crn == (BitVec.toNat 0xC#4)) : Bool)) && (((op1 == 6) || (op1 == 4)) || (op1 == 0))) && (op2 == 2)) && (crm == 0)) && ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access x 1)])) == 1#1)) with
    | false => rfl
    | true =>
      exfalso
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at htrue
      rcases htrue with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩
      have h2' : crn = 12 := by simpa using h2
      have h3' : op1 = 0 ∨ op1 = 4 ∨ op1 = 6 := by
        rcases h3 with (h6 | h4') | h0
        · exact Or.inr (Or.inr h6)
        · exact Or.inr (Or.inl h4')
        · exact Or.inl h0
      exact hreset ⟨h1, h2', h3', h4, h5⟩
  have hnot_oslar_b :
      ((((((crm == 0) && (crn == 1)) && (op0 == 2)) && (op1 == 0)) && (op2 == 4)) : Bool) = false := by
    cases htrue : (((((crm == 0) && (crn == 1)) && (op0 == 2)) && (op1 == 0)) && (op2 == 4)) with
    | false => rfl
    | true =>
      exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at htrue
      rcases htrue with ⟨⟨⟨⟨h5, h3⟩, h1⟩, h2⟩, h4⟩
      exact hoslar ⟨h1, h2, h3, h5, h4⟩
  have hnot_pmcr_b :
      ((((((op0 == 3) && (crn == 9)) && (op1 == 3)) && (op2 == 0)) && (crm == 12)) : Bool) = false := by
    cases htrue : (((((op0 == 3) && (crn == 9)) && (op1 == 3)) && (op2 == 0)) && (crm == 12)) with
    | false => rfl
    | true =>
      exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at htrue
      rcases htrue with ⟨⟨⟨⟨h1, h3⟩, h2⟩, h4⟩, h5⟩
      exact hpmcr ⟨h1, h2, h3, h5, h4⟩
  have hnot_pmswinc_b :
      ((((((op0 == 3) && (crn == 9)) && (op1 == 3)) && (op2 == 4)) && (crm == 12)) : Bool) = false := by
    cases htrue : (((((op0 == 3) && (crn == 9)) && (op1 == 3)) && (op2 == 4)) && (crm == 12)) with
    | false => rfl
    | true =>
      exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at htrue
      rcases htrue with ⟨⟨⟨⟨h1, h3⟩, h2⟩, h4⟩, h5⟩
      exact hpmswinc ⟨h1, h2, h3, h5, h4⟩
  have hnot_pmx_op2 :
      (((((op0 == 3) && (op1 == 3)) && (crn == 9)) && (crm == 13)) && ((op2 == 1) || (op2 == 2))) = true →
      (op2 == 2) = true → False := by
    intro h1 h2
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1 h2
    rcases h1 with ⟨⟨⟨⟨ho0, ho1⟩, hcrn⟩, hcrm⟩, _⟩
    exact hpmxevcntr ⟨ho0, ho1, hcrn, hcrm, h2⟩
  have hop0_sub : integer_subrange op0 1 0 = 2#2 ∨ integer_subrange op0 1 0 = 3#2 := by
    rcases hop0 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ht0 : (0 : Int) ≤ t.toNat := by omega
  have ht31 : (t.toNat : Int) ≤ 31 := by omega
  unfold AArch64_SysRegWrite
  refine ksw_sailME_run t s ctx ?_
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (exact kume_pmxevtyper_tail _)
    | (ev_head Bind.bind; first
        | (ev_bind_lift_const ArmFull.Functions.AArch64_AutoGen_SysRegWrite;
            refine ksw_bind_kse t s.regs (kse_autoGen_sysRegWrite _ _ _ _ _ _ _ hop0_sub ht0 ht31) fun _ => ?_)
        | (refine ksw_bind_pres t s.regs ?_ (fun _ => ?_); focus ((repeat' kswp_step); done))
        | (refine kume_bind ?_ (fun _ => ?_)))
    | (ev_head ite; first
        | refine ksw_ite t s.regs (fun _ => ?_) (fun _ => ?_)
        | refine kume_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head Pure.pure; exact kume_pure _)
    | (ev_head ArmFull.SailME.throw; exact kume_throw)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw; exact kume_throw)
    | (apply kume_of_ku; first
        | (ev_head ArmFull.Functions.X_set; exact ku_x_set _ _ _ ht0 ht31 (Or.inr rfl))
        | (ev_head ArmFull.Functions.DBGDSCRint_read; exact kr_to_ku kr_dbgdscrint_read)
        | (ev_head ArmFull.Functions.DBGDSCRint_write; exact ku_dbgdscrint_write _)
        | (ev_head ArmFull.Functions.DBGDSCRext_read; exact kr_to_ku kr_dbgdscrext_read)
        | (ev_head ArmFull.Functions.DBGDSCRext_write; exact ku_dbgdscrext_write _)
        | (ev_head ArmFull.Functions.EDSCR_read; exact kr_to_ku kr_edscr_read)
        | (ev_head ArmFull.Functions.EDSCR_write; exact ku_edscr_write _)
        | (ev_head ArmFull.Functions.DBGDTR_EL0_read__1; exact kr_to_ku kr_dbgdtr_el0_read__1)
        | (ev_head ArmFull.writeReg; exact ku_writeReg_nonPstate _ _ (fun _ => rfl))
        | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact ku_writeReg_nonPstate _ _ (fun _ => rfl))
        | (ev_head ArmFull.readReg; exact kr_to_ku (kr_readReg _))
        | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact kr_to_ku (kr_readReg _)))
    | split)
  all_goals
    exfalso
    first
      | (have h : (((((crm == 0) && (crn == 1)) && (op0 == 2)) && (op1 == 0)) && (op2 == 4)) = true := by assumption
         rw [hnot_oslar_b] at h; exact Bool.false_ne_true h)
      | (have h : (((((op0 == 3) && (crn == 9)) && (op1 == 3)) && (op2 == 0)) && (crm == 12)) = true := by assumption
         rw [hnot_pmcr_b] at h; exact Bool.false_ne_true h)
      | (have h : (((((op0 == 3) && (crn == 9)) && (op1 == 3)) && (op2 == 4)) && (crm == 12)) = true := by assumption
         rw [hnot_pmswinc_b] at h; exact Bool.false_ne_true h)
      | (exact hnot_pmx_op2 (by assumption) (by assumption))
      | (rename_i h; rw [hnot_reset_b] at h; exact Bool.false_ne_true h)

/-- Full-selector `Msr.execute` satisfies `El0UserOK` at EL0. -/
theorem msr_execute_el0UserOK (x : Msr.Fields) (s : State)
    (ctx : SysEl0WriteCtx x.rt s.regs) (user : Debug.UserCtx s)
    (hfgt : featureAt s.regs .FEAT_FGT = true) :
    El0UserOK (Msr.execute x s) := by
  have heq : Msr.execute x s =
      AArch64_SysRegWrite (2 + (x.o0.toNat : Int)) (x.op1.toNat : Int) (x.crn.toNat : Int)
        (x.crm.toNat : Int) (x.op2.toNat : Int) (x.rt.toNat : Int) s := by
    unfold Msr.execute execute_aarch64_instrs_system_register_system
    simp only [Bool.false_eq_true, ite_false]
    congr 1 <;> omega
  rw [heq]
  have hop0 : (2 + (x.o0.toNat : Int)) = 2 ∨ (2 + (x.o0.toNat : Int)) = 3 := by
    have h := x.o0.isLt; omega
  exact sysRegWrite_el0UserOK (2 + (x.o0.toNat : Int)) (x.op1.toNat : Int) (x.crn.toNat : Int)
    (x.crm.toNat : Int) (x.op2.toNat : Int) x.rt s hop0 ctx user hfgt

/-- Full-selector `Msr.execute` produces no model error at EL0. -/
theorem msr_execute_noME (x : Msr.Fields) (s : State)
    (ctx : SysEl0WriteCtx x.rt s.regs) (user : Debug.UserCtx s)
    (hfgt : featureAt s.regs .FEAT_FGT = true) :
    NoME (Msr.execute x) s :=
  noME_of_el0UserOK (msr_execute_el0UserOK x s ctx user hfgt)

/-- Full-selector `Msr.execute` produces no `Error_See` at EL0. -/
theorem msr_execute_noSee (x : Msr.Fields) (s : State)
    (ctx : SysEl0WriteCtx x.rt s.regs) (user : Debug.UserCtx s)
    (hfgt : featureAt s.regs .FEAT_FGT = true) :
    NoSee (Msr.execute x s) :=
  noSee_of_el0UserOK (msr_execute_el0UserOK x s ctx user hfgt)

/-- Full-selector `Msr.execute` avoids `Error_SError` at EL0. -/
theorem msr_execute_avoidsSError (x : Msr.Fields) (s : State)
    (ctx : SysEl0WriteCtx x.rt s.regs) (user : Debug.UserCtx s)
    (hfgt : featureAt s.regs .FEAT_FGT = true) :
    AvoidsSErrorAt (Msr.execute x) s :=
  avoidsSError_of_el0UserOK (msr_execute_el0UserOK x s ctx user hfgt)


end IsaWitness.Std.UserView.Decode
end
