/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Run
import IsaWitness.Std.Base.Regs.GPR

/-!
# S3: EL0 counter / ID system-register reads through `Call.sys`: the shared kit

`MRS Xt, <reg>` reached as `Call.sys (.read op0 op1 CRn CRm op2 t)` (the generic `AArch64_SysRegRead` dispatch)
for the EL0-readable timer, thread and ID registers (`CNTFRQ_EL0`, `CNTPCT_EL0`, `CNTVCT_EL0`, `CTR_EL0`,
`TPIDR_EL0`, `TPIDRRO_EL0`). Each read is an EL1/EL2 access trap (`ExcTakenDone`) or a register
read into `Xt` (`ExecW`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

/-! ## Register-conditioned terminal predicate and register queries -/

/-- `Pt` from the strong states whose registers satisfy `P`. -/
private def PtR (W : Footprint) (sX : IsaWitness.Std.State) (P : Regs → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → P s.regs → RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (m s)

/-- A register query: returns `f regs` and keeps registers, memory and tags. -/
private def RQ (W : Footprint) (sX : IsaWitness.Std.State) {α : Type} (f : Regs → α) (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → ∃ t, m s = .ok (f s.regs) t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

variable {W : Footprint} {sX : IsaWitness.Std.State}

private theorem rq_pure {α : Type} (x : α) : RQ W sX (fun _ => x) (pure x : SailM α) :=
  fun s _ => ⟨s, rfl, rfl, rfl, rfl⟩

private theorem rq_readReg {α : Type} (R : RegisterRef Regs α) : RQ W sX (fun r => R.get r) (readReg R : SailM α) :=
  fun s _ => ⟨s, PreSail.readReg_apply R s, rfl, rfl, rfl⟩

private theorem rq_el2 : RQ W sX (fun r => SimdAccess.el2At r) (EL2Enabled ()) := fun s hs => by
  have hU := ((cycleExecReady_iff s).1 hs.1.1.1).1.user
  have ⟨hr, hm, ht⟩ := bumpsState_same (SimdAccess.el2Sites s.regs) s
  exact ⟨_, by rw [Regime.el2Enabled_run s, SimdAccess.el2EnabledSites s hU.noAArch32Above hU.aa64el0], hr, hm, ht⟩

private theorem rq_feat (f : Feature) : RQ W sX (fun r => featureAt r f) (IsFeatureImplemented f) :=
  fun s _ => ⟨s, Exception.isFeatureImplemented_run f s, rfl, rfl, rfl⟩

private theorem rq_haveEL (el : BitVec 2) : RQ W sX (fun r => Regime.haveEL r el) (HaveEL el) :=
  fun s _ => ⟨s, Regime.haveEL_run el s, rfl, rfl, rfl⟩

private theorem rq_bind {α β : Type} {f : Regs → α} {g : α → Regs → β} {m : SailM α} {k : α → SailM β}
    (hm : RQ W sX f m) (hk : ∀ v, RQ W sX (g v) (k v)) : RQ W sX (fun r => g (f r) r) (m >>= k) := fun s hs => by
  obtain ⟨t, hrun, hr, hmm, ht⟩ := hm s hs
  obtain ⟨t2, hrun2, hr2, hm2, ht2⟩ := hk (f s.regs) t (execInvW_same hr hmm ht hs)
  refine ⟨t2, ?_, hr2.trans hr, hm2.trans hmm, ht2.trans ht⟩
  rw [IsaWitness.Std.Regime.bind_okS hrun, hrun2, hr]

private theorem rq_ite {α : Type} (c : Bool) {f1 f2 : Regs → α} {a b : SailM α}
    (h1 : RQ W sX f1 a) (h2 : RQ W sX f2 b) :
    RQ W sX (fun r => if c then f1 r else f2 r) (if c then a else b) := by
  cases c
  · exact h2
  · exact h1

private theorem ptR_bind {α β : Type} {P : Regs → Prop} {f : Regs → α} {m : SailM α} {k : α → SailM β}
    (hm : RQ W sX f m) (hk : ∀ v, PtR W sX (fun r => P r ∧ f r = v) (k v)) : PtR W sX P (m >>= k) :=
  fun s hs hP => by
    obtain ⟨t, hrun, hr, hmm, ht⟩ := hm s hs
    rw [IsaWitness.Std.Regime.bind_okS hrun]
    exact hk (f s.regs) t (execInvW_same hr hmm ht hs) ⟨hr ▸ hP, by rw [hr]⟩

private theorem ptR_ite {α : Type} {P : Regs → Prop} (c : Bool) {a b : SailM α}
    (h1 : c = true → PtR W sX P a) (h2 : c = false → PtR W sX P b) : PtR W sX P (if c then a else b) := by
  cases c
  · exact h2 rfl
  · exact h1 rfl

private theorem runOK2_isW {α : Type} {r : EStateM.Result (Sail.Error exception) IsaWitness.Std.State α}
    (h : RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) r) : RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) r := by
  cases r with
  | ok a t => exact (h : ExecInvW W sX t).1.1
  | error e t => cases e <;> exact h

private theorem ptR_trap1 (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) {P : Regs → Prop} :
    PtR W sX P (AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x18#8)) := fun s hs _ =>
  runOK2_isW (systemAccessTrap_runOK2 hW ha64 hs EL1 _ (Or.inr (Or.inr rfl)) (Or.inl rfl))

private theorem ptR_trap2 (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) {P : Regs → Prop}
    (hP : ∀ r, P r → SimdAccess.el2At r = true) :
    PtR W sX P (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8)) := fun s hs hPs => by
  have hU := ((cycleExecReady_iff s).1 hs.1.1.1).1.user
  have hel2 : (Regime.el2Enabled s).1 = true := by
    rw [SimdAccess.el2EnabledSites _ hU.noAArch32Above hU.aa64el0]; exact hP _ hPs
  exact runOK2_isW (systemAccessTrap_runOK2 hW ha64 hs EL2 _ (Or.inr (Or.inr rfl)) (Or.inr ⟨rfl, hel2⟩))

private theorem ptR_xset {P : Regs → Prop} (t : BitVec 5) (v : BitVec 64) : PtR W sX P (X_set t.toNat 64 v) :=
  fun s hs _ => pt_iff.1 (pt_x_set64 W sX t v) s hs

private theorem ptR_absurd {α : Type} {P : Regs → Prop} {m : SailM α}
    (h : ∀ s, ExecInvW W sX s → P s.regs → False) : PtR W sX P m :=
  fun s hs hP => (h s hs hP).elim

private theorem el0_of_execInvW {s : IsaWitness.Std.State} (hs : ExecInvW W sX s) : s.regs.PSTATE.EL = EL0 :=
  ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0

private theorem pt_of_ptR {α : Type} {m : SailM α} (h : PtR W sX (fun _ => True) m) : Pt W sX m :=
  pt_iff.2 fun s hs => h s hs trivial

/-- One step of a register-query / branch tree. -/
macro "rq_solve" : tactic => `(tactic| repeat' (first
  | exact rq_pure _ | exact rq_readReg _ | exact rq_el2 | exact rq_feat _ | exact rq_haveEL _
  | apply rq_bind | apply rq_ite | intro _))

/-- Drive a `PtR` goal through queries and branches down to its leaves. -/
macro "ptr_solve" hW:term:max ha64:term:max : tactic => `(tactic| repeat' (first
  | exact ptR_xset _ _
  | exact ptR_trap1 $hW $ha64
  | (apply ptR_trap2 $hW $ha64; intro r hP; simp_all; done)
  | (apply ptR_absurd; intro s hs hP; have := el0_of_execInvW hs; simp_all [Register.PSTATE]; done)
  | (apply ptR_bind; case hm => rq_solve)
  | apply ptR_ite
  | intro _))


/-! ## The `AArch64_SysRegRead` frame around the generated per-register read -/

private theorem pw_checkNVConds (a b c d e : Int) : Pw W sX (AArch64_CheckNVCondsIfCurrentEL a b c d e) :=
  pw_iff.2 fun u hW => by
    have hel0 : u.regs.PSTATE.EL = 0#2 := ((cycleExecReady_iff u).1 hW.1).1.user.el0
    have hRun : AArch64_CheckNVCondsIfCurrentEL a b c d e u = .ok false u := by
      unfold AArch64_CheckNVCondsIfCurrentEL HaveNVExt IsFeatureImplemented
      simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply]
      cases (Register.FeatureImpl.get u.regs)[Int.toNatChecked (num_of_Feature Feature.FEAT_NV)]! <;>
        simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure, PreSail.readReg_apply,
          Register.PSTATE, hel0, EL1, BitVec.reduceBEq, Bool.and_false]
    rw [hRun]; exact hW

/-- `Call.sys (.read …)` from the dispatch shape of `AArch64_SysRegRead` at one encoding and a `Pt` proof of the
generated per-register read. -/
private theorem pt_sysRead_generic (a b c d e : Int) (b0 : BitVec 2) (b1 : BitVec 3) (bn : BitVec 4)
    (b2 : BitVec 3) (bm : BitVec 4) (t : BitVec 5)
    (hEq : ∀ s, AArch64_SysRegRead a b c d e t.toNat s =
      (do
        let _ ← X_read t.toNat 64
        let w ← readReg Register.PSTATE
        AArch64_AutoGen_SysRegRead w.EL b0 b1 bn b2 bm t.toNat
        let bb ← AArch64_CheckNVCondsIfCurrentEL a b c d e
        if bb then (do let w ← X_read t.toNat 64; X_set t.toNat 64 (BitVec.updateSubrange w 3 2 2#2)) else pure ())
        (bumpState 2896 (bumpState 2895 s)))
    (hAuto : ∀ el, Pt W sX (AArch64_AutoGen_SysRegRead el b0 b1 bn b2 bm t.toNat)) :
    Pt W sX (Call.sys (.read a b c d e t.toNat)).run := by
  refine pt_iff.2 fun u hI => ?_
  change RunOK2 _ _ _ (AArch64_SysRegRead a b c d e t.toNat u)
  rw [hEq u]
  have hBump : ExecInvW W sX (bumpState 2896 (bumpState 2895 u)) := execInvW_same (s := u) rfl rfl rfl hI
  exact pt_iff.1 (pt_bind_ps_pt (ps_x_read64 W sX t) fun _ => pt_bind_ps_pt (ps_readReg Register.PSTATE) fun w =>
    pt_bind_pt_pw (hAuto w.EL) fun _ => pw_bind (pw_checkNVConds a b c d e) fun _ =>
      pw_ite _ (pw_bind (pw_x_read64 W sX t) fun _ => pw_x_set64 W sX t _) (pw_pure ())) _ hBump

/-- `AArch64_SysRegRead` at a plain encoding (no AMU / PMU event-counter / special-cased branch taken): the two
draws, `X_read`, the generated read, and the NV post-check. -/
macro "sysRead_reduce" : tactic => `(tactic| (
  intro s
  obtain ⟨v1, hv1⟩ := undef_pure .int trivial (nextLabel 2895 s) (bumpState 2895 s)
  obtain ⟨v2, hv2⟩ := undef_pure .int trivial (nextLabel 2896 (bumpState 2895 s)) (bumpState 2896 (bumpState 2895 s))
  simp only [Undef.run] at hv1 hv2
  unfold AArch64_SysRegRead
  simp (config := { decide := true }) only [Int.reduceBEq, Int.reduceSub, Int.reduceAdd,
    BitVec.reduceBEq, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  simp only [sailME_bind_if, sailME_run_bind_lift,
    bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
  simp only [sailME_run_if, sailME_run_bind_lift, sailME_run_pure, sailM_bind_pure_unit]
  simp only [bind, EStateM.bind, occLabel_run, undefined_int_at, hv1, hv2]
  try rfl))

/-! ## `CNTFRQ_EL0` -/

end

end IsaWitness.Std.Cycle.Proof
