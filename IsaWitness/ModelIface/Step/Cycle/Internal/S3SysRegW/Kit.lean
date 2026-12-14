/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Interface.S3SysRegW03A

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.S3SysRegW
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

theorem bumpsState_regs_eq (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).regs = s.regs := BtiStep.bumpsState_regs ks s

theorem bumpsState_mem_eq (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ ks ih => exact ih _

theorem bumpsState_tags_eq (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ ks ih => exact ih _

theorem isHighestEL_el0_run (s : State) : IsHighestEL EL0 s = .ok false s := by
  unfold IsHighestEL HighestEL
  cases h3 : haveEL s.regs EL3 <;> cases h2 : haveEL s.regs EL2 <;>
    simp [bind, EStateM.bind, pure, EStateM.pure, Regime.haveEL_run, h3, h2] <;> decide

-- Head-only continuation-passing steppers (O(1) per step; never traverse dead branches).
theorem step_bind_assoc {α β : Type} {m : SailM α} {f : α → SailM β} {g : β → SailM Unit}
    {s u : State} (h : SysRegTrapOrUndef s ((m >>= fun a => f a >>= g) u)) :
    SysRegTrapOrUndef s (((m >>= f) >>= g) u) := by
  have heq : ((m >>= f) >>= g) u = (m >>= fun a => f a >>= g) u := by
    simp only [bind, EStateM.bind]; cases m u <;> rfl
  rwa [heq]

theorem step_bind_pure {α : Type} {a : α} {f : α → SailM Unit} {s u : State}
    (h : SysRegTrapOrUndef s (f a u)) :
    SysRegTrapOrUndef s ((pure a >>= f) u) := h

theorem step_bind_readReg {α : Type} {reg : RegisterRef Regs α} {f : α → SailM Unit}
    {s u : State} (h : SysRegTrapOrUndef s (f (reg.get u.regs) u)) :
    SysRegTrapOrUndef s ((readReg reg >>= f) u) := h

theorem step_bind_edscr {f : BitVec 32 → SailM Unit} {s u : State}
    (h : SysRegTrapOrUndef s
      (f (Sail.BitVec.updateSubrange (Register._EDSCR.get u.regs) 30 29
          (BitVec.slice (Register.MDCCSR_EL0.get u.regs) 29 2)) u)) :
    SysRegTrapOrUndef s ((EDSCR_read () >>= f) u) := h

theorem step_bind_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    {f : α → SailM Unit} {s u : State}
    (h : SysRegTrapOrUndef s (if c then (a >>= f) u else (b >>= f) u)) :
    SysRegTrapOrUndef s (((if c then a else b) >>= f) u) := by
  split at h <;> simp_all

theorem step_bind_halted {f : Bool → SailM Unit} {s u : State}
    (hh : haltedAt u.regs = false) (h : SysRegTrapOrUndef s (f false u)) :
    SysRegTrapOrUndef s ((Halted () >>= f) u) := by
  simpa only [bind, EStateM.bind, IsaWitness.Std.halted_run, hh] using h

theorem step_bind_feature {ft : Feature} {f : Bool → SailM Unit} {s u : State}
    (h : SysRegTrapOrUndef s (f (featureAt u.regs ft) u)) :
    SysRegTrapOrUndef s ((IsFeatureImplemented ft >>= f) u) := by
  simpa only [bind, EStateM.bind, feature_run] using h

theorem step_bind_haveEL {el : BitVec 2} {f : Bool → SailM Unit} {s u : State}
    (h : SysRegTrapOrUndef s (f (haveEL u.regs el) u)) :
    SysRegTrapOrUndef s ((HaveEL el >>= f) u) := by
  simpa only [bind, EStateM.bind, Regime.haveEL_run] using h

theorem step_bind_el2Enabled {f : Bool → SailM Unit} {s u : State}
    (h32 : noAArch32Above u.regs) (h64 : featureAt u.regs .FEAT_AA64EL0 = true)
    (h : SysRegTrapOrUndef s (f (el2At u.regs) (BtiStep.bumpsState (el2Sites u.regs) u))) :
    SysRegTrapOrUndef s ((EL2Enabled () >>= f) u) := by
  simpa only [bind, EStateM.bind, el2Query_run u h32 h64] using h

theorem step_bind_isInHost {f : Bool → SailM Unit} {s u : State}
    (h0 : u.regs.PSTATE.EL = EL0) (h32 : noAArch32Above u.regs)
    (h64 : featureAt u.regs .FEAT_AA64EL0 = true)
    (h : SysRegTrapOrUndef s (f (hostAt u.regs) (BtiStep.bumpsState (hostSites u.regs) u))) :
    SysRegTrapOrUndef s ((IsInHost () >>= f) u) := by
  simpa only [bind, EStateM.bind, isInHost_run u h0 h32 h64] using h

theorem step_bind_isHighestEL {el : BitVec 2} {f : Bool → SailM Unit} {s u : State}
    (hel : el = EL0) (h : SysRegTrapOrUndef s (f false u)) :
    SysRegTrapOrUndef s ((IsHighestEL el >>= f) u) := by
  subst hel; simpa only [bind, EStateM.bind, isHighestEL_el0_run] using h

theorem step_ite_true {c : Bool} {a b : EStateM.Result (Sail.Error exception) State Unit}
    {s : State} (hc : c = true) (ha : SysRegTrapOrUndef s a) :
    SysRegTrapOrUndef s (if c = true then a else b) := by
  rw [hc]; exact ha

theorem step_ite_false {c : Bool} {a b : EStateM.Result (Sail.Error exception) State Unit}
    {s : State} (hc : c = false) (hb : SysRegTrapOrUndef s b) :
    SysRegTrapOrUndef s (if c = true then a else b) := by
  rw [hc]; exact hb

theorem step_ite_el2At_split {r : Regs}
    {a b : EStateM.Result (Sail.Error exception) State Unit} {s : State}
    (ht : SimdAccess.el2At r = true → SysRegTrapOrUndef s a)
    (hf : SimdAccess.el2At r = false → SysRegTrapOrUndef s b) :
    SysRegTrapOrUndef s (if SimdAccess.el2At r = true then a else b) := by
  cases hc : SimdAccess.el2At r
  · exact hf hc
  · exact ht hc

theorem step_ite_app_feature_split {ft : Feature} {r : Regs}
    {a b : SailM Unit} {s u : State}
    (ht : featureAt r ft = true → SysRegTrapOrUndef s (a u))
    (hf : featureAt r ft = false → SysRegTrapOrUndef s (b u)) :
    SysRegTrapOrUndef s ((if featureAt r ft = true then a else b) u) := by
  cases hc : featureAt r ft
  · exact hf hc
  · exact ht hc

theorem step_ite_feature_split {ft : Feature} {r : Regs}
    {a b : EStateM.Result (Sail.Error exception) State Unit} {s : State}
    (ht : featureAt r ft = true → SysRegTrapOrUndef s a)
    (hf : featureAt r ft = false → SysRegTrapOrUndef s b) :
    SysRegTrapOrUndef s (if featureAt r ft = true then a else b) := by
  cases hc : featureAt r ft
  · exact hf hc
  · exact ht hc

theorem step_ite_bool_split {c : Bool} {a b : EStateM.Result (Sail.Error exception) State Unit}
    {s : State} (ht : c = true → SysRegTrapOrUndef s a)
    (hf : c = false → SysRegTrapOrUndef s b) :
    SysRegTrapOrUndef s (if c = true then a else b) := by
  cases hc : c
  · exact hf hc
  · exact ht hc

theorem step_ite_app_true {c : Bool} {a b : SailM Unit} {s u : State}
    (hc : c = true) (ha : SysRegTrapOrUndef s (a u)) :
    SysRegTrapOrUndef s ((if c = true then a else b) u) := by
  rw [hc]; exact ha

theorem step_ite_app_false {c : Bool} {a b : SailM Unit} {s u : State}
    (hc : c = false) (hb : SysRegTrapOrUndef s (b u)) :
    SysRegTrapOrUndef s ((if c = true then a else b) u) := by
  rw [hc]; exact hb

theorem step_ite_app_bool_split {c : Bool} {a b : SailM Unit} {s u : State}
    (ht : c = true → SysRegTrapOrUndef s (a u))
    (hf : c = false → SysRegTrapOrUndef s (b u)) :
    SysRegTrapOrUndef s ((if c = true then a else b) u) := by
  cases hc : c
  · exact hf hc
  · exact ht hc

theorem trap_el1_ok (s u : State) (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (ht : u.tags = s.tags) :
    SysRegTrapOrUndef s (AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x18#8) u) :=
  Or.inr ⟨u, EL1, Or.inl rfl, rfl, hr, hm, ht⟩

theorem trap_el2_ok (s u : State) (hel2 : el2At s.regs = true)
    (hr : u.regs = s.regs) (hm : u.mem = s.mem) (ht : u.tags = s.tags) :
    SysRegTrapOrUndef s (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8) u) :=
  Or.inr ⟨u, EL2, Or.inr ⟨rfl, hel2⟩, rfl, hr, hm, ht⟩

theorem undef_ok (s u : State) (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (ht : u.tags = s.tags) :
    SysRegTrapOrUndef s (sailThrow (exception.Error_Undefined ()) u) :=
  Or.inl ⟨u, rfl, hr, hm, ht⟩

theorem trap_el2_or_el1 (s u : State) (c : Bool)
    (hc : c = true → el2At s.regs = true)
    (hr : u.regs = s.regs) (hm : u.mem = s.mem) (ht : u.tags = s.tags) :
    SysRegTrapOrUndef s
      (if c = true then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8) u
       else AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x18#8) u) := by
  cases h : c
  · exact trap_el1_ok s u hr hm ht
  · exact trap_el2_ok s u (hc h) hr hm ht

theorem trap_el2_or_el1_app (s u : State) (c : Bool)
    (hc : c = true → el2At s.regs = true)
    (hr : u.regs = s.regs) (hm : u.mem = s.mem) (ht : u.tags = s.tags) :
    SysRegTrapOrUndef s
      ((if c = true then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8)
        else AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x18#8)) u) := by
  cases h : c
  · exact trap_el1_ok s u hr hm ht
  · exact trap_el2_ok s u (hc h) hr hm ht

theorem trap_el2_or_el1_of_el2At (s u : State) (c : Bool)
    (hel2 : SimdAccess.el2At s.regs = true)
    (hr : u.regs = s.regs) (hm : u.mem = s.mem) (ht : u.tags = s.tags) :
    SysRegTrapOrUndef s
      ((if c = true then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8)
        else AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x18#8)) u) :=
  trap_el2_or_el1_app s u c (fun _ => hel2) hr hm ht

theorem pstate_get_eq (r : Regs) : Register.PSTATE.get r = r.PSTATE := rfl

/-- Close a small boolean condition using `SysRegWriteCtx` hypotheses (never enters SailM terms). -/
macro "sysreg_cond_tac" h:ident : tactic => `(tactic| (
  simp only [
    pstate_get_eq, bumpsState_regs_eq,
    ($h).el0, ($h).spmOff, ($h).pmuEn, ($h).pmuCr, ($h).pmuEr, ($h).pmuUen,
    ($h).pmuIr, ($h).pmuSw, ($h).tdcc, ($h).noSme, ($h).noTme, ($h).noRme, ($h).noGcs,
    ($h).noPie, ($h).noPoe,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
    Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
    Bool.not_false, Bool.not_true, beq_self_eq_true, *
  ]
  first | done | assumption | rfl | decide
))

/-- Head-only O(1)-branch-dropping non-branching stepper. -/
macro "sysreg_step_tac" h:ident : tactic => `(tactic| (
  repeat (
    first
    | with_reducible apply step_bind_assoc
    | with_reducible apply step_bind_readReg
    | with_reducible apply step_bind_edscr
    | with_reducible apply step_bind_pure
    | ((with_reducible apply step_bind_halted);
        ((try simp only [bumpsState_regs_eq]); exact ($h).haltedFalse))
    | with_reducible apply step_bind_feature
    | with_reducible apply step_bind_haveEL
    | ((with_reducible apply step_bind_el2Enabled);
        ((try simp only [bumpsState_regs_eq]); exact ($h).noA32);
        ((try simp only [bumpsState_regs_eq]); exact ($h).aa64el0))
    | ((with_reducible apply step_bind_isInHost);
        ((try simp only [bumpsState_regs_eq]); exact ($h).el0);
        ((try simp only [bumpsState_regs_eq]); exact ($h).noA32);
        ((try simp only [bumpsState_regs_eq]); exact ($h).aa64el0))
    | ((with_reducible apply step_bind_isHighestEL);
        ((try simp only [pstate_get_eq, bumpsState_regs_eq]); exact ($h).el0))
    | with_reducible apply step_bind_ite
    | (apply step_ite_app_true; · sysreg_cond_tac $h)
    | (apply step_ite_app_false; · sysreg_cond_tac $h)
    | (apply step_ite_true; · sysreg_cond_tac $h)
    | (apply step_ite_false; · sysreg_cond_tac $h)
    | (exact undef_ok _ _ (by (try simp only [bumpsState_regs_eq]))
        (by (try simp only [bumpsState_mem_eq])) (by (try simp only [bumpsState_tags_eq])))
    | (exact trap_el2_or_el1_app _ _ _
        (fun hc => by
          simp only [bumpsState_regs_eq, Bool.and_eq_true] at hc
          exact hc.1)
        (by (try simp only [bumpsState_regs_eq]))
        (by (try simp only [bumpsState_mem_eq]))
        (by (try simp only [bumpsState_tags_eq])))
    | (exact trap_el2_or_el1 _ _ _
        (fun hc => by
          simp only [bumpsState_regs_eq, Bool.and_eq_true] at hc
          exact hc.1)
        (by (try simp only [bumpsState_regs_eq]))
        (by (try simp only [bumpsState_mem_eq]))
        (by (try simp only [bumpsState_tags_eq])))
    | (exact trap_el1_ok _ _ (by (try simp only [bumpsState_regs_eq]))
        (by (try simp only [bumpsState_mem_eq])) (by (try simp only [bumpsState_tags_eq])))
    | (exact trap_el2_or_el1_of_el2At _ _ _ (by assumption)
        (by (try simp only [bumpsState_regs_eq]))
        (by (try simp only [bumpsState_mem_eq]))
        (by (try simp only [bumpsState_tags_eq])))
  )
))

/-- Head-only O(1)-branch-dropping tactic for EL0 PMU/SPM/Undef SysRegWrite handlers. -/
macro "sysreg_trap_tac" h:ident : tactic => `(tactic| (
  sysreg_step_tac $h
  all_goals (try ((with_reducible apply step_ite_app_feature_split) <;>
    (intro _; sysreg_step_tac $h)))
  all_goals (try ((with_reducible apply step_ite_feature_split) <;>
    (intro _; sysreg_step_tac $h)))
  all_goals (try ((with_reducible apply step_ite_el2At_split) <;>
    (intro _; sysreg_step_tac $h)))
))

end IsaWitness.ModelIface.Step.S3SysRegW
