/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.Cycle.Interface.Vocab

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive (Same)

namespace IsaWitness.ModelIface.Step.S3DcVa
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem same_trans {s t u : State} (h1 : Same s t) (h2 : Same t u) : Same s u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private theorem skipState_same (xs : List Nat) (s : State) : Same s (skipState xs s) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons x xs ih => exact same_trans ⟨rfl, rfl, rfl, rfl⟩ (ih (bumpState x s))

private def AnsAny {α : Type} (Q : α → Prop) (m : SailM α) (s : State) : Prop :=
  ∃ v t, m s = .ok v t ∧ Q v ∧ Same s t

private theorem ans_pure {α : Type} {Q : α → Prop} {a : α} {s : State} (h : Q a) :
    AnsAny Q (pure a) s := ⟨a, s, rfl, h, rfl, rfl, rfl, rfl⟩

private theorem ans_bind {α β : Type} {Q : α → Prop} {R : β → Prop}
    {x : SailM α} {k : α → SailM β} {s : State}
    (hx : AnsAny Q x s) (hk : ∀ v t, Q v → Same s t → AnsAny R (k v) t) :
    AnsAny R (x >>= k) s := by
  obtain ⟨v, t, hrun, hv, hst⟩ := hx
  obtain ⟨w, u, hkrun, hw, htu⟩ := hk v t hv hst
  refine ⟨w, u, ?_, hw, same_trans hst htu⟩
  show EStateM.bind x k s = _
  simp only [EStateM.bind, hrun, hkrun]

private theorem ans_ite {α : Type} {Q : α → Prop} {c : Prop} [Decidable c]
    {a b : SailM α} {s : State} (ha : c → AnsAny Q a s) (hb : ¬ c → AnsAny Q b s) :
    AnsAny Q (if c then a else b) s := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

private theorem ans_readReg {α : Type} (r : RegisterRef Regs α) (s : State) :
    AnsAny (fun v => v = r.get s.regs) (readReg r) s :=
  ⟨r.get s.regs, s, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ans_occLabel (n : Nat) (s : State) :
    AnsAny (fun _ => True) (occLabel n) s :=
  ⟨nextLabel n s, bumpState n s, occLabel_run n s, trivial, rfl, rfl, rfl, rfl⟩

private theorem ans_undefBool (n : Nat) (s : State) :
    AnsAny (fun _ => True) (do let l ← occLabel n; undefined_bool_at l ()) s :=
  ans_bind (ans_occLabel n s) fun _ t _ _ => ⟨_, t, rfl, trivial, rfl, rfl, rfl, rfl⟩

private theorem ans_undefSec (n : Nat) (s : State) :
    AnsAny (fun _ => True) (do let l ← occLabel n; undefined_SecurityState l ()) s :=
  ans_bind (ans_occLabel n s) fun _ t _ _ => ⟨_, t, rfl, trivial, rfl, rfl, rfl, rfl⟩

private theorem ans_undefBv (n w : Nat) (s : State) :
    AnsAny (fun _ => True) (do let l ← occLabel n; undefined_bitvector_at l w) s :=
  ans_bind (ans_occLabel n s) fun _ t _ _ => ⟨_, t, rfl, trivial, rfl, rfl, rfl, rfl⟩

private theorem ans_unkBool (s : State) :
    AnsAny (fun _ => True) (__UNKNOWN_boolean ()) s := by
  unfold __UNKNOWN_boolean
  exact ans_bind (ans_occLabel _ s) fun _ t _ _ => ⟨_, t, rfl, trivial, rfl, rfl, rfl, rfl⟩

private theorem ans_feature (f : Feature) (s : State) :
    AnsAny (fun v => v = featureAt s.regs f) (IsFeatureImplemented f) s :=
  ⟨featureAt s.regs f, s, feature_run f s, rfl, rfl, rfl, rfl, rfl⟩

private theorem ans_haveEL (el : BitVec 2) (s : State) :
    AnsAny (fun v => v = haveEL s.regs el) (HaveEL el) s :=
  ⟨haveEL s.regs el, s, Regime.haveEL_run el s, rfl, rfl, rfl, rfl, rfl⟩

private theorem ans_haveAArch64 (s : State) :
    AnsAny (fun v => v = haveAArch64 s.regs) (HaveAArch64 ()) s :=
  ⟨haveAArch64 s.regs, s, Regime.haveAArch64_run s, rfl, rfl, rfl, rfl, rfl⟩

private theorem isSec_mte (s : State) :
    (isSecureBelowEL3 s).2.mem = s.mem ∧ (isSecureBelowEL3 s).2.tags = s.tags ∧
      (isSecureBelowEL3 s).2.events = s.events := by
  unfold isSecureBelowEL3; split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

private theorem elK_mte (el : BitVec 2) (sec : Bool) (s : State) :
    (elK el sec s).2.mem = s.mem ∧ (elK el sec s).2.tags = s.tags ∧
      (elK el sec s).2.events = s.events := by
  unfold elK; dsimp only
  repeat' (first | split | exact ⟨rfl, rfl, rfl⟩)

private theorem ans_elUsing_false (el : BitVec 2) (hne : el ≠ EL0) {s : State}
    (h32 : noAArch32Above s.regs) : AnsAny (fun v => v = false) (ELUsingAArch32 el) s := by
  have hm1 := isSec_mte s
  have hm2 := elK_mte el (isSecureBelowEL3 s).1
    (bumpState 488 (bumpState 487 (isSecureBelowEL3 s).2))
  exact ⟨false, (elUsing el s).2, elUsing_false el s h32 hne ▸ elUsing_run el s hne, rfl,
    elUsing_regs el s, hm2.1.trans hm1.1, hm2.2.1.trans hm1.2.1, hm2.2.2.trans hm1.2.2⟩

private theorem ans_isSecureBelowEL3 (s : State) :
    AnsAny (fun _ => True) (IsSecureBelowEL3 ()) s := by
  have hm := isSec_mte s
  exact ⟨_, _, isSecureBelowEL3_run s, trivial, isSecureBelowEL3_regs s, hm.1, hm.2.1, hm.2.2⟩

private theorem ans_isSecureEL2 (s : State) :
    AnsAny (fun _ => True) (IsSecureEL2Enabled ()) s := by
  refine ⟨(isSecureEL2Enabled s).1, (isSecureEL2Enabled s).2, isSecureEL2Enabled_run s, trivial,
    isSecureEL2Enabled_regs s, ?_, ?_, ?_⟩
  all_goals
    unfold isSecureEL2Enabled; split
    · split
      · have hm1 := isSec_mte s
        have hm2 := elK_mte EL3 (isSecureBelowEL3 s).1
          (bumpState 488 (bumpState 487 (isSecureBelowEL3 s).2))
        first | exact hm2.1.trans hm1.1 | exact hm2.2.1.trans hm1.2.1 | exact hm2.2.2.trans hm1.2.2
      · rfl
    · rfl

private theorem ans_el2Enabled {s : State} (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    AnsAny (fun _ => True) (EL2Enabled ()) s :=
  ⟨SimdAccess.el2At s.regs, skipState (SimdAccess.el2Sites s.regs) s,
    IsaWitness.Std.Mem.el2_run s.regs h32 h64 s rfl, trivial, skipState_same _ s⟩

private theorem ans_elUsing0_any {s : State} (hEL : s.regs.PSTATE.EL = EL0)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    AnsAny (fun _ => True) (ELUsingAArch32 EL0) s := by
  unfold ELUsingAArch32 ELStateUsingAArch32
  refine ans_bind (ans_isSecureBelowEL3 s) fun sec t1 _ hs1 => ?_
  refine ans_bind (ans_undefBool 487 t1) fun _ t2 _ hs2 => ?_
  refine ans_bind (ans_undefBool 488 t2) fun _ t3 _ hs3 => ?_
  have hs13 : Same s t3 := same_trans hs1 (same_trans hs2 hs3)
  have hK : AnsAny (fun p => p.1 = true) (ELStateUsingAArch32K EL0 sec) t3 := by
    unfold ELStateUsingAArch32K
    have h320 : AnsAny (fun _ => True) (HaveAArch32EL EL0) t3 := by
      unfold HaveAArch32EL; simp only [show (EL0 == EL0) = true from rfl, ↓reduceIte]
      exact ⟨_, t3, feature_run .FEAT_AA32EL0 t3, trivial, rfl, rfl, rfl, rfl⟩
    refine ans_bind h320 fun a32 t4 _ hs4 => ?_
    refine ans_ite (fun _ => ans_pure rfl) fun _ => ?_
    simp only [show (EL0 == EL2) = false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have ha64 : haveAArch64 t4.regs = true := by
      unfold haveAArch64; rw [hs4.1, hs13.1]; simp [h64]
    refine ans_bind (ans_haveAArch64 t4) fun h64v t5 h64eq hs5 => ?_
    rw [h64eq, ha64]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ans_bind (ans_unkBool t5) fun _ t6 _ hs6 => ?_
    have hs16 : Same s t6 := same_trans hs13 (same_trans hs4 (same_trans hs5 hs6))
    refine ans_bind (Q := fun _ => True) ?_ fun _ t7 _ hs7 => ?_
    · refine ans_bind (ans_haveEL EL3 t6) fun _ u _ _ =>
        ans_ite (fun _ => ans_bind (Q := fun _ => True) (ans_ite (fun _ =>
          ans_bind (Q := fun _ => True) (ans_pure trivial) fun _ u0 _ _ =>
            ans_ite (fun _ => ans_pure trivial) fun _ =>
            ans_bind (ans_readReg _ u0) fun _ _ _ _ => ans_pure trivial) fun _ =>
          ans_bind (Q := fun _ => True)
            (ans_bind (by unfold HaveSecureEL2Ext; exact ans_feature .FEAT_SEL2 u)
            fun _ _ _ _ => ans_pure trivial) fun _ u1 _ _ =>
            ans_ite (fun _ => ans_pure trivial) fun _ =>
              ans_bind (ans_readReg _ u1) fun _ _ _ _ => ans_pure trivial) fun _ u1 _ _ =>
          ans_ite (fun _ => ans_bind (ans_readReg _ u1) fun _ _ _ _ => ans_pure trivial)
            fun _ => ans_pure trivial) fun _ =>
          ans_bind (Q := fun _ => True) (ans_pure trivial) fun _ u1 _ _ =>
            ans_ite (fun _ => ans_bind (ans_readReg _ u1) fun _ _ _ _ => ans_pure trivial)
              fun _ => ans_pure trivial
    · refine ans_bind (Q := fun _ => True) ?_ fun _ t8 _ hs8 => ?_
      · refine ans_ite (fun _ => ans_pure trivial) fun _ =>
          ans_bind (ans_haveEL EL2 t7) fun _ u _ _ =>
            ans_ite (fun _ => ans_bind (Q := fun _ => True)
              (ans_ite (fun _ => ans_pure trivial) fun _ =>
                ans_bind (by unfold HaveSecureEL2Ext; exact ans_feature .FEAT_SEL2 u)
                  fun _ u1 _ _ =>
                  ans_ite (fun _ => ans_bind (ans_readReg _ u1) fun _ _ _ _ => ans_pure trivial)
                    fun _ => ans_pure trivial) fun _ u1 _ _ =>
              ans_ite (fun _ => ans_bind (Q := fun _ => True)
                (ans_bind (Q := fun _ => True)
                  (ans_bind (by unfold HaveVirtHostExt; exact ans_feature .FEAT_VHE u1)
                  fun _ u2 _ _ => ans_ite (fun _ => ans_bind (ans_readReg _ u2) fun _ u3 _ _ =>
                    ans_bind (ans_readReg _ u3) fun _ _ _ _ => ans_pure trivial)
                    fun _ => ans_pure trivial)
                  fun _ _ _ _ => ans_pure trivial) fun _ u2 _ _ =>
                ans_ite (fun _ => ans_bind (ans_readReg _ u2) fun _ _ _ _ => ans_pure trivial)
                  fun _ => ans_pure trivial) fun _ =>
                ans_bind (Q := fun _ => True) (ans_pure trivial) fun _ u2 _ _ =>
                  ans_ite (fun _ => ans_bind (ans_readReg _ u2) fun _ _ _ _ => ans_pure trivial)
                    fun _ => ans_pure trivial) fun _ =>
              ans_bind (Q := fun _ => True) (ans_pure trivial) fun _ u1 _ _ =>
                ans_ite (fun _ => ans_bind (Q := fun _ => True)
                  (ans_bind (Q := fun _ => True)
                    (ans_bind (by unfold HaveVirtHostExt; exact ans_feature .FEAT_VHE u1)
                    fun _ u2 _ _ => ans_ite (fun _ => ans_bind (ans_readReg _ u2) fun _ u3 _ _ =>
                      ans_bind (ans_readReg _ u3) fun _ _ _ _ => ans_pure trivial)
                      fun _ => ans_pure trivial)
                    fun _ _ _ _ => ans_pure trivial) fun _ u2 _ _ =>
                  ans_ite (fun _ => ans_bind (ans_readReg _ u2) fun _ _ _ _ => ans_pure trivial)
                    fun _ => ans_pure trivial) fun _ =>
                  ans_bind (Q := fun _ => True) (ans_pure trivial) fun _ u2 _ _ =>
                    ans_ite (fun _ => ans_bind (ans_readReg _ u2) fun _ _ _ _ => ans_pure trivial)
                      fun _ => ans_pure trivial
      · have hs18 : Same s t8 := same_trans hs16 (same_trans hs7 hs8)
        refine ans_bind (Q := fun p => p.2 = true) ?_ fun p t9 hp _ => ?_
        · refine ans_ite (fun _ => ans_bind (ans_readReg _ t8) fun ps u hps hsu => ?_)
            fun _ => ans_pure rfl
          have hpsEL : ps.EL = EL0 := by rw [hps, hs18.1]; exact hEL
          rw [hpsEL]; simp only [beq_self_eq_true, ↓reduceIte]
          exact ans_bind (ans_readReg _ u) fun _ _ _ _ => ans_pure rfl
        · rw [hp]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ans_bind (ans_pure rfl) fun _ _ _ _ => ans_pure rfl
  refine ans_bind hK fun p t4 hp _ => ?_
  rcases p with ⟨k, a⟩; simp only at hp; rw [hp]
  exact ans_bind (Q := fun _ => True) ⟨(), t4, rfl, trivial, rfl, rfl, rfl, rfl⟩
    fun _ _ _ _ => ans_pure trivial

private theorem ans_profilingBufferOwner {s : State} (hEL3 : haveEL s.regs EL3 = true)
    (hNoRme : featureAt s.regs .FEAT_RME = false) :
    AnsAny (fun p => p.2 = EL1 ∨ p.2 = EL2) (ProfilingBufferOwner ()) s := by
  unfold ProfilingBufferOwner
  refine ans_bind (ans_undefSec 583 s) fun _ t1 _ hs1 => ?_
  refine ans_bind (ans_haveEL EL3 t1) fun b3 t2 hb3 hs2 => ?_
  have hb3t : b3 = true := hb3.trans (by rw [hs1.1]; exact hEL3)
  rw [hb3t]; simp only [↓reduceIte]
  refine ans_bind (Q := fun _ => True) ?_ fun ss t3 _ hs3 => ?_
  · refine ans_bind (ans_undefBv 584 3 t2) fun _ t _ hs => ?_
    refine ans_bind (by unfold HaveRME; exact ans_feature .FEAT_RME t) fun brme t' hbrme hs' => ?_
    have hrmef : brme = false := hbrme.trans (by rw [hs.1, hs2.1, hs1.1]; exact hNoRme)
    rw [hrmef]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ans_bind (Q := fun _ => True)
      (ans_bind (ans_readReg _ t') fun _ _ _ _ => ans_pure trivial) fun _ _ _ _ =>
      ans_pure trivial
  · refine ans_bind (ans_undefBv 585 2 t3) fun _ t4 _ hs4 => ?_
    refine ans_bind (ans_bind (ans_haveEL EL2 t4) fun b2 t _ _ =>
      ans_ite (fun _ => ans_ite (fun _ => ans_pure trivial) fun _ => ans_isSecureEL2 t)
        fun _ => ans_pure trivial) fun b13 t5 _ _ => ?_
    refine ans_bind (ans_ite (fun _ => ans_bind (ans_readReg _ t5) fun w _ _ _ =>
      ans_pure (by split <;> simp)) fun _ => ans_pure (Or.inl rfl)) fun el _ hel _ =>
      ans_pure hel

private theorem ans_profilingBufferEnabled {s : State} (h32 : noAArch32Above s.regs)
    (hEL3 : haveEL s.regs EL3 = true) (hNoRme : featureAt s.regs .FEAT_RME = false)
    (hPmb : _get_PMBLIMITR_EL1_Type_E (Register.PMBLIMITR_EL1.get s.regs) = 0#1) :
    AnsAny (fun v => v = false) (ProfilingBufferEnabled ()) s := by
  unfold ProfilingBufferEnabled
  refine ans_bind (ans_undefBv 586 2 s) fun _ t3 _ hs3 => ?_
  refine ans_bind (ans_undefSec 587 t3) fun _ t4 _ hs4 => ?_
  have hs04 : Same s t4 := same_trans hs3 hs4
  refine ans_bind (by unfold HaveStatisticalProfiling; exact ans_feature .FEAT_SPE t4)
    fun _ t5 _ hs5 => ?_
  refine ans_ite (fun _ => ans_pure rfl) fun _ => ?_
  have hs05 : Same s t5 := same_trans hs04 hs5
  refine ans_bind (ans_profilingBufferOwner (hs05.1.symm ▸ hEL3) (hs05.1.symm ▸ hNoRme))
    fun own t6 hown hs6 => ?_
  refine ans_bind (ans_undefBv 588 2 t6) fun _ t7 _ hs7 => ?_
  have hs07 : Same s t7 := same_trans hs05 (same_trans hs6 hs7)
  refine ans_bind (by unfold HaveRME; exact ans_feature .FEAT_RME t7)
    fun brme t8 hbrme hs8 => ?_
  have hrmef : brme = false := hbrme.trans (by rw [hs07.1]; exact hNoRme)
  rw [hrmef]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine ans_bind (Q := fun _ => True) (ans_bind (ans_readReg _ t8) fun _ _ _ _ => ans_pure trivial)
    fun _ t9 _ hs9 => ?_
  refine ans_bind (ans_undefBool 589 t9) fun _ t10 _ hs10 => ?_
  have hs010 : Same s t10 := same_trans hs07 (same_trans hs8 (same_trans hs9 hs10))
  have hne0 : own.2 ≠ EL0 := by rcases hown with h | h <;> rw [h] <;> decide
  refine ans_bind (ans_elUsing_false own.2 hne0 (hs010.1.symm ▸ h32)) fun _ t10a _ hs10a => ?_
  refine ans_bind (Q := fun _ => True) (ans_pure trivial) fun _ t10b _ hs10b => ?_
  refine ans_bind (Q := fun _ => True) (ans_pure trivial) fun _ t11 _ hs11 => ?_
  have hs011 : Same s t11 := same_trans hs010 (same_trans hs10a (same_trans hs10b hs11))
  refine ans_ite (fun _ => ?_) (fun _ =>
    ans_bind (Q := fun b => b = false) (ans_pure rfl) fun b _ hb _ => by
    rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ans_pure rfl)
  refine ans_bind (Q := fun b => b = false) (ans_bind (ans_readReg _ t11) fun w _ hw _ =>
    ans_pure (by rw [hw, hs011.1, hPmb]; rfl)) fun b _ hb _ => by
    rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ans_pure rfl

private theorem kmc_atom {r : Regs} (h : KernelMaintainedCfg r) (a : Atom)
    (ha : a ∈ kernelMaintainedCfgAtoms) : a.holds r = true :=
  h.atoms a ha

/-- Direct proof of `Debug.Answers (StatisticalProfilingEnabled ()) s false` from `s.regs` only. -/
theorem speOff_of_regs {s : State} (hUser : Debug.UserCtx s) (hNS : NonSecureCycle s.regs)
    (hKmc : KernelMaintainedCfg s.regs) :
    Debug.Answers (StatisticalProfilingEnabled ()) s false := by
  intro t hsame
  have h32 : noAArch32Above t.regs := by rw [hsame.1]; exact hUser.noAArch32Above
  have h64 : featureAt t.regs .FEAT_AA64EL0 = true := by rw [hsame.1]; exact hUser.aa64el0
  have hRW : t.regs.PSTATE.nRW = 0#1 := by rw [hsame.1]; exact hUser.aarch64
  have hEL3 : haveEL t.regs EL3 = true := by rw [hsame.1]; exact hNS.2.1
  have hNoRme : featureAt t.regs .FEAT_RME = false := by rw [hsame.1]; exact hNS.1
  have hPmb : _get_PMBLIMITR_EL1_Type_E (Register.PMBLIMITR_EL1.get t.regs) = 0#1 := by
    have h0 := kmc_atom hKmc (.sys64 .PMBLIMITR_EL1 0 1 0#1) (by simp [kernelMaintainedCfgAtoms])
    simp only [Atom.holds, beq_iff_eq] at h0
    rw [hsame.1]; exact h0
  suffices AnsAny (fun v => v = false) (StatisticalProfilingEnabled ()) t by
    obtain ⟨v, u, hrun, hv, hsu⟩ := this; exact ⟨u, hv ▸ hrun, hsu⟩
  unfold StatisticalProfilingEnabled
  refine ans_bind (ans_readReg _ t) fun ps t0 _ hs0 => ?_
  unfold StatisticalProfilingEnabled__1
  refine ans_bind (ans_undefBv 590 2 t0) fun _ t1 _ hs1 => ?_
  refine ans_bind (ans_undefSec 591 t1) fun _ t2 _ hs2 => ?_
  have hs02 : Same t t2 := same_trans hs0 (same_trans hs1 hs2)
  refine ans_bind (Q := fun b => b = true) ?_ fun b _ hb _ => ?_
  · refine ans_bind (by unfold HaveStatisticalProfiling; exact ans_feature .FEAT_SPE t2)
      fun b1 u _ hsu => ?_
    refine ans_bind (Q := fun _ => True) (ans_pure trivial) fun _ u0 _ hsu0 => ?_
    have hjp : ∀ b u, Same t2 u → AnsAny (fun v => v = true)
        (if b = true then pure true else do let w ← ProfilingBufferEnabled (); pure !w) u := by
      intro b u hu
      refine ans_ite (fun _ => ans_pure rfl) fun _ => ?_
      have hu' : Same t u := same_trans hs02 hu
      exact ans_bind (ans_profilingBufferEnabled (hu'.1.symm ▸ h32) (hu'.1.symm ▸ hEL3)
        (hu'.1.symm ▸ hNoRme) (hu'.1.symm ▸ hPmb)) fun bv _ hbv _ => ans_pure (by rw [hbv]; rfl)
    refine ans_ite (fun _ => ans_bind (Q := fun b => b = true) (ans_pure rfl) fun b u1 hb hsu1 => by
      subst hb; exact hjp true u1 (same_trans hsu (same_trans hsu0 hsu1))) fun _ => ?_
    refine ans_bind (Q := fun _ => True) ?_ fun b u2 _ hsu2 =>
      hjp b u2 (same_trans hsu (same_trans hsu0 hsu2))
    unfold UsingAArch32
    refine ans_bind (ans_readReg _ u0) fun ps u1 hps hsu1 => ?_
    have hpsRW : ps.nRW = 0#1 := by rw [hps, hsu0.1, hsu.1, hs02.1]; exact hRW
    have hfalse : (ps.nRW == 1#1) = false := by rw [hpsRW]; rfl
    refine ans_bind (Q := fun _ => True)
      (by unfold HaveAArch32; exact ans_bind (ans_readReg _ u1) fun _ _ _ _ => ans_pure trivial)
      fun _ u2 _ hsu2 => ?_
    have hsu2t : Same t2 u2 := same_trans hsu (same_trans hsu0 (same_trans hsu1 hsu2))
    simp only [hfalse, Bool.not_false]
    have hjp1 : ∀ u3, Same t2 u3 → AnsAny (fun _ => True) (do
        let w__2 ← HaveAArch64 ()
        if (!w__2) = true then do
          ArmFull.assert false "sail-inputs/03-v8_base.sail:4032.22-4032.23"
          pure false
        else pure false) u3 := by
      intro u3 hsu3
      refine ans_bind (ans_haveAArch64 u3) fun h64v u4 h64eq _ => ?_
      have ha64 : haveAArch64 u3.regs = true := by
        unfold haveAArch64; rw [hsu3.1, hs02.1]; simp [h64]
      rw [h64eq, ha64]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ans_pure trivial
    refine ans_ite (fun _ =>
      ans_bind (Q := fun _ => True) ⟨(), u2, rfl, trivial, rfl, rfl, rfl, rfl⟩
      fun _ u3 _ hsu3 => hjp1 u3 (same_trans hsu2t hsu3)) (fun _ => hjp1 u2 hsu2t)
  · rw [hb]; simp only [↓reduceIte]; exact ans_pure rfl

/-- Direct proof of `Debug.Answers (BranchRecordAllowed s.regs.PSTATE.EL) s false` from `s.regs`. -/
theorem brbeOff_of_regs {s : State} (hUser : Debug.UserCtx s) (_hNS : NonSecureCycle s.regs)
    (hKmc : KernelMaintainedCfg s.regs) :
    Debug.Answers (BranchRecordAllowed s.regs.PSTATE.EL) s false := by
  intro t hsame
  have hEL : t.regs.PSTATE.EL = EL0 := by rw [hsame.1]; exact hUser.el0
  have hRW : t.regs.PSTATE.nRW = 0#1 := by rw [hsame.1]; exact hUser.aarch64
  have h32 : noAArch32Above t.regs := by rw [hsame.1]; exact hUser.noAArch32Above
  have h64 : featureAt t.regs .FEAT_AA64EL0 = true := by rw [hsame.1]; exact hUser.aa64el0
  have hSec : SecurityEncodingValid t.regs := by rw [hsame.1]; exact hUser.securityEncoding
  have hB1 : _get_BRBCR_EL1_Type_E0BRE (Register.BRBCR_EL1.get t.regs) = 0#1 := by
    have h0 := kmc_atom hKmc (.sys64 .BRBCR_EL1 0 1 0#1) (by simp [kernelMaintainedCfgAtoms])
    simp only [Atom.holds, beq_iff_eq] at h0
    rw [hsame.1]; exact h0
  have hB2 : _get_BRBCR_EL2_Type_E0HBRE (Register.BRBCR_EL2.get t.regs) = 0#1 := by
    have h0 := kmc_atom hKmc (.sys64 .BRBCR_EL2 0 1 0#1) (by simp [kernelMaintainedCfgAtoms])
    simp only [Atom.holds, beq_iff_eq] at h0
    rw [hsame.1]; exact h0
  rw [hUser.el0]
  suffices AnsAny (fun v => v = false) (BranchRecordAllowed EL0) t by
    obtain ⟨v, u, hrun, hv, hsu⟩ := this; exact ⟨u, hv ▸ hrun, hsu⟩
  unfold BranchRecordAllowed
  refine ans_bind (ans_elUsing0_any hEL h64) fun _ t1 _ hs1 => ?_
  refine ans_ite (fun _ => ans_pure rfl) fun _ => ?_
  refine ans_bind (ans_readReg _ t1) fun _ t2 _ hs2 => ?_
  refine ans_ite (fun _ => ans_pure rfl) fun _ => ?_
  simp only [show (EL0 == EL3) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  refine ans_bind (Q := fun b => b = false) (ans_pure rfl) fun b3 t3 hb3 hs3 => ?_
  rw [hb3]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hs03 : Same t t3 := same_trans hs1 (same_trans hs2 hs3)
  refine ans_bind (Q := fun _ => True) ?_ fun _ t4 _ hs4 => ?_
  · refine ans_bind (ans_haveEL EL3 t3) fun _ u _ hsu => ?_
    refine ans_ite (fun _ => ans_bind (ans_readReg _ u) fun _ u0 _ hsu0 =>
      ans_bind (Q := fun _ => True) (ans_pure trivial) fun _ u1 _ hsu1 =>
      let hsu1 := same_trans hsu0 hsu1
      ans_ite (fun _ => ans_pure trivial) fun _ =>
        have hcs : AnsAny (fun _ => True) (CurrentSecurityState ()) u1 := by
          unfold CurrentSecurityState
          refine ans_bind (ans_readReg _ u1) fun ps u2 hps hsu2 => ?_
          have hu1 : Same t u1 := same_trans hs03 (same_trans hsu hsu1)
          have hu2 : Same t u2 := same_trans hu1 hsu2
          have hEL2 : ps.EL = EL0 := by rw [hps, hu1.1]; exact hEL
          rw [hEL2]
          refine ⟨IsaWitness.Std.Mem.security0 u2.regs, IsaWitness.Std.Mem.security0State u2,
            IsaWitness.Std.Mem.securityStateAtEL0_run u2 (hu2.1.symm ▸ h32) (hu2.1.symm ▸ hSec),
            trivial, ?_⟩
          rw [IsaWitness.Std.Mem.security0State_eq u2 (hu2.1.symm ▸ h32)]
          exact skipState_same _ u2
        ans_bind hcs fun _ u2a _ _ =>
          ans_bind (Q := fun _ => True) (ans_pure trivial) fun _ u2 _ _ =>
          ans_ite (fun _ => ans_bind (ans_readReg _ u2) fun _ _ _ _ => ans_pure trivial)
            fun _ => ans_pure trivial) fun _ => ans_pure trivial
  · refine ans_ite (fun _ => ans_pure rfl) fun _ => ?_
    simp only [show (EL0 == EL2) = false from rfl,
      show (EL0 == EL1) = false from rfl, show (EL0 == EL0) = true from rfl,
      Bool.false_eq_true, ↓reduceIte]
    have hs04 : Same t t4 := same_trans hs03 hs4
    refine ans_bind (Q := fun _ => True)
      (ans_bind (ans_el2Enabled (hs04.1.symm ▸ h32) (hs04.1.symm ▸ h64))
      fun _ u _ _ => ans_ite (fun _ => ans_bind (ans_readReg _ u) fun _ _ _ _ => ans_pure trivial)
        fun _ => ans_pure trivial) fun _ t5 _ hs5 => ?_
    have hs05 : Same t t5 := same_trans hs04 hs5
    refine ans_ite (fun _ => ans_bind (ans_readReg _ t5) fun w _ hw _ =>
      ans_pure (by rw [hw, hs05.1, hB2]; rfl)) fun _ =>
      ans_bind (ans_readReg _ t5) fun w _ hw _ =>
      ans_pure (by rw [hw, hs05.1, hB1]; rfl)

end IsaWitness.ModelIface.Step.S3DcVa
