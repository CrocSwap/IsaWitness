/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3SysRegW03B
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.Kit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.S3SysRegW
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Pure-read SailM computation preserving `regs`, `mem`, `tags` relative to `s`. -/
def PsO {α : Type} (s : State) (m : SailM α) : Prop :=
  ∀ u, u.regs = s.regs → u.mem = s.mem → u.tags = s.tags →
    ∃ v u', m u = .ok v u' ∧ u'.regs = s.regs ∧ u'.mem = s.mem ∧ u'.tags = s.tags

/-- Pure-read `SailM Bool` whose `true` result guarantees `el2At s.regs = true`. -/
def PsOEL2 (s : State) (m : SailM Bool) : Prop :=
  ∀ u, u.regs = s.regs → u.mem = s.mem → u.tags = s.tags →
    ∃ v u', m u = .ok v u' ∧ u'.regs = s.regs ∧ u'.mem = s.mem ∧ u'.tags = s.tags ∧
      (v = true → SimdAccess.el2At s.regs = true)

theorem pso_pure {α : Type} (s : State) (a : α) : PsO s (pure a : SailM α) :=
  fun u hr hm ht => ⟨a, u, rfl, hr, hm, ht⟩

theorem pso_readReg {α : Type} (s : State) (reg : RegisterRef Regs α) :
    PsO s (readReg reg) :=
  fun u hr hm ht => ⟨reg.get u.regs, u, rfl, hr, hm, ht⟩

theorem pso_feature (s : State) (ft : Feature) : PsO s (IsFeatureImplemented ft) :=
  fun u hr hm ht => ⟨featureAt u.regs ft, u, feature_run ft u, hr, hm, ht⟩

theorem pso_haveEL (s : State) (el : BitVec 2) : PsO s (HaveEL el) :=
  fun u hr hm ht => ⟨haveEL u.regs el, u, Regime.haveEL_run el u, hr, hm, ht⟩

theorem pso_el2Enabled {s : State} (h : SysRegWriteCtx s) : PsO s (EL2Enabled ()) := by
  intro u hr hm ht
  have h32 : noAArch32Above u.regs := hr ▸ h.noA32
  have h64 : featureAt u.regs .FEAT_AA64EL0 = true := hr ▸ h.aa64el0
  refine ⟨el2At u.regs, BtiStep.bumpsState (el2Sites u.regs) u, el2Query_run u h32 h64, ?_, ?_, ?_⟩
  · rw [bumpsState_regs_eq, hr]
  · rw [bumpsState_mem_eq, hm]
  · rw [bumpsState_tags_eq, ht]

theorem pso_assert {s : State} (p : Bool) (msg : String) (hp : p = true) :
    PsO s (ArmFull.assert p msg) := by
  subst hp; exact fun u hr hm ht => ⟨(), u, rfl, hr, hm, ht⟩

theorem pso_bind {α β : Type} {s : State} {a : SailM α} {k : α → SailM β}
    (ha : PsO s a) (hk : ∀ v, PsO s (k v)) : PsO s (a >>= k) := by
  intro u hr hm ht
  obtain ⟨v, t, h1, hr1, hm1, ht1⟩ := ha u hr hm ht
  obtain ⟨w, t', h2, hr2, hm2, ht2⟩ := hk v t hr1 hm1 ht1
  refine ⟨w, t', ?_, hr2, hm2, ht2⟩
  simp only [bind, EStateM.bind, h1]; exact h2

theorem pso_ite {α : Type} {s : State} (c : Prop) [Decidable c] {a b : SailM α}
    (ht : c → PsO s a) (hf : ¬ c → PsO s b) : PsO s (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact hf h

theorem pso_read_gpr (s : State) (n : Nat) : PsO s (read_gpr n) := by
  unfold read_gpr
  split <;> first | exact pso_readReg s _ | exact pso_pure s _

theorem pso_xRead64 {s : State} (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) : PsO s (X_read t 64) := by
  unfold X_read get_R
  have h1 : ((t ≥b 0) && (t ≤b 31)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ht
  have h2 : (((64 : Nat) == 32) || ((64 : Nat) == 64)) = true := by decide
  refine pso_bind (pso_assert _ _ h1) fun _ => pso_bind (pso_assert _ _ h2) fun _ =>
    pso_ite _ (fun _ => pso_bind (pso_read_gpr s _) fun _ => pso_pure s _) (fun _ => pso_pure s _)

theorem pso_physicalCountInt (s : State) : PsO s (PhysicalCountInt ()) := by
  unfold PhysicalCountInt
  exact pso_bind (pso_readReg s _) fun _ => pso_pure s _

theorem psoel2_el2Enabled {s : State} (h : SysRegWriteCtx s) : PsOEL2 s (EL2Enabled ()) := by
  intro u hr hm ht
  have h32 : noAArch32Above u.regs := hr ▸ h.noA32
  have h64 : featureAt u.regs .FEAT_AA64EL0 = true := hr ▸ h.aa64el0
  refine ⟨el2At u.regs, BtiStep.bumpsState (el2Sites u.regs) u, el2Query_run u h32 h64,
    ?_, ?_, ?_, fun hv => hr ▸ hv⟩
  · rw [bumpsState_regs_eq, hr]
  · rw [bumpsState_mem_eq, hm]
  · rw [bumpsState_tags_eq, ht]

theorem psoel2_pure_false (s : State) : PsOEL2 s (pure false) :=
  fun u hr hm ht => ⟨false, u, rfl, hr, hm, ht, fun h => by cases h⟩

theorem psoel2_pure_of {s : State} {b : Bool} (hb : b = true → SimdAccess.el2At s.regs = true) :
    PsOEL2 s (pure b) :=
  fun u hr hm ht => ⟨b, u, rfl, hr, hm, ht, hb⟩

theorem psoel2_of_el2 {s : State} {m : SailM Bool} (hm : PsO s m)
    (he2 : SimdAccess.el2At s.regs = true) : PsOEL2 s m := by
  intro u hr hmem ht
  obtain ⟨v, t, h1, hr1, hm1, ht1⟩ := hm u hr hmem ht
  exact ⟨v, t, h1, hr1, hm1, ht1, fun _ => he2⟩

theorem psoel2_bind_pso {α : Type} {s : State} {a : SailM α} {k : α → SailM Bool}
    (ha : PsO s a) (hk : ∀ v, PsOEL2 s (k v)) : PsOEL2 s (a >>= k) := by
  intro u hr hm ht
  obtain ⟨v, t, h1, hr1, hm1, ht1⟩ := ha u hr hm ht
  obtain ⟨w, t', h2, hr2, hm2, ht2, hel2⟩ := hk v t hr1 hm1 ht1
  refine ⟨w, t', ?_, hr2, hm2, ht2, hel2⟩
  simp only [bind, EStateM.bind, h1]; exact h2

theorem psoel2_bind_el2 {s : State} {a : SailM Bool} {k : Bool → SailM Bool}
    (ha : PsOEL2 s a) (hk : ∀ b, (b = true → SimdAccess.el2At s.regs = true) → PsOEL2 s (k b)) :
    PsOEL2 s (a >>= k) := by
  intro u hr hm ht
  obtain ⟨v, t, h1, hr1, hm1, ht1, hv⟩ := ha u hr hm ht
  obtain ⟨w, t', h2, hr2, hm2, ht2, hel2⟩ := hk v hv t hr1 hm1 ht1
  refine ⟨w, t', ?_, hr2, hm2, ht2, hel2⟩
  simp only [bind, EStateM.bind, h1]; exact h2

theorem psoel2_ite {s : State} (c : Prop) [Decidable c] {a b : SailM Bool}
    (ht : c → PsOEL2 s a) (hf : ¬ c → PsOEL2 s b) : PsOEL2 s (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact hf h

theorem pso_bind_assoc {α β γ : Type} {s : State} {a : SailM α} {b : α → SailM β}
    {k : β → SailM γ} (h : PsO s (a >>= fun x => b x >>= k)) : PsO s ((a >>= b) >>= k) := by
  intro u hr hm ht
  have heq : ((a >>= b) >>= k) u = (a >>= fun x => b x >>= k) u := by
    simp only [bind, EStateM.bind]; cases a u <;> rfl
  rw [heq]; exact h u hr hm ht

theorem pso_bind_pure {α β : Type} {s : State} {a : α} {k : α → SailM β}
    (h : PsO s (k a)) : PsO s (pure a >>= k) := h

theorem pso_bind_ite {α β : Type} {s : State} (c : Prop) [Decidable c] {a b : SailM α}
    {k : α → SailM β} (ha : c → PsO s (a >>= k)) (hb : ¬ c → PsO s (b >>= k)) :
    PsO s ((if c then a else b) >>= k) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem psoel2_bind_assoc {α β : Type} {s : State} {a : SailM α} {b : α → SailM β}
    {k : β → SailM Bool} (h : PsOEL2 s (a >>= fun x => b x >>= k)) :
    PsOEL2 s ((a >>= b) >>= k) := by
  intro u hr hm ht
  have heq : ((a >>= b) >>= k) u = (a >>= fun x => b x >>= k) u := by
    simp only [bind, EStateM.bind]; cases a u <;> rfl
  rw [heq]; exact h u hr hm ht

theorem psoel2_bind_pure {α : Type} {s : State} {a : α} {k : α → SailM Bool}
    (h : PsOEL2 s (k a)) : PsOEL2 s (pure a >>= k) := h

theorem psoel2_bind_ite {α : Type} {s : State} (c : Prop) [Decidable c] {a b : SailM α}
    {k : α → SailM Bool} (ha : c → PsOEL2 s (a >>= k)) (hb : ¬ c → PsOEL2 s (b >>= k)) :
    PsOEL2 s ((if c then a else b) >>= k) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

/-- Uniform lift of `SysRegWriteOutcome` over `u` with same `regs/mem/tags` as `s`. -/
def OutAt (s : State) (m : SailM Unit) : Prop :=
  ∀ u, u.regs = s.regs → u.mem = s.mem → u.tags = s.tags → SysRegWriteOutcome s (m u)

theorem out_of_outAt {s : State} {m : SailM Unit} (h : OutAt s m) :
    SysRegWriteOutcome s (m s) := h s rfl rfl rfl

theorem outAt_bind_assoc {α β : Type} {s : State} {a : SailM α} {b : α → SailM β}
    {k : β → SailM Unit} (h : OutAt s (a >>= fun x => b x >>= k)) :
    OutAt s ((a >>= b) >>= k) := by
  intro u hr hm ht
  have heq : ((a >>= b) >>= k) u = (a >>= fun x => b x >>= k) u := by
    simp only [bind, EStateM.bind]; cases a u <;> rfl
  rw [heq]; exact h u hr hm ht

theorem outAt_bind_pure {α : Type} {s : State} {a : α} {k : α → SailM Unit}
    (h : OutAt s (k a)) : OutAt s (pure a >>= k) := h

theorem outAt_bind_readReg {α : Type} {s : State} {reg : RegisterRef Regs α}
    {k : α → SailM Unit} (h : OutAt s (k (reg.get s.regs))) :
    OutAt s (readReg reg >>= k) := fun u hr hm ht => by
  have heq : (readReg reg >>= k) u = k (reg.get s.regs) u := by
    change k (reg.get u.regs) u = k (reg.get s.regs) u; rw [hr]
  rw [heq]; exact h u hr hm ht

theorem outAt_bind_edscr {s : State} {k : BitVec 32 → SailM Unit}
    (h : ∀ v, OutAt s (k v)) : OutAt s (EDSCR_read () >>= k) :=
  fun u hr hm ht => h _ u hr hm ht

theorem outAt_bind_halted {s : State} (hs : SysRegWriteCtx s) {k : Bool → SailM Unit}
    (h : OutAt s (k false)) : OutAt s (Halted () >>= k) := by
  intro u hr hm ht
  have hH : Halted () u = .ok false u := by
    rw [IsaWitness.Std.halted_run, hr, hs.haltedFalse]
  simp only [bind, EStateM.bind, hH]
  exact h u hr hm ht

theorem outAt_bind_haveEL {s : State} {el : BitVec 2} {k : Bool → SailM Unit}
    (h : OutAt s (k (haveEL s.regs el))) : OutAt s (HaveEL el >>= k) := by
  intro u hr hm ht
  simp only [bind, EStateM.bind, Regime.haveEL_run, hr]
  exact h u hr hm ht

theorem outAt_bind_pso {α : Type} {s : State} {a : SailM α} {k : α → SailM Unit}
    (ha : PsO s a) (hk : ∀ v, OutAt s (k v)) : OutAt s (a >>= k) := by
  intro u hr hm ht
  obtain ⟨v, t, h1, hr1, hm1, ht1⟩ := ha u hr hm ht
  simp only [bind, EStateM.bind, h1]
  exact hk v t hr1 hm1 ht1

theorem outAt_bind_el2 {s : State} {a : SailM Bool} {k : Bool → SailM Unit}
    (ha : PsOEL2 s a) (hk : ∀ b, (b = true → SimdAccess.el2At s.regs = true) → OutAt s (k b)) :
    OutAt s (a >>= k) := by
  intro u hr hm ht
  obtain ⟨v, t, h1, hr1, hm1, ht1, hv⟩ := ha u hr hm ht
  simp only [bind, EStateM.bind, h1]
  exact hk v hv t hr1 hm1 ht1

theorem outAt_bind_ite {α : Type} {s : State} (c : Prop) [Decidable c] {a b : SailM α}
    {k : α → SailM Unit} (ha : c → OutAt s (a >>= k)) (hb : ¬ c → OutAt s (b >>= k)) :
    OutAt s ((if c then a else b) >>= k) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem outAt_bind_ite_true {α : Type} {s : State} {c : Bool} {a b : SailM α}
    {k : α → SailM Unit} (hc : c = true) (ha : OutAt s (a >>= k)) :
    OutAt s ((if c = true then a else b) >>= k) := by
  rw [hc]; exact ha

theorem outAt_bind_ite_false {α : Type} {s : State} {c : Bool} {a b : SailM α}
    {k : α → SailM Unit} (hc : c = false) (hb : OutAt s (b >>= k)) :
    OutAt s ((if c = true then a else b) >>= k) := by
  rw [hc]; exact hb

theorem outAt_ite {s : State} (c : Prop) [Decidable c] {a b : SailM Unit}
    (ht : c → OutAt s a) (hf : ¬ c → OutAt s b) : OutAt s (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact hf h

theorem outAt_ite_true {s : State} {c : Bool} {a b : SailM Unit}
    (hc : c = true) (ha : OutAt s a) : OutAt s (if c = true then a else b) := by
  rw [hc]; exact ha

theorem outAt_ite_false {s : State} {c : Bool} {a b : SailM Unit}
    (hc : c = false) (hb : OutAt s b) : OutAt s (if c = true then a else b) := by
  rw [hc]; exact hb

theorem outAt_undef (s : State) : OutAt s (sailThrow (exception.Error_Undefined ())) :=
  fun u hr hm ht => Or.inl ⟨u, rfl, hr, hm, ht⟩

theorem outAt_trap_el1 (s : State) (ec : Int)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 29) :
    OutAt s (AArch64_SystemAccessTrap EL1 ec) :=
  fun u hr hm ht => Or.inr (Or.inl ⟨u, EL1, ec, Or.inl rfl, hec, rfl, hr, hm, ht⟩)

theorem outAt_trap_el2 (s : State) (ec : Int)
    (hel2 : SimdAccess.el2At s.regs = true)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 29) :
    OutAt s (AArch64_SystemAccessTrap EL2 ec) :=
  fun u hr hm ht => Or.inr (Or.inl ⟨u, EL2, ec, Or.inr (Or.inl ⟨rfl, hel2⟩), hec, rfl, hr, hm, ht⟩)

theorem outAt_trap_el3 (s : State) (ec : Int)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 29) :
    OutAt s (AArch64_SystemAccessTrap EL3 ec) :=
  fun u hr hm ht => Or.inr (Or.inl ⟨u, EL3, ec, Or.inr (Or.inr rfl), hec, rfl, hr, hm, ht⟩)

theorem outAt_fpsr_write (s : State) (v : BitVec 64) :
    OutAt s (writeReg Register.FPSR v) := by
  intro u hr hm ht
  refine Or.inr (Or.inr ⟨_, rfl, ?_, hm, ht⟩)
  change W03RegDelta s.regs (Register.FPSR.set v u.regs)
  rw [hr]; exact W03RegDelta.fpsr s.regs v

theorem outAt_timer_write (s : State) (k : Bank_BitVec_64) (hk : k ∈ w03TimerKeys)
    (v : BitVec 64) : OutAt s (writeReg (Regs.ref_BitVec_64 k) v) := by
  intro u hr hm ht
  refine Or.inr (Or.inr ⟨_, rfl, ?_, hm, ht⟩)
  change W03RegDelta s.regs ((Regs.ref_BitVec_64 k).set v u.regs)
  rw [hr]; exact W03RegDelta.timer s.regs k hk v

private theorem ref64_set_set (k : Bank_BitVec_64) (v1 v2 : BitVec 64) (r : Regs) :
    (Regs.ref_BitVec_64 k).set v2 ((Regs.ref_BitVec_64 k).set v1 r) =
      (Regs.ref_BitVec_64 k).set v2 r := by
  cases r; simp only [Regs.ref_BitVec_64]
  congr 1; funext j; by_cases h : j = k <;> simp [h]

theorem outAt_timer_two_writes (s : State) (k : Bank_BitVec_64) (hk : k ∈ w03TimerKeys)
    (f1 f2 : BitVec 64 → BitVec 64) :
    OutAt s (do
      let w0 ← readReg (Regs.ref_BitVec_64 k)
      writeReg (Regs.ref_BitVec_64 k) (f1 w0)
      let w1 ← readReg (Regs.ref_BitVec_64 k)
      writeReg (Regs.ref_BitVec_64 k) (f2 w1)) := by
  intro u hr hm ht
  refine Or.inr (Or.inr ⟨_, rfl, ?_, hm, ht⟩)
  change W03RegDelta s.regs ((Regs.ref_BitVec_64 k).set _ ((Regs.ref_BitVec_64 k).set _ u.regs))
  rw [ref64_set_set, hr]
  exact W03RegDelta.timer s.regs k hk _

theorem outAt_set_CNTHPS_CTL_EL2 (s : State) (v : BitVec 64) :
    OutAt s (__set_CNTHPS_CTL_EL2 v) :=
  outAt_timer_two_writes s .CNTHPS_CTL_EL2 (by decide) _ _

theorem outAt_set_CNTHP_CTL_EL2 (s : State) (v : BitVec 64) :
    OutAt s (__set_CNTHP_CTL_EL2 v) :=
  outAt_timer_two_writes s .CNTHP_CTL_EL2 (by decide) _ _

theorem outAt_set_CNTP_CTL_EL0 (s : State) (v : BitVec 64) :
    OutAt s (__set_CNTP_CTL_EL0 v) :=
  outAt_timer_two_writes s .CNTP_CTL_EL0 (by decide) _ _

theorem outAt_set_CNTHVS_CTL_EL2 (s : State) (v : BitVec 64) :
    OutAt s (__set_CNTHVS_CTL_EL2 v) :=
  outAt_timer_two_writes s .CNTHVS_CTL_EL2 (by decide) _ _

theorem outAt_set_CNTHV_CTL_EL2 (s : State) (v : BitVec 64) :
    OutAt s (__set_CNTHV_CTL_EL2 v) :=
  outAt_timer_two_writes s .CNTHV_CTL_EL2 (by decide) _ _

theorem outAt_set_CNTV_CTL_EL0 (s : State) (v : BitVec 64) :
    OutAt s (__set_CNTV_CTL_EL0 v) :=
  outAt_timer_two_writes s .CNTV_CTL_EL0 (by decide) _ _

private theorem pstate_set_get (p : ProcState) (r : Regs) :
    Register.PSTATE.get (Register.PSTATE.set p r) = p := rfl

private theorem pstate_set_set (p1 p2 : ProcState) (r : Regs) :
    Register.PSTATE.set p2 (Register.PSTATE.set p1 r) = Register.PSTATE.set p2 r := by
  cases r; rfl

theorem outAt_nzcv_writes (s : State) (n z c v : BitVec 1) :
    OutAt s (do
      let w2 ← readReg Register.PSTATE
      writeReg Register.PSTATE { w2 with N := n }
      let w3 ← readReg Register.PSTATE
      writeReg Register.PSTATE { w3 with Z := z }
      let w4 ← readReg Register.PSTATE
      writeReg Register.PSTATE { w4 with C := c }
      let w5 ← readReg Register.PSTATE
      writeReg Register.PSTATE { w5 with V := v }) := by
  intro u hr hm ht
  refine Or.inr (Or.inr ⟨_, rfl, ?_, hm, ht⟩)
  change W03RegDelta s.regs _
  dsimp only [pstate_set_get]
  simp only [pstate_set_set, hr]
  exact W03RegDelta.nzcv s.regs n z c v

theorem outAt_daif_writes (s : State) (d a i f : BitVec 1) :
    OutAt s (do
      let w1 ← readReg Register.PSTATE
      writeReg Register.PSTATE { w1 with D := d }
      let w2 ← readReg Register.PSTATE
      writeReg Register.PSTATE { w2 with A := a }
      let w3 ← readReg Register.PSTATE
      writeReg Register.PSTATE { w3 with I := i }
      let w4 ← readReg Register.PSTATE
      writeReg Register.PSTATE { w4 with F := f }) := by
  intro u hr hm ht
  refine Or.inr (Or.inr ⟨_, rfl, ?_, hm, ht⟩)
  change W03RegDelta s.regs _
  dsimp only [pstate_set_get]
  simp only [pstate_set_set, hr]
  exact W03RegDelta.daif s.regs d a i f

private theorem fpcr_set_set (v1 v2 : BitVec 64) (r : Regs) :
    Register.FPCR.set v2 (Register.FPCR.set v1 r) = Register.FPCR.set v2 r := by
  cases r; rfl

private def FpcrDeltaAt (s : State) (m : SailM Unit) : Prop :=
  ∀ u v0, u.regs = Register.FPCR.set v0 s.regs → u.mem = s.mem → u.tags = s.tags →
    ∃ u' v1, m u = .ok () u' ∧
      u'.regs = Register.FPCR.set v1 s.regs ∧ u'.mem = s.mem ∧ u'.tags = s.tags

private theorem fpcr_bind_write {s : State} (f : BitVec 64 → BitVec 64) {k : Unit → SailM Unit}
    (hk : FpcrDeltaAt s (k ())) :
    FpcrDeltaAt s (readReg Register.FPCR >>= fun w => writeReg Register.FPCR (f w) >>= k) := by
  intro u v0 hr hm ht
  have h1 : (readReg Register.FPCR >>= fun w => writeReg Register.FPCR (f w) >>= k) u =
      k () { u with regs := Register.FPCR.set (f (Register.FPCR.get u.regs)) u.regs } := rfl
  rw [h1]
  exact hk { u with regs := Register.FPCR.set (f (Register.FPCR.get u.regs)) u.regs }
    (f (Register.FPCR.get u.regs)) (by dsimp only; rw [hr, fpcr_set_set]) hm ht

private theorem fpcr_write_last {s : State} (f : BitVec 64 → BitVec 64) :
    FpcrDeltaAt s (readReg Register.FPCR >>= fun w => writeReg Register.FPCR (f w)) := by
  intro u v0 hr hm ht
  exact ⟨_, f (Register.FPCR.get u.regs), rfl, by dsimp only; rw [hr, fpcr_set_set], hm, ht⟩

private theorem fpcr_pure {s : State} : FpcrDeltaAt s (pure ()) :=
  fun u v0 hr hm ht => ⟨u, v0, rfl, hr, hm, ht⟩

private theorem fpcr_bind_impdef {s : State} {x : String} {k : Bool → SailM Unit}
    (hx : ∀ u, ∃ b, __IMPDEF_boolean x u = .ok b u)
    (hk : ∀ b, FpcrDeltaAt s (k b)) :
    FpcrDeltaAt s (__IMPDEF_boolean x >>= k) := by
  intro u v0 hr hm ht
  obtain ⟨b, hb⟩ := hx u
  have heq : (__IMPDEF_boolean x >>= k) u = k b u := by
    change EStateM.bind (__IMPDEF_boolean x) k u = k b u
    unfold EStateM.bind; rw [hb]
  rw [heq]
  exact hk b u v0 hr hm ht

private theorem fpcr_ite_jp {s : State} (c : Bool) (f : BitVec 64 → BitVec 64)
    {jp : Unit → SailM Unit} (hk : FpcrDeltaAt s (jp ())) :
    FpcrDeltaAt s
      (if c = true then
        (readReg Register.FPCR >>= fun w => writeReg Register.FPCR (f w)) >>= jp
       else jp ()) := by
  cases c
  · exact hk
  · intro u v0 hr hm ht
    have h1 : (if true = true then
        (readReg Register.FPCR >>= fun w => writeReg Register.FPCR (f w)) >>= jp else jp ()) u =
        jp () { u with regs := Register.FPCR.set (f (Register.FPCR.get u.regs)) u.regs } := rfl
    rw [h1]
    exact hk { u with regs := Register.FPCR.set (f (Register.FPCR.get u.regs)) u.regs }
      (f (Register.FPCR.get u.regs)) (by dsimp only; rw [hr, fpcr_set_set]) hm ht

private theorem impdef_eval (x : String) (u : State)
    (h : ∃ b, ImpDefBool x u = .ok b u) : ∃ b, __IMPDEF_boolean x u = .ok b u := h

local macro "fpcr_impdef_step" : tactic => `(tactic| (
  with_reducible apply fpcr_bind_impdef
  · intro u; exact impdef_eval _ u (by
      unfold ImpDefBool
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩)
  intro _
))

theorem outAt_set_FPCR (s : State) (v : BitVec 64) : OutAt s (__set_FPCR v) := by
  intro u hr hm ht
  have hsub : FpcrDeltaAt s (__set_FPCR v) := by
    unfold __set_FPCR
    with_reducible apply fpcr_bind_write
    with_reducible apply fpcr_bind_write
    with_reducible apply fpcr_bind_write
    with_reducible apply fpcr_bind_write
    fpcr_impdef_step; apply fpcr_ite_jp
    fpcr_impdef_step; apply fpcr_ite_jp
    fpcr_impdef_step; apply fpcr_ite_jp
    fpcr_impdef_step; apply fpcr_ite_jp
    fpcr_impdef_step; apply fpcr_ite_jp
    fpcr_impdef_step; apply fpcr_ite_jp
    fpcr_impdef_step; apply fpcr_ite_jp
    with_reducible apply fpcr_bind_impdef
    · intro u; exact impdef_eval _ u (by
        unfold ImpDefBool
        simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl⟩)
    · intro b
      cases b
      · exact fpcr_pure
      · exact fpcr_write_last _
  have hr0 : u.regs = Register.FPCR.set (Register.FPCR.get s.regs) s.regs := by
    rw [hr]; cases s.regs; rfl
  obtain ⟨u', v1, hrun, hr', hm', ht'⟩ := hsub u _ hr0 hm ht
  refine Or.inr (Or.inr ⟨u', hrun, ?_, hm', ht'⟩)
  rw [hr']; exact W03RegDelta.fpcr s.regs v1

end IsaWitness.ModelIface.Step.S3SysRegW
