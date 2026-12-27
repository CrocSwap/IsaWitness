/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

namespace IsaWitness.ModelIface.Step.SysReg
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]

/-- Terminal-mode `G` for system-register handlers and dispatch segments (D1011/D1022). -/
abbrev GT (W : Footprint) (sX : State) (E : State → Prop) {α : Type} (m : SailM α) : Prop :=
  G (ExecInvW W sX) (ExecW sX) (ExecW sX) E m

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

/-! ## `Ps` combinators & pure helpers -/

theorem ps_pure {W : Footprint} {sX : State} {α : Type} (a : α) : Ps W sX (pure a : SailM α) :=
  fun _ _ => ⟨a, _, rfl, rfl, rfl, rfl⟩

theorem ps_bind {W : Footprint} {sX : State} {α β : Type} {a : SailM α} {k : α → SailM β}
    (ha : Ps W sX a) (hk : ∀ v, Ps W sX (k v)) : Ps W sX (a >>= k) := by
  intro s hs
  obtain ⟨v, t, h1, hr1, hm1, ht1⟩ := ha s hs
  have htI : ExecInvW W sX t := sI_same s t hr1 hm1 ht1 hs
  obtain ⟨w, u, h2, hr2, hm2, ht2⟩ := hk v t htI
  refine ⟨w, u, ?_, hr2.trans hr1, hm2.trans hm1, ht2.trans ht1⟩
  change EStateM.bind a k s = _
  unfold EStateM.bind; rw [h1]; exact h2

theorem ps_ite {W : Footprint} {sX : State} {α : Type} (c : Prop) [Decidable c]
    {a b : SailM α} (ht : c → Ps W sX a) (hf : ¬ c → Ps W sX b) :
    Ps W sX (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact hf h

theorem ps_bind_assoc {W : Footprint} {sX : State} {α β γ : Type}
    {a : SailM α} {b : α → SailM β} {k : β → SailM γ}
    (h : Ps W sX (a >>= fun x => b x >>= k)) : Ps W sX ((a >>= b) >>= k) := by
  intro s hs
  have eq : ((a >>= b) >>= k) s = (a >>= fun x => b x >>= k) s := by
    change EStateM.bind (EStateM.bind a b) k s = EStateM.bind a (fun x => EStateM.bind (b x) k) s
    unfold EStateM.bind; cases a s <;> rfl
  rw [eq]; exact h s hs

theorem ps_bind_pure {W : Footprint} {sX : State} {α β : Type}
    {a : α} {k : α → SailM β} (h : Ps W sX (k a)) : Ps W sX (pure a >>= k) := h

theorem ps_bind_ite {W : Footprint} {sX : State} {α β : Type}
    (c : Prop) [Decidable c] {a b : SailM α} {k : α → SailM β}
    (ha : c → Ps W sX (a >>= k)) (hb : ¬ c → Ps W sX (b >>= k)) :
    Ps W sX ((if c then a else b) >>= k) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem ps_assert {W : Footprint} {sX : State} (p : Bool) (msg : String) (hp : p = true) :
    Ps W sX (ArmFull.assert p msg) := by
  subst hp
  exact fun s _ => ⟨(), s, rfl, rfl, rfl, rfl⟩

theorem ps_read_gpr {W : Footprint} {sX : State} (n : Nat) : Ps W sX (read_gpr n) := by
  unfold read_gpr
  split <;> first | exact ps_readReg _ | exact ps_pure _

theorem ps_xRead64 {W : Footprint} {sX : State} (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    Ps W sX (X_read t 64) := by
  unfold X_read get_R
  have h1 : ((t ≥b 0) && (t ≤b 31)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ht
  have h2 : (((64 : Nat) == 32) || ((64 : Nat) == 64)) = true := by decide
  refine ps_bind (ps_assert _ _ h1) fun _ => ps_bind (ps_assert _ _ h2) fun _ =>
    ps_ite _ (fun _ => ps_bind (ps_read_gpr _) fun _ => ps_pure _) (fun _ => ps_pure _)

/-- Pure-read `SailM Bool` whose `true` result guarantees `SimdAccess.el2At sX.regs = true`. -/
def PsEL2 (W : Footprint) (sX : State) (m : SailM Bool) : Prop :=
  ∀ s, ExecInvW W sX s → ∃ v t, m s = .ok v t ∧
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧
    (v = true → SimdAccess.el2At sX.regs = true)

theorem psEL2_el2Enabled {W : Footprint} {sX : State} : PsEL2 W sX (EL2Enabled ()) := fun s hs => by
  obtain ⟨v, t, h1, hr, hm, ht⟩ := ps_el2Enabled s hs
  have hrun := IsaWitness.Std.Mem.el2_run s.regs hs.1.1.1.1.user.noAArch32Above
    hs.1.1.1.1.user.aa64el0 s rfl
  have h2 := hrun.symm.trans h1
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj h2
  exact ⟨_, _, hrun, hr, hm, ht, fun h => by rw [← el2At_of_execInvW hs]; exact h⟩

theorem psEL2_pure_false {W : Footprint} {sX : State} : PsEL2 W sX (pure false) :=
  fun s _ => ⟨false, s, rfl, rfl, rfl, rfl, fun h => by cases h⟩

theorem psEL2_pure_of {W : Footprint} {sX : State} {b : Bool}
    (hb : b = true → SimdAccess.el2At sX.regs = true) : PsEL2 W sX (pure b) :=
  fun s _ => ⟨b, s, rfl, rfl, rfl, rfl, hb⟩

theorem psEL2_of_el2 {W : Footprint} {sX : State} {m : SailM Bool}
    (h : Ps W sX m) (he2 : SimdAccess.el2At sX.regs = true) : PsEL2 W sX m :=
  fun s hI => let ⟨b, s', h1, h2, h3, h4⟩ := h s hI; ⟨b, s', h1, h2, h3, h4, fun _ => he2⟩

theorem psEL2_bind_ps {W : Footprint} {sX : State} {α : Type} {a : SailM α} {k : α → SailM Bool}
    (ha : Ps W sX a) (hk : ∀ v, PsEL2 W sX (k v)) : PsEL2 W sX (a >>= k) := by
  intro s hs
  obtain ⟨v, t, h1, hr1, hm1, ht1⟩ := ha s hs
  obtain ⟨w, u, h2, hr2, hm2, ht2, hel2⟩ := hk v t (sI_same s t hr1 hm1 ht1 hs)
  refine ⟨w, u, ?_, hr2.trans hr1, hm2.trans hm1, ht2.trans ht1, hel2⟩
  change EStateM.bind a k s = _; unfold EStateM.bind; rw [h1]; exact h2

theorem psEL2_bind_el2 {W : Footprint} {sX : State} {a : SailM Bool} {k : Bool → SailM Bool}
    (ha : PsEL2 W sX a)
    (hk : ∀ b, (b = true → SimdAccess.el2At sX.regs = true) → PsEL2 W sX (k b)) :
    PsEL2 W sX (a >>= k) := by
  intro s hs
  obtain ⟨v, t, h1, hr1, hm1, ht1, hv⟩ := ha s hs
  obtain ⟨w, u, h2, hr2, hm2, ht2, hel2⟩ := hk v hv t (sI_same s t hr1 hm1 ht1 hs)
  refine ⟨w, u, ?_, hr2.trans hr1, hm2.trans hm1, ht2.trans ht1, hel2⟩
  change EStateM.bind a k s = _; unfold EStateM.bind; rw [h1]; exact h2

theorem psEL2_ite {W : Footprint} {sX : State} (c : Prop) [Decidable c]
    {a b : SailM Bool} (ha : c → PsEL2 W sX a) (hb : ¬ c → PsEL2 W sX b) :
    PsEL2 W sX (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem psEL2_bind_assoc {W : Footprint} {sX : State} {α β : Type}
    {a : SailM α} {b : α → SailM β} {k : β → SailM Bool}
    (h : PsEL2 W sX (a >>= fun x => b x >>= k)) : PsEL2 W sX ((a >>= b) >>= k) := by
  intro s hs
  have eq : ((a >>= b) >>= k) s = (a >>= fun x => b x >>= k) s := by
    change EStateM.bind (EStateM.bind a b) k s = EStateM.bind a (fun x => EStateM.bind (b x) k) s
    unfold EStateM.bind; cases a s <;> rfl
  rw [eq]; exact h s hs

theorem psEL2_bind_pure {W : Footprint} {sX : State} {α : Type}
    {a : α} {k : α → SailM Bool} (h : PsEL2 W sX (k a)) : PsEL2 W sX (pure a >>= k) := h

theorem psEL2_bind_ite {W : Footprint} {sX : State} {α : Type}
    (c : Prop) [Decidable c] {a b : SailM α} {k : α → SailM Bool}
    (ha : c → PsEL2 W sX (a >>= k)) (hb : ¬ c → PsEL2 W sX (b >>= k)) :
    PsEL2 W sX ((if c then a else b) >>= k) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem g_bind_psEL2 {W : Footprint} {sX : State} {E : State → Prop} {β : Type}
    {a : SailM Bool} {k : Bool → SailM β}
    (ha : PsEL2 W sX a)
    (hk : ∀ b, (b = true → SimdAccess.el2At sX.regs = true) → GT W sX E (k b)) :
    GT W sX E (a >>= k) := by
  intro s hs
  obtain ⟨v, t, h1, hr1, hm1, ht1, hv⟩ := ha s hs
  change StepOK (ExecW sX) (ExecW sX) E (EStateM.bind a k s)
  unfold EStateM.bind; rw [h1]
  exact hk v hv t (sI_same s t hr1 hm1 ht1 hs)

theorem ps_chooseAt {W : Footprint} {sX : State} (q : Sail.Primitive) (l : ChoiceLabel) :
    Ps W sX (PreSail.chooseAt q l : SailM q.reflect) :=
  fun s _ => ⟨_, s, rfl, rfl, rfl, rfl⟩

theorem ps_pick {W : Footprint} {sX : State} {α : Type} (l : ChoiceLabel) (a : α)
    (xs : List α) : Ps W sX (internal_pick_at l (a :: xs) : SailM α) :=
  fun s _ => ⟨_, s, rfl, rfl, rfl, rfl⟩

theorem ps_undef_int {W : Footprint} {sX : State} (l : ChoiceLabel) :
    Ps W sX (ArmFull.undefined_int_at l ()) :=
  fun s _ => ⟨_, s, rfl, rfl, rfl, rfl⟩

theorem ps_undef_bool {W : Footprint} {sX : State} (l : ChoiceLabel) :
    Ps W sX (ArmFull.undefined_bool_at l ()) :=
  fun s _ => ⟨_, s, rfl, rfl, rfl, rfl⟩

theorem ps_undef_bv {W : Footprint} {sX : State} (l : ChoiceLabel) (n : Nat) :
    Ps W sX (ArmFull.undefined_bitvector_at l n) :=
  fun s _ => ⟨_, s, rfl, rfl, rfl, rfl⟩

theorem ps_range {W : Footprint} {sX : State} (l : ChoiceLabel) (lo hi : Int) (h : lo ≤ hi) :
    Ps W sX (ArmFull.undefined_range_at l lo hi : SailM Int) := by
  unfold ArmFull.undefined_range_at PreSail.undefined_range_at
  simp only [h, ↓reduceIte]
  exact ps_bind (ps_chooseAt _ _) fun _ => ps_pure _

theorem ps_edscr_read {W : Footprint} {sX : State} : Ps W sX (EDSCR_read ()) := by
  unfold EDSCR_read
  exact ps_bind (ps_readReg _) fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _

theorem ps_halted {W : Footprint} {sX : State} : Ps W sX (Halted ()) :=
  ps_of_same fun s => ⟨_, _, Exception.halted_run s, rfl, rfl, rfl⟩

theorem ps_physicalCountInt {W : Footprint} {sX : State} : Ps W sX (PhysicalCountInt ()) := by
  unfold PhysicalCountInt
  exact ps_bind (ps_readReg _) fun _ => ps_pure _

theorem ps_highestEL {W : Footprint} {sX : State} : Ps W sX (HighestEL ()) := by
  unfold HighestEL
  exact ps_bind (ps_haveEL EL3) fun _ => ps_ite _ (fun _ => ps_pure _) fun _ =>
    ps_bind (ps_haveEL EL2) fun _ => ps_pure _

theorem ps_isHighestEL {W : Footprint} {sX : State} (el : BitVec 2) :
    Ps W sX (IsHighestEL el) := by
  unfold IsHighestEL
  exact ps_bind ps_highestEL fun _ => ps_pure _

theorem ps_isG1ActivityMonitorImplemented {W : Footprint} {sX : State} (i : Int)
    (hi : 0 ≤ i ∧ i < 16) : Ps W sX (IsG1ActivityMonitorImplemented i) := by
  unfold IsG1ActivityMonitorImplemented
  have h1 : ((0 ≤b i) && (i <b 16)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hi
  exact ps_bind (ps_assert _ _ h1) fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _

theorem ps_impdef_el3_sdd {W : Footprint} {sX : State} :
    Ps W sX (__IMPDEF_boolean "EL3 trap priority when SDD == '1'") := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]
  first | exact ps_readReg _ | exact ps_pure _

private theorem ps_impdef_bool_of (x : String)
    (h : ∀ {W : Footprint} {sX : State}, Ps W sX (ImpDefBool x))
    {W : Footprint} {sX : State} : Ps W sX (__IMPDEF_boolean x) := h

theorem ps_fpcrRead {W : Footprint} {sX : State} (v : BitVec 64) :
    Ps W sX (__ArmCertFpcrRead v) :=
  fun _ _ => ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem ps_get_FPCR {W : Footprint} {sX : State} (v : BitVec 64) :
    Ps W sX (__get_FPCR v) := by
  have hImp : ∀ s : String,
      (s = "IMPLEMENTED_trapping of Invalid Operation floating-point exceptions" ∨
       s = "IMPLEMENTED_trapping of Divide by Zero floating-point exceptions" ∨
       s = "IMPLEMENTED_trapping of Overflow floating-point exceptions" ∨
       s = "IMPLEMENTED_trapping of Underflow floating-point exceptions" ∨
       s = "IMPLEMENTED_trapping of Inexact floating-point exceptions" ∨
       s = "IMPLEMENTED_trapping of Input Denormal floating-point exceptions") →
      Ps W sX (__IMPDEF_boolean s) := by
    intro s hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold __IMPDEF_boolean ImpDefBool;
       simp only [beq_iff_eq, String.reduceEq, ↓reduceIte];
       first | exact ps_readReg _ | exact ps_pure _)
  unfold __get_FPCR
  repeat (first
    | exact ps_pure _
    | exact ps_isFeatureImplemented _
    | (refine ps_bind (hImp _ (by decide)) fun _ => ?_)
    | (refine ps_bind (ps_isFeatureImplemented _) fun _ => ?_)
    | (refine ps_ite _ (fun _ => ?_) (fun _ => ?_))
    | dsimp only)

private theorem ps_bind_run {W : Footprint} {sX : State} {α β : Type} {a : SailM α}
    {k : α → SailM β} (f : Regs → α) (P : α → Prop) (hrun : ∀ s, a s = .ok (f s.regs) s)
    (hP : ∀ s, ExecInvW W sX s → P (f s.regs)) (hk : ∀ v, P v → Ps W sX (k v)) :
    Ps W sX (a >>= k) := fun s hs => by
  have h : (a >>= k) s = k (f s.regs) s := by simp only [bind, EStateM.bind, hrun]
  rw [h]; exact hk _ (hP s hs) s hs

private theorem getNumEventCounters_run (s : State) :
    GetNumEventCounters () s = .ok (Register.NUM_PMU_COUNTERS.get s.regs) s := by
  unfold GetNumEventCounters __IMPDEF_integer ImpDefInt
  simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]
  rfl

private theorem ps_map {W : Footprint} {sX : State} {α β : Type} (f : α → β) {a : SailM α}
    (ha : Ps W sX a) : Ps W sX (f <$> a) := fun s hs => by
  obtain ⟨v, t, h1, hr, hm, ht⟩ := ha s hs
  refine ⟨f v, t, ?_, hr, hm, ht⟩
  change EStateM.map f a s = _; unfold EStateM.map; rw [h1]

theorem ps_constrainUnpredictableInteger {W : Footprint} {sX : State}
    (low high : Int) (which : Unpredictable) (h : low ≤ high) :
    Ps W sX (ConstrainUnpredictableInteger low high which) := by
  unfold ConstrainUnpredictableInteger undefined_Constraint
  repeat (first
    | with_reducible exact ps_pure _
    | with_reducible exact ps_occLabel _
    | with_reducible exact ps_undef_bool _
    | with_reducible exact ps_chooseAt _ _
    | with_reducible exact ps_pick _ _ _
    | with_reducible exact ps_range _ _ _ h
    | ((with_reducible refine ps_range _ _ _ ?_); (focus (omega; done)))
    | (with_reducible refine ps_assert _ _ (by simp only [decide_eq_true_eq]; exact h))
    | (with_reducible refine ps_map _ ?_)
    | (with_reducible refine ps_bind ?_ fun _ => ?_)
    | (with_reducible refine ps_ite _ (fun _ => ?_) (fun _ => ?_))
    | dsimp only)

theorem ps_getNumEventCountersAccessible {W : Footprint} {sX : State} :
    Ps W sX (AArch64_GetNumEventCountersAccessible ()) := by
  unfold AArch64_GetNumEventCountersAccessible undefined_int_at HaveFeatHPMN0
  refine ps_bind (ps_bind (ps_occLabel _) fun _ => ps_chooseAt _ _) fun _ => ?_
  refine ps_bind_run (fun r => Register.NUM_PMU_COUNTERS.get r) (fun v => 0 ≤ v)
    getNumEventCounters_run (fun s hs => hs.1.1.1.1.user.pmuCounters.1) fun total ht => ?_
  repeat (first
    | with_reducible exact ps_pure _
    | with_reducible exact ps_readReg _
    | with_reducible exact ps_el2Enabled
    | with_reducible exact ps_isFeatureImplemented _
    | with_reducible exact ps_haveEL _
    | with_reducible exact ps_constrainUnpredictableInteger _ _ _ ht
    | (with_reducible refine ps_bind ?_ fun _ => ?_)
    | (with_reducible refine ps_ite _ (fun _ => ?_) (fun _ => ?_))
    | dsimp only)

theorem ps_unknown_bits {W : Footprint} {sX : State} (n : Nat) :
    Ps W sX (__UNKNOWN_bits n) := by
  unfold __UNKNOWN_bits
  intro s _
  dsimp only [Functor.map, EStateM.map, bind, EStateM.bind, pure, EStateM.pure,
    ArmFull.occLabel, ArmFull.undefined_bitvector_at, PreSail.undefined_bitvector_at,
    PreSail.chooseAt]
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem ps_get_selected_SPMACCESSR_EL1_field {W : Footprint} {sX : State} :
    Ps W sX (__get_selected_SPMACCESSR_EL1_field ()) := by
  unfold __get_selected_SPMACCESSR_EL1_field
  exact ps_bind (ps_readReg _) fun _ => ps_bind (ps_readReg _) fun _ => ps_pure _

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
  change StepOK (ExecW sX) (ExecW sX) E (EStateM.bind (IsHighestEL EL0) k s)
  unfold EStateM.bind; rw [hrun]; exact hk s hs

/-! ## `GT` leaf & control combinators -/

theorem execW_of_execInvW {W : Footprint} {sX s : State} (h : ExecInvW W sX s) :
    ExecW sX s := h.1.1

theorem g_pure_gt {W : Footprint} {sX : State} {E : State → Prop} {α : Type} (a : α) :
    GT W sX E (pure a : SailM α) :=
  g_pure a fun _ => execW_of_execInvW

theorem g_throw_undef {W : Footprint} {sX : State} {E : State → Prop} {α : Type} :
    GT W sX E (sailThrow (exception.Error_Undefined ()) : SailM α) := by
  intro s hs
  refine ⟨by decide, ?_⟩
  simp only [IsExceptionTaken, ↓reduceIte]
  exact execW_of_execInvW hs

theorem g_throw_unpred {W : Footprint} {sX : State} {E : State → Prop} {α : Type} :
    GT W sX E (sailThrow (exception.Error_Unpredictable ()) : SailM α) := by
  intro s hs
  refine ⟨by decide, ?_⟩
  simp only [IsExceptionTaken, ↓reduceIte]
  exact execW_of_execInvW hs

theorem g_bind_ps {W : Footprint} {sX : State} {E : State → Prop} {α β : Type}
    {a : SailM α} {k : α → SailM β} (ha : Ps W sX a) (hk : ∀ v, GT W sX E (k v)) :
    GT W sX E (a >>= k) :=
  g_bind (g_of_ps ha) hk

theorem g_bind_assoc {Pre Is Iw E : State → Prop} {α β γ : Type}
    {a : SailM α} {b : α → SailM β} {k : β → SailM γ}
    (h : G Pre Is Iw E (a >>= fun x => b x >>= k)) :
    G Pre Is Iw E ((a >>= b) >>= k) := by
  intro s hs
  have eq : ((a >>= b) >>= k) s = (a >>= fun x => b x >>= k) s := by
    change EStateM.bind (EStateM.bind a b) k s = EStateM.bind a (fun x => EStateM.bind (b x) k) s
    unfold EStateM.bind
    cases a s <;> rfl
  rw [eq]; exact h s hs

theorem g_bind_pure {Pre Is Iw E : State → Prop} {α β : Type}
    {a : α} {k : α → SailM β} (h : G Pre Is Iw E (k a)) :
    G Pre Is Iw E (pure a >>= k) := h

theorem g_bind_ite {Pre Is Iw E : State → Prop} {α β : Type}
    (c : Prop) [Decidable c] {a b : SailM α} {k : α → SailM β}
    (ha : c → G Pre Is Iw E (a >>= k)) (hb : ¬ c → G Pre Is Iw E (b >>= k)) :
    G Pre Is Iw E ((if c then a else b) >>= k) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem g_bind_ite_pos {Pre Is Iw E : State → Prop} {α β : Type}
    {c : Prop} [Decidable c] (hc : c) {a b : SailM α} {k : α → SailM β}
    (ha : G Pre Is Iw E (a >>= k)) :
    G Pre Is Iw E ((if c then a else b) >>= k) := by
  simp only [hc, ↓reduceIte]; exact ha

theorem g_bind_ite_neg {Pre Is Iw E : State → Prop} {α β : Type}
    {c : Prop} [Decidable c] (hc : ¬ c) {a b : SailM α} {k : α → SailM β}
    (hb : G Pre Is Iw E (b >>= k)) :
    G Pre Is Iw E ((if c then a else b) >>= k) := by
  simp only [hc, ↓reduceIte]; exact hb

theorem g_bind_halted {W : Footprint} {sX : State} {E : State → Prop} {β : Type}
    (k : Bool → SailM β) (hk : GT W sX E (k false)) :
    GT W sX E (Halted () >>= k) := by
  intro s hs
  have hh : Halted () s = .ok false s := by
    rw [IsaWitness.Std.halted_run s, IsaWitness.Std.UserView.haltedAt_of_off hs.1.1.1.1.off]
  change StepOK (ExecW sX) (ExecW sX) E (EStateM.bind (Halted ()) k s)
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
  exact execW_of_execInvW hs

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
  exact execW_of_execInvW (sI_same s s' hr hm ht hs)

end IsaWitness.ModelIface.Step.SysReg
