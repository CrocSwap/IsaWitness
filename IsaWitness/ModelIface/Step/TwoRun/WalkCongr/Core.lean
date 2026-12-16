/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Oracle
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Pair
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Shims

/-!
# Walk Congruence (b) W1 — Core Single-Run Register Congruence & `WalkRegsEq`

Single-run register congruence for `AArch64_TranslateAddress` through the `Walk` modules:
* `WalkRegsEq r1 r2`: finite, explicit register agreement on the exact bank registers and
  non-bank fields read by the EL0 walk (`walkBank64`, `walkBank128`, `walkBank32`, `walkBank2`,
  `walkBankInt`, `walkBankBool`, `walkBankVecBool32`, `walkBankOptIrq`, `walkBankSignal`,
  `publicPstate`, `FeatureImpl`, `VariantImplemented`). Every register in `WalkRegsEq` is
  disjoint from `userContentOf` fields (`walkRegsEq_userContentOf`).
* `SameNonReg s1 s2`: `WalkRegsEq s1.regs s2.regs ∧ { s1 with regs := s2.regs } = s2` (identical
  `mem`, `events`, `choiceState`, `choiceOcc`, `sailOutput`, `cycleCount`).
* `WalkCongrOn scope m` / `WalkCongr m` / `WalkCongrE m`: single-run register congruence
  combinators for `SailM` and `SailME`, plus trivial `rfl` congruence lemmas for memory, events,
  and oracle primitives, and the `walk_congr_step` tactic.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

/-! ## Explicit finite register membership predicates for `WalkRegsEq` -/

def inWalkBank64 : Bank_BitVec_64 → Bool
  | .HCR_EL2 | .SCR_EL3 | .TCR_EL1 | .TCR_EL2 | .TCR2_EL1 | .TCR2_EL2
  | .SCTLR_EL1 | .SCTLR_EL2 | .SCTLR2_EL1 | .SCTLR2_EL2
  | .MAIR_EL1 | .MAIR_EL2 | .PIR_EL1 | .PIRE0_EL1 | .PIR_EL2 | .PIRE0_EL2
  | .ID_AA64MMFR0_EL1 | .ID_AA64MMFR1_EL1 | .ID_AA64MMFR2_EL1 | .ID_AA64MMFR3_EL1
  | .TTBR0_NS | .TTBR1_NS | .TTBR0_S | .TTBR1_S
  | .HCRX_EL2 | .MAIR2_EL1 | .MAIR2_EL2
  | .TCR_EL3 | .SCTLR_EL3 | .MAIR_EL3 | .TTBR0_EL3 | .HTTBR | .VTCR_EL2 | .VTTBR
  | .MDSCR_EL1 | .MDCCSR_EL0
  | .MPAM0_EL1 | ._MPAM1_EL1 | .MPAM2_EL2 | ._MPAM3_EL3 | .MPAMHCR_EL2 | .MPAMIDR_EL1
  | .MPAMSM_EL1 | .MPAMVPM0_EL2 | .MPAMVPM1_EL2 | .MPAMVPM2_EL2 | .MPAMVPM3_EL2
  | .MPAMVPM4_EL2 | .MPAMVPM5_EL2 | .MPAMVPM6_EL2 | .MPAMVPM7_EL2
  | .MPAMVPMV_EL2
  | .MECID_P0_EL2 | .MECID_P1_EL2 | .VMECID_P_EL2
  | .MECID_A0_EL2 | .MECID_A1_EL2 | .VMECID_A_EL2 | .MECID_RL_A_EL3
  | .MAIR2_EL3 | .PIR_EL3 | .SCTLR2_EL3
  | .POR_EL0 | .POR_EL1 | .POR_EL2 | .POR_EL3
  | .OSLSR_EL1 | .OSDLR_EL1 | .MDCR_EL2 | .MDCR_EL3
  | ._SDER32_EL3 | .SDER32_EL2 | .DBGPRCR_EL1 => true
  | _ => false

def inWalkBank128 : Bank_BitVec_128 → Bool
  | ._TTBR0_EL1 | ._TTBR1_EL1 | ._TTBR0_EL2 | .TTBR1_EL2 | ._VTTBR_EL2 => true
  | _ => false

def inWalkBank32 : Bank_BitVec_32 → Bool
  | .NSACR | ._HCR | .SCR | ._EDSCR | ._DBGPRCR | ._DBGOSDLR | .GICC_CTLR => true
  | _ => false

def inWalkBank2 : Bank_BitVec_2 → Bool
  | .__impdef_TG0 | .__impdef_TG1 => true
  | _ => false

def inWalkBankInt : Bank_Int → Bool
  | .__supported_pa_size | .__block_bbm_implemented | .SEE => true
  | _ => false

def inWalkBankBool : Bank_Bool → Bool
  | .__tlb_enabled | .InGuardedPage | .SPESampleInFlight | .__apply_effective_shareability => true
  | _ => false

def inWalkBankVecBool32 : Bank_Vector_Bool_32 → Bool
  | .SPESampleCounterPending | .SPESampleCounterValid => true
  | _ => false

def inWalkBankOptIrq : Bank_Option_InterruptID → Bool
  | .__GIC_Active | .__GIC_Pending => true

def inWalkBankSignal : Bank_Signal → Bool
  | .DBGEN | .SPIDEN | .RLPIDEN | .RTPIDEN => true
  | _ => false

/-- Finite register-agreement relation for `AArch64_TranslateAddress` single-run congruence. -/
structure WalkRegsEq (r1 r2 : Regs) : Prop where
  pstate : publicPstate r1.PSTATE = publicPstate r2.PSTATE
  feat : r1.FeatureImpl = r2.FeatureImpl
  variant : r1.VariantImplemented = r2.VariantImplemented
  tstate : r1.TSTATE = r2.TSTATE
  b64 : ∀ reg, inWalkBank64 reg = true → r1.bank_BitVec_64 reg = r2.bank_BitVec_64 reg
  b128 : ∀ reg, inWalkBank128 reg = true → r1.bank_BitVec_128 reg = r2.bank_BitVec_128 reg
  b32 : ∀ reg, inWalkBank32 reg = true → r1.bank_BitVec_32 reg = r2.bank_BitVec_32 reg
  b2 : ∀ reg, inWalkBank2 reg = true → r1.bank_BitVec_2 reg = r2.bank_BitVec_2 reg
  bInt : ∀ reg, inWalkBankInt reg = true → r1.bank_Int reg = r2.bank_Int reg
  bBool : ∀ reg, inWalkBankBool reg = true → r1.bank_Bool reg = r2.bank_Bool reg
  bVecBool32 : ∀ reg, inWalkBankVecBool32 reg = true →
    r1.bank_Vector_Bool_32 reg = r2.bank_Vector_Bool_32 reg
  bOptIrq : ∀ reg, inWalkBankOptIrq reg = true →
    r1.bank_Option_InterruptID reg = r2.bank_Option_InterruptID reg
  bSignal : ∀ reg, inWalkBankSignal reg = true → r1.bank_Signal reg = r2.bank_Signal reg

theorem walkRegsEq_refl (r : Regs) : WalkRegsEq r r :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem walkRegsEq_symm {r1 r2 : Regs} (h : WalkRegsEq r1 r2) : WalkRegsEq r2 r1 :=
  ⟨h.pstate.symm, h.feat.symm, h.variant.symm, h.tstate.symm,
    fun r hr => (h.b64 r hr).symm, fun r hr => (h.b128 r hr).symm,
    fun r hr => (h.b32 r hr).symm, fun r hr => (h.b2 r hr).symm,
    fun r hr => (h.bInt r hr).symm, fun r hr => (h.bBool r hr).symm,
    fun r hr => (h.bVecBool32 r hr).symm, fun r hr => (h.bOptIrq r hr).symm,
    fun r hr => (h.bSignal r hr).symm⟩

theorem walkRegsEq_trans {r1 r2 r3 : Regs} (h12 : WalkRegsEq r1 r2) (h23 : WalkRegsEq r2 r3) :
    WalkRegsEq r1 r3 :=
  ⟨h12.pstate.trans h23.pstate, h12.feat.trans h23.feat, h12.variant.trans h23.variant,
    h12.tstate.trans h23.tstate,
    fun r hr => (h12.b64 r hr).trans (h23.b64 r hr),
    fun r hr => (h12.b128 r hr).trans (h23.b128 r hr),
    fun r hr => (h12.b32 r hr).trans (h23.b32 r hr),
    fun r hr => (h12.b2 r hr).trans (h23.b2 r hr),
    fun r hr => (h12.bInt r hr).trans (h23.bInt r hr),
    fun r hr => (h12.bBool r hr).trans (h23.bBool r hr),
    fun r hr => (h12.bVecBool32 r hr).trans (h23.bVecBool32 r hr),
    fun r hr => (h12.bOptIrq r hr).trans (h23.bOptIrq r hr),
    fun r hr => (h12.bSignal r hr).trans (h23.bSignal r hr)⟩

private theorem walkBank64_no_user (reg : Bank_BitVec_64) (h : inWalkBank64 reg = true) :
    reg ≠ .TPIDR_EL0 ∧ reg ≠ .TPIDR2_EL0 ∧ reg ≠ .SPSR_EL1 ∧ reg ≠ .SPSR_EL2 := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> (subst e; cases h)

/-- Bridge to `UserContentRegsEq`: if `WalkRegsEq r1 r2`, then `r2` also agrees on `WalkRegsEq`
with `userContentOf r1 r2` (which has `UserContentRegsEq r1 (userContentOf r1 r2)` by `rfl`). -/
theorem walkRegsEq_userContentOf {r1 r2 : Regs} (h : WalkRegsEq r1 r2) :
    WalkRegsEq r2 (userContentOf r1 r2) := by
  refine ⟨?_, h.feat.symm, h.variant.symm, h.tstate.symm, ?_,
    fun r hr => (h.b128 r hr).symm, fun r hr => (h.b32 r hr).symm,
    fun r hr => (h.b2 r hr).symm, fun r hr => (h.bInt r hr).symm,
    fun r hr => (h.bBool r hr).symm, fun r hr => (h.bVecBool32 r hr).symm,
    fun r hr => (h.bOptIrq r hr).symm, fun r hr => (h.bSignal r hr).symm⟩
  · simp only [userContentOf, publicPstate]
    exact h.pstate.symm
  · intro reg hreg
    obtain ⟨h1, h2, h3, h4⟩ := walkBank64_no_user reg hreg
    simpa only [userContentOf, Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1,
      Register.SPSR_EL2, Regs.ref_BitVec_64, RegMap.set, h1, h2, h3, h4,
      Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, ite_false, dite_false] using
      (h.b64 reg hreg).symm

/-! ## Single-run register congruence relation & combinators -/

/-- Two states have identical non-register state (`mem`, `events`, `choiceState`, `choiceOcc`,
`sailOutput`, `cycleCount`) and registers related by `WalkRegsEq`. -/
def SameNonReg (s1 s2 : State) : Prop :=
  WalkRegsEq s1.regs s2.regs ∧ { s1 with regs := s2.regs } = s2

/-- Single-run register congruence of `m` under state invariant `scope`.
Wrapped as a `structure` (not a bare Pi-type) so `intro` in `walk_congr_step` never unfolds it. -/
structure WalkCongrOn (scope : State → Prop) {α : Type} (m : SailM α) : Prop where
  run : ∀ (s1 s2 t1 : State) (a : α),
    scope s1 → SameNonReg s1 s2 → m s1 = .ok a t1 →
    ∃ t2, m s2 = .ok a t2 ∧ SameNonReg t1 t2

/-- Unscoped single-run register congruence. -/
def WalkCongr {α : Type} (m : SailM α) : Prop :=
  WalkCongrOn (fun _ => True) m

/-- Early-return (`SailME`) single-run register congruence. -/
def WalkCongrE {ε α : Type} (m : SailME ε α) : Prop :=
  WalkCongr (ExceptT.run m)

/-- Scoped early-return (`SailME`) single-run register congruence. -/
def ScopedCongrE (scope : State → Prop) {ε α : Type} (m : SailME ε α) : Prop :=
  WalkCongrOn scope (ExceptT.run m)

theorem congrToScoped {scope : State → Prop} {α : Type} {m : SailM α}
    (h : WalkCongr m) : WalkCongrOn scope m :=
  ⟨fun s1 s2 t1 a _ hs hr => h.run s1 s2 t1 a trivial hs hr⟩

theorem congrPure {α : Type} (a : α) : WalkCongr (pure a : SailM α) := by
  refine ⟨fun s1 s2 t1 v _ hs hr => ?_⟩
  cases hr
  exact ⟨s2, rfl, hs⟩

theorem congrThrow {α : Type} (e : Sail.Error exception) : WalkCongr (throw e : SailM α) := by
  refine ⟨fun _ _ _ _ _ _ hr => ?_⟩
  cases hr

theorem congrAssert (test : Bool) (msg : String) :
    WalkCongr (ArmFull.assert test msg : SailM Unit) := by
  cases test
  · exact congrThrow (.Assertion msg)
  · exact congrPure ()

theorem congrBind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : WalkCongr m) (hk : ∀ a, WalkCongr (k a)) : WalkCongr (m >>= k) := by
  refine ⟨fun s1 s2 t1 b _ hs hr => ?_⟩
  obtain ⟨a, u1, h1, h2⟩ := bind_success m k hr
  obtain ⟨u2, hu2, hsu⟩ := hm.run s1 s2 u1 a trivial hs h1
  obtain ⟨t2, ht2, hst⟩ := (hk a).run u1 u2 t1 b trivial hsu h2
  refine ⟨t2, ?_, hst⟩
  simp only [Bind.bind, EStateM.bind, hu2, ht2]

theorem congrBindWhen {α β : Type} {m : SailM α} {k : α → SailM β} {reachable : α → Prop}
    (proj : ∀ {s t : State} {a : α}, m s = .ok a t → reachable a)
    (hm : WalkCongr m) (hk : ∀ a, reachable a → WalkCongr (k a)) : WalkCongr (m >>= k) := by
  refine ⟨fun s1 s2 t1 b _ hs hr => ?_⟩
  obtain ⟨a, u1, h1, h2⟩ := bind_success m k hr
  obtain ⟨u2, hu2, hsu⟩ := hm.run s1 s2 u1 a trivial hs h1
  obtain ⟨t2, ht2, hst⟩ := (hk a (proj h1)).run u1 u2 t1 b trivial hsu h2
  refine ⟨t2, ?_, hst⟩
  simp only [Bind.bind, EStateM.bind, hu2, ht2]

theorem scopedCongrBind {scope : State → Prop} {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : WalkCongrOn scope m) (hkeep : KeepsScope scope m) (hk : ∀ a, WalkCongrOn scope (k a)) :
    WalkCongrOn scope (m >>= k) := by
  refine ⟨fun s1 s2 t1 b hsc hs hr => ?_⟩
  obtain ⟨a, u1, h1, h2⟩ := bind_success m k hr
  obtain ⟨u2, hu2, hsu⟩ := hm.run s1 s2 u1 a hsc hs h1
  obtain ⟨t2, ht2, hst⟩ := (hk a).run u1 u2 t1 b (hkeep hsc h1) hsu h2
  refine ⟨t2, ?_, hst⟩
  simp only [Bind.bind, EStateM.bind, hu2, ht2]

theorem scopedCongrBindWhen {scope : State → Prop} {α β : Type} {m : SailM α} {k : α → SailM β}
    {reachable : α → Prop}
    (proj : ∀ {s t : State} {a : α}, scope s → m s = .ok a t → reachable a ∧ scope t)
    (hm : WalkCongrOn scope m) (hk : ∀ a, reachable a → WalkCongrOn scope (k a)) :
    WalkCongrOn scope (m >>= k) := by
  refine ⟨fun s1 s2 t1 b hsc hs hr => ?_⟩
  obtain ⟨a, u1, h1, h2⟩ := bind_success m k hr
  obtain ⟨hreach, hsc'⟩ := proj hsc h1
  obtain ⟨u2, hu2, hsu⟩ := hm.run s1 s2 u1 a hsc hs h1
  obtain ⟨t2, ht2, hst⟩ := (hk a hreach).run u1 u2 t1 b hsc' hsu h2
  refine ⟨t2, ?_, hst⟩
  simp only [Bind.bind, EStateM.bind, hu2, ht2]

theorem scopedCongrEq {scope : State → Prop} {α : Type} {m n : SailM α}
    (heq : ∀ s, scope s → m s = n s)
    (hscope : ∀ {s1 s2}, scope s1 → SameNonReg s1 s2 → scope s2)
    (hn : WalkCongrOn scope n) : WalkCongrOn scope m := by
  refine ⟨fun s1 s2 t1 a hsc hs hr => ?_⟩
  rw [heq s1 hsc] at hr
  obtain ⟨t2, ht2, hst⟩ := hn.run s1 s2 t1 a hsc hs hr
  exact ⟨t2, by rw [heq s2 (hscope hsc hs)]; exact ht2, hst⟩

theorem congrPureE {ε α : Type} (v : α) : WalkCongrE (pure v : SailME ε α) :=
  congrPure (Except.ok v)

theorem congrEarly {ε α : Type} (e : ε) : WalkCongrE (SailME.throw e : SailME ε α) :=
  congrPure (Except.error (.inr e : Sail.Error exception ⊕ ε))

theorem congrLiftE {ε α : Type} {m : SailM α} (h : WalkCongr m) :
    WalkCongrE (liftM m : SailME ε α) := by
  have eq : ExceptT.run (liftM m : SailME ε α) = (m >>= fun a => pure (Except.ok a)) := by
    funext s
    simp only [ExceptT.run, ExceptT.mk, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
      Functor.map, EStateM.map, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]
  change WalkCongr (ExceptT.run (liftM m : SailME ε α))
  rw [eq]
  exact congrBind h (fun a => congrPure (Except.ok a))

theorem congrBindE {ε α β : Type} {m : SailME ε α} {k : α → SailME ε β}
    (hm : WalkCongrE m) (hk : ∀ a, WalkCongrE (k a)) : WalkCongrE (m >>= k) := by
  change WalkCongr (ExceptT.run m >>= ExceptT.bindCont k)
  refine congrBind hm fun r => ?_
  cases r with
  | error e => exact congrPure (Except.error e)
  | ok a => exact hk a

theorem congrExceptCont {ε α β : Type} (next : α → SailME ε β)
    (result : Except (Sail.Error exception ⊕ ε) α) (h : ∀ a, WalkCongrE (next a)) :
    WalkCongr (ExceptT.bindCont next result) := by
  cases result with
  | error e => exact congrPure (Except.error e)
  | ok a => exact h a

theorem congrRunE {α : Type} {m : SailME α α} (h : WalkCongrE m) :
    WalkCongr (ArmFull.SailME.run m) := by
  unfold ArmFull.SailME.run
  refine congrBind h fun r => ?_
  cases r with
  | ok a => exact congrPure a
  | error e =>
    cases e with
    | inl err => exact congrThrow err
    | inr a => exact congrPure a

theorem congrMap {α β : Type} (f : α → β) {m : SailM α} (h : WalkCongr m) :
    WalkCongr (f <$> m) := by
  have eq : f <$> m = (m >>= fun a => pure (f a)) := by
    funext s; simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind]; cases m s <;> rfl
  rw [eq]; exact congrBind h (fun a => congrPure (f a))

theorem congrMapE {ε α β : Type} (f : α → β) {m : SailME ε α} (h : WalkCongrE m) :
    WalkCongrE (f <$> m) := by
  change WalkCongr (ExceptT.run (f <$> m : SailME ε β))
  have eq : ExceptT.run (f <$> m : SailME ε β) =
      (ExceptT.run m >>= fun r : Except (Sail.Error exception ⊕ ε) α => pure (r.map f)) := by
    simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk]
    congr 1; funext r; cases r <;> rfl
  rw [eq]; exact congrBind h (fun a => congrPure (a.map f))

theorem congrIte {α : Type} (p : Prop) [Decidable p] {yes no : SailM α}
    (hy : p → WalkCongr yes) (hn : ¬ p → WalkCongr no) : WalkCongr (if p then yes else no) := by
  split
  · exact hy ‹_›
  · exact hn ‹_›

theorem congrIteE {ε α : Type} (p : Prop) [Decidable p] {yes no : SailME ε α}
    (hy : p → WalkCongrE yes) (hn : ¬ p → WalkCongrE no) : WalkCongrE (if p then yes else no) := by
  split
  · exact hy ‹_›
  · exact hn ‹_›

/-! ## Non-register primitives (memory, events, oracle) — all trivial under `SameNonReg` -/

theorem congrNonRegStep {α : Type} {action : SailM α}
    (hstep : ∀ s1 s2, { s1 with regs := s2.regs } = s2 →
      match action s1 with
      | .ok a t1 => action s2 = .ok a { t1 with regs := s2.regs } ∧ t1.regs = s1.regs
      | .error _ _ => True) :
    WalkCongr action := by
  refine ⟨fun s1 s2 t1 a _ hs hr => ?_⟩
  have h1 := hstep s1 s2 hs.2
  rw [hr] at h1
  exact ⟨{ t1 with regs := s2.regs }, h1.1, ⟨h1.2.symm ▸ hs.1, rfl⟩⟩

theorem congrLogEvent (event : Event) : WalkCongr (PreSail.logEvent event : SailM Unit) := by
  refine ⟨fun s1 s2 t1 a _ hs hr => ?_⟩
  rcases hs with ⟨hreg, hrest⟩
  rw [PreSail.logEvent_apply] at hr
  cases hr
  refine ⟨{ s2 with events := s2.events.push event }, PreSail.logEvent_apply event s2, hreg, ?_⟩
  rw [← hrest]

theorem congrChoose (p : Sail.Primitive) : WalkCongr (PreSail.choose p : SailM _) := by
  refine ⟨fun s1 s2 t1 a _ hs hr => ?_⟩
  rcases hs with ⟨hreg, hrest⟩
  cases hr
  refine ⟨{ s2 with choiceState := oracleChoiceSource.nextState p s2.choiceState }, ?_, hreg, ?_⟩
  · rw [← hrest]; rfl
  · rw [← hrest]

theorem congrChooseAt (p : Sail.Primitive) (label : ChoiceLabel) :
    WalkCongr (PreSail.chooseAt p label : SailM _) := by
  refine ⟨fun s1 s2 t1 a _ hs hr => ?_⟩
  rcases hs with ⟨hreg, hrest⟩
  cases hr
  refine ⟨s2, ?_, hreg, hrest⟩
  rw [← hrest]; rfl

theorem congrOccLabel (site : Nat) : WalkCongr (PreSail.occLabel site : SailM _) := by
  refine ⟨fun s1 s2 t1 a _ hs hr => ?_⟩
  rcases hs with ⟨hreg, hrest⟩
  cases hr
  refine ⟨{ s2 with choiceOcc := s2.choiceOcc.insert site (s2.choiceOcc.getD site 0 + 1) },
    ?_, hreg, ?_⟩
  · rw [← hrest]; rfl
  · rw [← hrest]

theorem congrPick {α : Type} (label : ChoiceLabel) (choices : List α) :
    WalkCongr (PreSail.internal_pick_at label choices : SailM α) := by
  cases choices with
  | nil => exact congrThrow .Unreachable
  | cons _ rest =>
    refine congrBind (congrChooseAt (.fin rest.length) label) (fun _ => congrPure _)

theorem congrRange (label : ChoiceLabel) (low high : Int) :
    WalkCongr (PreSail.undefined_range_at label low high : SailM Int) := by
  unfold PreSail.undefined_range_at
  split
  · refine congrBind (congrChooseAt (.fin (high - low).toNat) label) (fun _ => congrPure _)
  · exact congrThrow .Unreachable

private theorem congrReadByte (addr : Nat) :
    WalkCongr (PreSail.readByte addr : SailM (BitVec 8)) := by
  refine ⟨fun s1 s2 t1 a _ hs hr => ?_⟩
  rcases hs with ⟨hreg, hrest⟩
  rw [← hrest]
  simp only [PreSail.readByte, get, getThe, MonadStateOf.get, EStateM.get, Bind.bind,
    EStateM.bind] at hr ⊢
  cases hm : s1.mem.get? addr with
  | none => simp only [hm, throw] at hr; cases hr
  | some b => simp only [hm, Pure.pure, EStateM.pure] at hr ⊢; cases hr; exact ⟨_, rfl, hreg, rfl⟩

private theorem congrReadBytes : ∀ (n addr : Nat),
    WalkCongr (PreSail.readBytes n addr : SailM (BitVec (8 * n) × Option Bool))
  | 0, _ => congrPure (0#0, none)
  | 1, addr => by
    unfold PreSail.readBytes
    exact congrBind (congrReadByte addr) fun _ => congrPure _
  | n + 2, addr => by
    unfold PreSail.readBytes
    refine congrBind (congrReadByte addr) fun _ => ?_
    exact congrBind (congrReadBytes (n + 1) (addr + 1)) fun _ => congrPure _

theorem congrMemRead {n : Nat}
    (req : Mem_read_request n 64 (BitVec 56) (Option TranslationInfo) ArmFull.arm_acc_type) :
    WalkCongr (PreSail.sail_mem_read req : SailM _) := by
  unfold PreSail.sail_mem_read
  refine congrBind (congrLogEvent _) fun _ => ?_
  refine congrBind (congrReadBytes n req.pa.toNat) fun _ => congrPure _

private theorem congrWriteByte (addr : Nat) (b : BitVec 8) :
    WalkCongr (PreSail.writeByte addr b : SailM Unit) := by
  refine ⟨fun s1 s2 t1 a _ hs hr => ?_⟩
  rcases hs with ⟨hreg, hrest⟩
  rw [← hrest]
  simp only [PreSail.writeByte, modify] at hr ⊢
  cases hr
  exact ⟨_, rfl, hreg, rfl⟩

private theorem congrListForM {α : Type} (xs : List α) (f : α → SailM Unit)
    (hf : ∀ x ∈ xs, WalkCongr (f x)) : WalkCongr (xs.forM f) := by
  induction xs with
  | nil => exact congrPure ()
  | cons x xs ih =>
    exact congrBind (hf x (List.mem_cons_self ..)) fun _ =>
      ih (fun y hy => hf y (List.mem_cons_of_mem x hy))

private theorem congrWriteBytes {n : Nat} (addr : Nat) (v : BitVec (8 * n)) :
    WalkCongr (PreSail.writeBytes addr v : SailM Bool) := by
  unfold PreSail.writeBytes
  refine congrBind (congrListForM _ _ fun x _ => congrWriteByte x.1 x.2) fun _ => congrPure true

theorem congrMemWrite {n : Nat}
    (req : Mem_write_request n 64 (BitVec 56) (Option TranslationInfo) ArmFull.arm_acc_type) :
    WalkCongr (PreSail.sail_mem_write req : SailM _) := by
  unfold PreSail.sail_mem_write
  refine congrBind (congrLogEvent _) fun _ => ?_
  cases req.value with
  | none => exact congrBind (congrPure true) fun _ => congrPure _
  | some v => exact congrBind (congrWriteBytes req.pa.toNat v) fun _ => congrPure _

/-! ## Register read / write congruence -/

theorem congrRegStep {α : Type} {action : SailM α} {result : Regs → α} {step : Regs → Regs}
    (hrun : ∀ s, action s = .ok (result s.regs) { s with regs := step s.regs })
    (hrel : ∀ {r1 r2}, WalkRegsEq r1 r2 → result r1 = result r2 ∧ WalkRegsEq (step r1) (step r2)) :
    WalkCongr action := by
  refine ⟨fun s1 s2 t1 a _ hs hr => ?_⟩
  rw [hrun] at hr
  cases hr
  have eq := hrel hs.1
  rcases hs with ⟨hreg, hrest⟩
  refine ⟨{ s2 with regs := step s2.regs }, by rw [hrun, eq.1], eq.2, ?_⟩
  rw [← hrest]

theorem congrRegRead {α : Type} (reg : RegisterRef Regs α)
    (hsame : ∀ {a b}, WalkRegsEq a b → reg.get a = reg.get b) :
    WalkCongr (ArmFull.readReg reg : SailM α) :=
  congrRegStep (result := reg.get) (step := id) (fun _ => rfl) (fun h => ⟨hsame h, h⟩)

theorem congrRegWrite {α : Type} (reg : RegisterRef Regs α) (v : α)
    (hsame : ∀ {a b}, WalkRegsEq a b → WalkRegsEq (reg.set v a) (reg.set v b)) :
    WalkCongr (ArmFull.writeReg reg v : SailM Unit) :=
  congrRegStep (result := fun _ => ()) (step := reg.set v) (fun _ => rfl) (fun h => ⟨rfl, hsame h⟩)

theorem congrFeature (f : Feature) : WalkCongr (IsFeatureImplemented f) := by
  refine congrRegStep (result := fun r => featureAt r f) (step := id)
    (Exception.isFeatureImplemented_run f) (fun h => ⟨featureAt_congr h.feat f, h⟩)

theorem congrPublicPstate : WalkCongr
    (do let p ← ArmFull.readReg Register.PSTATE; pure (publicPstate p) : SailM ProcState) :=
  congrRegStep (result := fun r => publicPstate r.PSTATE) (step := id) (fun _ => rfl)
    (fun h => ⟨h.pstate, h⟩)

theorem congrPstateBind {α : Type} {next : ProcState → SailM α}
    (dep : ∀ p, next (publicPstate p) = next p) (finish : ∀ p, WalkCongr (next p)) :
    WalkCongr ((ArmFull.readReg Register.PSTATE : SailM ProcState) >>= next) := by
  have eq : ((do let p ← ArmFull.readReg Register.PSTATE; pure (publicPstate p) : SailM ProcState)
      >>= next) = (ArmFull.readReg Register.PSTATE >>= next) := by
    rw [bind_assoc]
    exact congrArg (fun k => ArmFull.readReg Register.PSTATE >>= k)
      (funext fun p => by rw [pure_bind]; exact dep p)
  rw [← eq]
  exact congrBind congrPublicPstate finish

theorem congrPstateBindE {ε α : Type} {next : ProcState → SailME ε α}
    (dep : ∀ p, next (publicPstate p) = next p) (finish : ∀ p, WalkCongrE (next p)) :
    WalkCongrE ((liftM (ArmFull.readReg Register.PSTATE : SailM ProcState) :
      SailME ε ProcState) >>= next) := by
  have hproj : WalkCongrE (liftM
      (do let p ← ArmFull.readReg Register.PSTATE; pure (publicPstate p) : SailM ProcState) :
      SailME ε ProcState) := congrLiftE congrPublicPstate
  have eq : ((liftM
      (do let p ← ArmFull.readReg Register.PSTATE; pure (publicPstate p) : SailM ProcState) :
      SailME ε ProcState) >>= next) =
      ((liftM (ArmFull.readReg Register.PSTATE : SailM ProcState) :
        SailME ε ProcState) >>= next) := by
    funext s
    simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, EStateM.bind,
      Pure.pure, EStateM.pure]
    change next (publicPstate s.regs.PSTATE) s = next s.regs.PSTATE s
    rw [dep]
  rw [← eq]
  exact congrBindE hproj finish

theorem congrBank64 (reg : Bank_BitVec_64) (h : inWalkBank64 reg = true) :
    WalkCongr (ArmFull.readReg (Regs.ref_BitVec_64 reg) : SailM (BitVec 64)) :=
  congrRegRead (Regs.ref_BitVec_64 reg) (fun hr => hr.b64 reg h)

theorem congrBank128 (reg : Bank_BitVec_128) (h : inWalkBank128 reg = true) :
    WalkCongr (ArmFull.readReg (Regs.ref_BitVec_128 reg) : SailM (BitVec 128)) :=
  congrRegRead (Regs.ref_BitVec_128 reg) (fun hr => hr.b128 reg h)

theorem congrBank32 (reg : Bank_BitVec_32) (h : inWalkBank32 reg = true) :
    WalkCongr (ArmFull.readReg (Regs.ref_BitVec_32 reg) : SailM (BitVec 32)) :=
  congrRegRead (Regs.ref_BitVec_32 reg) (fun hr => hr.b32 reg h)

theorem congrBank2 (reg : Bank_BitVec_2) (h : inWalkBank2 reg = true) :
    WalkCongr (ArmFull.readReg (Regs.ref_BitVec_2 reg) : SailM (BitVec 2)) :=
  congrRegRead (Regs.ref_BitVec_2 reg) (fun hr => hr.b2 reg h)

theorem congrBankInt (reg : Bank_Int) (h : inWalkBankInt reg = true) :
    WalkCongr (ArmFull.readReg (Regs.ref_Int reg) : SailM Int) :=
  congrRegRead (Regs.ref_Int reg) (fun hr => hr.bInt reg h)

theorem congrBankBool (reg : Bank_Bool) (h : inWalkBankBool reg = true) :
    WalkCongr (ArmFull.readReg (Regs.ref_Bool reg) : SailM Bool) :=
  congrRegRead (Regs.ref_Bool reg) (fun hr => hr.bBool reg h)

theorem congrBankSignal (reg : Bank_Signal) (h : inWalkBankSignal reg = true) :
    WalkCongr (ArmFull.readReg (Regs.ref_Signal reg) : SailM Signal) :=
  congrRegRead (Regs.ref_Signal reg) (fun hr => hr.bSignal reg h)

theorem congrWriteInt (reg : Bank_Int) (x : Int) :
    WalkCongr (ArmFull.writeReg (Regs.ref_Int reg) x : SailM Unit) := by
  apply congrRegWrite
  intro a b h
  refine ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, h.b32, h.b2, ?_, h.bBool,
    h.bVecBool32, h.bOptIrq, h.bSignal⟩
  intro r hr
  by_cases heq : r = reg
  · subst heq; simp [Regs.ref_Int, RegMap.set]
  · simp [Regs.ref_Int, RegMap.set, heq, h.bInt r hr]

theorem congrWriteBool (reg : Bank_Bool) (x : Bool) :
    WalkCongr (ArmFull.writeReg (Regs.ref_Bool reg) x : SailM Unit) := by
  apply congrRegWrite
  intro a b h
  refine ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, h.b32, h.b2, h.bInt, ?_,
    h.bVecBool32, h.bOptIrq, h.bSignal⟩
  intro r hr
  by_cases heq : r = reg
  · subst heq; simp [Regs.ref_Bool, RegMap.set]
  · simp [Regs.ref_Bool, RegMap.set, heq, h.bBool r hr]

theorem congrWrite32 (reg : Bank_BitVec_32) (x : BitVec 32) :
    WalkCongr (ArmFull.writeReg (Regs.ref_BitVec_32 reg) x : SailM Unit) := by
  apply congrRegWrite
  intro a b h
  refine ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, ?_, h.b2, h.bInt, h.bBool,
    h.bVecBool32, h.bOptIrq, h.bSignal⟩
  intro r hr
  by_cases heq : r = reg
  · subst heq; simp [Regs.ref_BitVec_32, RegMap.set]
  · simp [Regs.ref_BitVec_32, RegMap.set, heq, h.b32 r hr]

theorem congrWriteVecBool32 (reg : Bank_Vector_Bool_32) (x : Vector Bool 32) :
    WalkCongr (ArmFull.writeReg (Regs.ref_Vector_Bool_32 reg) x : SailM Unit) := by
  apply congrRegWrite
  intro a b h
  refine ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, h.b32, h.b2, h.bInt, h.bBool, ?_,
    h.bOptIrq, h.bSignal⟩
  intro r hr
  by_cases heq : r = reg
  · subst heq; simp [Regs.ref_Vector_Bool_32, RegMap.set]
  · simp [Regs.ref_Vector_Bool_32, RegMap.set, heq, h.bVecBool32 r hr]

theorem congrWriteOptIrq (reg : Bank_Option_InterruptID) (x : Option InterruptID) :
    WalkCongr (ArmFull.writeReg (Regs.ref_Option_InterruptID reg) x : SailM Unit) := by
  apply congrRegWrite
  intro a b h
  refine ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, h.b32, h.b2, h.bInt, h.bBool,
    h.bVecBool32, ?_, h.bSignal⟩
  intro r hr
  by_cases heq : r = reg
  · subst heq; simp [Regs.ref_Option_InterruptID, RegMap.set]
  · simp [Regs.ref_Option_InterruptID, RegMap.set, heq, h.bOptIrq r hr]


theorem congrPstateEl :
    WalkCongr (do let p ← ArmFull.readReg Register.PSTATE; pure p.EL : SailM (BitVec 2)) :=
  congrRegStep (result := fun r => r.PSTATE.EL) (step := id) (fun _ => rfl)
    (fun h => ⟨by simpa [publicPstate] using congrArg ProcState.EL h.pstate, h⟩)

theorem congrUnknownBit (label : ChoiceLabel) :
    WalkCongr (PreSail.undefined_bit_at label () : SailM _) :=
  congrChooseAt .bit label

theorem congrUnknownBool (label : ChoiceLabel) :
    WalkCongr (PreSail.undefined_bool_at label () : SailM _) :=
  congrChooseAt .bool label

theorem congrUnknownInt (label : ChoiceLabel) :
    WalkCongr (PreSail.undefined_int_at label () : SailM _) :=
  congrChooseAt .int label

theorem congrUnknownNat (label : ChoiceLabel) :
    WalkCongr (PreSail.undefined_nat_at label () : SailM _) :=
  congrChooseAt .nat label

theorem congrUnknownVector (label : ChoiceLabel) (n : Nat) :
    WalkCongr (PreSail.undefined_bitvector_at label n : SailM _) :=
  congrChooseAt (.bitvector n) label

macro "walk_oracle_congr_step" : tactic => `(tactic| repeat'
  first
  | (ev_head Bind.bind; refine congrBind ?_ (fun _ => ?_))
  | ev_known_i WalkCongrOracleLeaf
  | exact congrPure _
  | exact congrUnknownBit _
  | exact congrUnknownBool _
  | exact congrUnknownInt _
  | exact congrUnknownNat _
  | exact congrUnknownVector _ _
  | exact congrOccLabel _
  | exact congrChooseAt _ _
  | exact congrChoose _
  | exact congrPick _ _
  | ev_casesOn
  | ev_cases
  | ev_beta
  | ev_jp
  | (split <;> try subst_vars)
  | ev_unfold_head)

/-! ## `walk_congr_step` tactic (mirroring `walk_query_step` for `WalkCongr`) -/

macro "walk_congr_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | ev_known_i WalkCongrLeaf
  | ev_known_i WalkCongrOracleLeaf
  | (ev_head ExceptT.bindCont; refine congrExceptCont _ _ ?_)
  | (ev_head run Bind.bind; first
      | (refine congrPstateBindE ?_ ?_; · intro p; rfl)
      | refine congrBindE ?_ (fun _ => ?_))
  | (ev_head Bind.bind; first
      | (refine congrPstateBind ?_ ?_; · intro p; rfl)
      | refine congrBind ?_ (fun _ => ?_))
  | (ev_head ArmFull.SailME.run; refine congrRunE ?_)
  | (ev_head run ArmFull.SailME.throw; exact congrEarly _)
  | (ev_head run liftM; refine congrLiftE ?_)
  | (ev_head Functor.map; refine congrMap _ ?_)
  | (ev_head run Functor.map; refine congrMapE _ ?_)
  | (ev_head ite; refine congrIte _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head run ite; refine congrIteE _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; split)
  | (ev_head run dite; split)
  | exact congrPureE _
  | exact congrPure _
  | exact congrOccLabel _
  | exact congrUnknownBit _
  | exact congrUnknownBool _
  | exact congrUnknownInt _
  | exact congrUnknownNat _
  | exact congrUnknownVector _ _
  | exact congrChooseAt _ _
  | exact congrChoose _
  | exact congrPick _ _
  | exact congrRange _ _ _
  | exact congrAssert _ _
  | exact congrThrow _
  | exact congrFeature _
  | exact congrBank64 _ rfl
  | exact congrBank128 _ rfl
  | exact congrBank32 _ rfl
  | exact congrBank2 _ rfl
  | exact congrBankInt _ rfl
  | exact congrBankBool _ rfl
  | exact congrBankSignal _ rfl
  | exact congrWriteInt _ _
  | exact congrWriteBool _ _
  | (split <;> try subst_vars)
  | ev_casesOn
  | ev_cases
  | ev_asrun
  | ev_unfold_head)

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
