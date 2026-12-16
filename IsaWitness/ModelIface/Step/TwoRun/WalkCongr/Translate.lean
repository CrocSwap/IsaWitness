/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.S1Translate
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Translate
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Regime
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak
public import IsaWitness.ModelIface.Step.Leak.Internal.LeakKey
import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkReadiness
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.ReadCongr
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

/-!
# Walk Congruence (b) W6 — Top-Level `AArch64_TranslateAddress` Congruence & Weakened Bridge

Proves single-run register congruence of `AArch64_TranslateAddress` under `TScope`
(`translateAddress_walkCongr`) and combines it with `walkLeak_of_releaseControls` via
a transitivity bridge (`walkLeak_of_releaseControls_weak`) to weaken `WalkLeakDetermined`
from `UserContentRegsEq` (~800 non-user registers) down to the finite walk read set
`WalkRegsEq`.

## CT Audit Summary (`WalkRegsEq` + Scope Premises)
- **Scope premises discharged at EL0 card states**:
  1. `WalkOff s`: `__tlb_enabled = false ∧ featureAt s.regs .FEAT_RME = false`.
  2. `runVal (TranslationRegime EL0) s = some .Regime_EL20` (VHE host regime).
  3. Debug quiet: `MDSCR_EL1.MDE = 0#1 ∧ _EDSCR.HDE = 0#1`.
- **Finite `WalkRegsEq` register set** (see `WalkCongr/Core.lean`):
  - `publicPstate PSTATE`, `FeatureImpl`, `VariantImplemented`, `TSTATE`
  - `Bank_BitVec_64` (66 regs): translation/MMU (`HCR_EL2`, `SCR_EL3`, `TCR_EL1/2/3`,
    `TCR2_EL1/2`, `SCTLR_EL1/2/3`, `SCTLR2_EL1/2/3`, `MAIR_EL1/2/3`, `MAIR2_EL1/2/3`,
    `PIR_EL1/2/3`, `PIRE0_EL1/2`, `POR_EL0/1/2/3`, `ID_AA64MMFR0..3_EL1`, `TTBR0/1_NS/S`,
    `TTBR0_EL3`, `HTTBR`, `HCRX_EL2`, `VTCR_EL2`, `VTTBR`), MPAM (16 `MPAM*` regs),
    MECID (7 `MECID_*`/`VMECID_*` regs), debug (`MDSCR_EL1`, `MDCCSR_EL0`, `OSLSR_EL1`,
    `OSDLR_EL1`, `MDCR_EL2/3`, `_SDER32_EL3`, `SDER32_EL2`, `DBGPRCR_EL1`).
  - `Bank_BitVec_128` (5 regs): `_TTBR0_EL1`, `_TTBR1_EL1`, `_TTBR0_EL2`, `TTBR1_EL2`,
    `_VTTBR_EL2`.
  - `Bank_BitVec_32` (7 regs): `NSACR`, `_HCR`, `SCR`, `_EDSCR`, `_DBGPRCR`, `_DBGOSDLR`,
    `GICC_CTLR`.
  - `Bank_BitVec_2` (2 regs): `__impdef_TG0`, `__impdef_TG1`.
  - `Bank_Int` (3 regs): `__supported_pa_size`, `__block_bbm_implemented`, `SEE`.
  - `Bank_Bool` (4 regs): `__tlb_enabled`, `InGuardedPage`, `SPESampleInFlight`,
    `__apply_effective_shareability`.
  - `Bank_Vector_Bool_32` (2 regs): `SPESampleCounterPending`, `SPESampleCounterValid`.
  - `Bank_Option_InterruptID` (2 regs): `__GIC_Active`, `__GIC_Pending`.
  - `Bank_Signal` (4 regs): `DBGEN`, `SPIDEN`, `RLPIDEN`, `RTPIDEN`.
  - **Excluded** (inlined `ImpDefInt`): `CTR_EL0`, `NUM_BREAKPOINTS`, `NUM_WATCHPOINTS`,
    `__num_ctx_breakpoints`, `NUM_PMU_COUNTERS`, `NUM_BRBE_RECORDS`,
    `__has_sve_extended_bf16`, `__max_implemented_sveveclen`,
    `__max_implemented_smeveclen`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Translate IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Kit.Tools.ReadCongr
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

/-- Release scope for `AArch64_TranslateAddress` congruence. -/
def TScope (s : State) : Prop :=
  WalkOff s ∧ IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1

private theorem snapshot_regs {s t : State} (h : walkSnapshot t = walkSnapshot s) :
    t.regs = walkReg.set t.regs s.regs :=
  ((walkReg_eq s.regs t.regs).trans (patch_actual h)).symm

theorem TScope.keep {s t : State} (h : TScope s)
    (frame : walkSnapshot t = walkSnapshot s) : TScope t := by
  obtain ⟨off, reg, mde, hde⟩ := h
  have e := snapshot_regs frame
  refine ⟨off.keep frame, ?_, ?_, ?_⟩
  · rw [IsaWitness.Std.Leak.WalkRegime.regime0_congr off.2
      (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; rfl)
      (by rw [e]; rfl) (by rw [e]; rfl)]
    exact reg
  · rw [e]; exact mde
  · rw [e]; exact hde

theorem TScope.ofRegs {s t : State} (h : TScope s)
    (tlb : Register.__tlb_enabled.get t.regs = Register.__tlb_enabled.get s.regs)
    (fi : t.regs.FeatureImpl = s.regs.FeatureImpl)
    (el : t.regs.PSTATE.EL = s.regs.PSTATE.EL)
    (scr3 : t.regs.bank_BitVec_64 .SCR_EL3 = s.regs.bank_BitVec_64 .SCR_EL3)
    (scr : t.regs.bank_BitVec_32 .SCR = s.regs.bank_BitVec_32 .SCR)
    (hcr : t.regs.bank_BitVec_64 .HCR_EL2 = s.regs.bank_BitVec_64 .HCR_EL2)
    (mdscr : Register.MDSCR_EL1.get t.regs = Register.MDSCR_EL1.get s.regs)
    (edscr : Register._EDSCR.get t.regs = Register._EDSCR.get s.regs) : TScope t := by
  obtain ⟨off, reg, mde, hde⟩ := h
  refine ⟨⟨tlb.trans off.1, (featureAt_congr fi _).trans off.2⟩, ?_, mdscr ▸ mde, edscr ▸ hde⟩
  rw [IsaWitness.Std.Leak.WalkRegime.regime0_congr off.2
    el.symm scr3.symm scr.symm hcr.symm fi.symm]
  exact reg

theorem tScope_transfer {s1 s2 : State} (h : WalkRegsEq s1.regs s2.regs) (hs : TScope s1) :
    TScope s2 :=
  TScope.ofRegs hs
    (h.bBool .__tlb_enabled rfl).symm
    h.feat.symm
    (by simpa [publicPstate] using (congrArg ProcState.EL h.pstate).symm)
    (h.b64 .SCR_EL3 rfl).symm
    (h.b32 .SCR rfl).symm
    (h.b64 .HCR_EL2 rfl).symm
    (h.b64 .MDSCR_EL1 rfl).symm
    (h.b32 ._EDSCR rfl).symm

theorem walkRegsEq_of_userContentRegsEq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    WalkRegsEq r1 r2 := by
  rw [UserContentRegsEq] at h
  rw [h]
  refine ⟨by simp [userContentOf, publicPstate], rfl, rfl, rfl, ?_,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  intro reg hreg
  have ⟨h1, h2, h3, h4⟩ : reg ≠ .TPIDR_EL0 ∧ reg ≠ .TPIDR2_EL0 ∧
      reg ≠ .SPSR_EL1 ∧ reg ≠ .SPSR_EL2 :=
    ⟨(fun e => by subst e; cases hreg), (fun e => by subst e; cases hreg),
     (fun e => by subst e; cases hreg), (fun e => by subst e; cases hreg)⟩
  simp only [userContentOf, Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1,
    Register.SPSR_EL2, Regs.ref_BitVec_64, RegMap.set, h1, h2, h3, h4,
    ite_false]

private theorem keepsT {α : Type} {m : SailM α} (frame : Preserves walkSnapshot m) :
    KeepsScope TScope m :=
  fun hs actual => hs.keep (success_projection walkSnapshot _ frame _ _ _ actual)

private theorem keepsReadRegAny {α : Type} {scope : State → Prop} (reg : RegisterRef Regs α) :
    KeepsScope scope (ArmFull.readReg reg : SailM α) := by
  intro s t a hs ran
  have frame : t = s := by
    simp only [ArmFull.readReg, PreSail.readReg, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Bind.bind] at ran
    first
    | (cases ran; rfl)
    | (injection ran with _ h; exact h.symm)
  exact frame ▸ hs

private theorem keepsAssertT (test : Bool) (msg : String) :
    KeepsScope TScope (ArmFull.assert test msg) := by
  intro s t a hs ran
  unfold ArmFull.assert PreSail.assert at ran
  split at ran
  · cases ran; exact hs
  · cases ran

private theorem keepsWritePending (v : Vector Bool 32) :
    KeepsScope TScope (ArmFull.writeReg Register.SPESampleCounterPending v : SailM Unit) := by
  intro s t a hs ran
  have e : (ArmFull.writeReg Register.SPESampleCounterPending v : SailM Unit) s =
      .ok () { s with regs := Register.SPESampleCounterPending.set v s.regs } := rfl
  rw [e] at ran; cases ran
  exact TScope.ofRegs hs rfl rfl rfl rfl rfl rfl rfl rfl

private theorem keepsWriteValid (v : Vector Bool 32) :
    KeepsScope TScope (ArmFull.writeReg Register.SPESampleCounterValid v : SailM Unit) := by
  intro s t a hs ran
  have e : (ArmFull.writeReg Register.SPESampleCounterValid v : SailM Unit) s =
      .ok () { s with regs := Register.SPESampleCounterValid.set v s.regs } := rfl
  rw [e] at ran; cases ran
  exact TScope.ofRegs hs rfl rfl rfl rfl rfl rfl rfl rfl

private theorem pure_inv {α : Type} {x a : α} {s t : State}
    (h : (Pure.pure x : SailM α) s = .ok a t) : a = x ∧ t = s := by
  injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩

private theorem regimeStep (acc : AccessDescriptor) (el : acc.el = EL0) {s t : State}
    {r : Regime} (hs : TScope s) (ran : TranslationRegime acc.el s = .ok r t) :
    r = .Regime_EL20 ∧ TScope t := by
  refine ⟨?_, keepsT (S1WF.ArmFull.Functions.TranslationRegime _) hs ran⟩
  have reg := hs.2.1
  rw [el] at ran
  unfold IsaWitness.Std.Translate.runVal at reg
  rw [ran] at reg
  exact Option.some.inj reg

private theorem mdeTail (b : Bool) {s t : State} {a : Bool} (hs : TScope s)
    (ran : (if b = true then (do
        let w ← (ArmFull.readReg Register.MDSCR_EL1 : SailM (BitVec 64))
        Pure.pure (_get_MDSCR_EL1_Type_MDE w == 1#1)) else Pure.pure false : SailM Bool) s =
      .ok a t) : a = false ∧ TScope t := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨rfl, rfl⟩ := pure_inv ran
    exact ⟨rfl, hs⟩
  · simp only [↓reduceIte] at ran
    obtain ⟨w, s3, r5, r6⟩ := bind_success _ _ ran
    have e : (ArmFull.readReg Register.MDSCR_EL1 : SailM (BitVec 64)) s =
        .ok (Register.MDSCR_EL1.get s.regs) s := rfl
    rw [e] at r5; cases r5
    obtain ⟨rfl, rfl⟩ := pure_inv r6
    exact ⟨by rw [hs.2.2.1]; rfl, hs⟩

theorem walkCongrT {α : Type} {m : SailM α} (h : WalkCongrOn WalkOff m) :
    WalkCongrOn TScope m :=
  ⟨fun s1 s2 t1 a hs hsame hr => h.run s1 s2 t1 a hs.1 hsame hr⟩

theorem walkCongrBindT {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : WalkCongrOn TScope m) (hk : KeepsScope TScope m)
    (next : ∀ a, WalkCongrOn TScope (k a)) : WalkCongrOn TScope (m >>= k) := by
  refine ⟨fun s1 s2 t1 b hs hsame hr => ?_⟩
  simp only [Bind.bind, EStateM.bind] at hr ⊢
  cases h1 : m s1 with
  | error e u1 => rw [h1] at hr; cases hr
  | ok a1 u1 =>
    rw [h1] at hr
    rcases hm.run s1 s2 u1 a1 hs hsame h1 with ⟨u2, h2, hsameu⟩
    rw [h2]
    exact (next a1).run u1 u2 t1 b (hk hs h1) hsameu hr

theorem walkCongrBindWhenT {α β : Type} {m : SailM α} {k : α → SailM β}
    {reachable : α → Prop}
    (project : ∀ {s t : State} {a : α}, TScope s → m s = .ok a t → reachable a ∧ TScope t)
    (hm : WalkCongrOn TScope m) (next : ∀ a, reachable a → WalkCongrOn TScope (k a)) :
    WalkCongrOn TScope (m >>= k) := by
  refine ⟨fun s1 s2 t1 b hs hsame hr => ?_⟩
  simp only [Bind.bind, EStateM.bind] at hr ⊢
  cases h1 : m s1 with
  | error e u1 => rw [h1] at hr; cases hr
  | ok a1 u1 =>
    rw [h1] at hr
    rcases hm.run s1 s2 u1 a1 hs hsame h1 with ⟨u2, h2, hsameu⟩
    rw [h2]
    obtain ⟨ra, hsu⟩ := project hs h1
    exact (next a1 ra).run u1 u2 t1 b hsu hsameu hr

macro "walk_t_step" : tactic => `(tactic| repeat'
  first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Pure.pure; first
      | exact congrToOn (congrPure _)
      | exact fun hs ran => by cases ran; exact hs)
  | (ev_head Bind.bind; first
      | rw [pure_bind]
      | refine walkCongrBindT ?_ ?_ (fun _ => ?_)
      | refine keepsScopeBind ?_ (fun _ => ?_))
  | (ev_head ite; first
      | rw [ite_eq_right Bool.false_ne_true]
      | split)
  | (ev_head dite; split)
  | (ev_head AArch64_S1Translate; first
      | exact walkCongrT (congrS1Translate _ _ _ _)
      | exact keepsT (stageOne_snapshot _ _ _ _ _))
  | (ev_head ArmFull.assert; first
      | exact congrToOn (congrAssert _ _)
      | exact keepsAssertT _ _)
  | (ev_head ArmFull.occLabel; first
      | exact congrToOn (congrOccLabel _)
      | exact keepsT (S1WF.ArmFull.occLabel _))
  | (ev_head ArmFull.undefined_bitvector_at; first
      | exact congrToOn (congrUnknownVector _ _)
      | exact keepsT (S1WF.ArmFull.undefined_bitvector_at _ _))
  | (ev_head ArmFull.readReg; first
      | exact congrToOn (congrBankBool _ rfl)
      | exact congrToOn (congrBank64 _ rfl)
      | exact congrToOn (congrBank128 _ rfl)
      | exact congrToOn (congrBank32 _ rfl)
      | exact congrToOn (congrBank2 _ rfl)
      | exact congrToOn (congrBankInt _ rfl)
      | exact congrToOn (congrBankSignal _ rfl)
      | exact keepsReadRegAny _)
  | (ev_head ArmFull.undefined_bool_at; first
      | exact congrToOn (congrUnknownBool _)
      | exact keepsT (S1WF.ArmFull.undefined_bool_at _ _))
  | exact congrToOn (by ev_known_i WalkCongrLeaf)
  | exact congrToOn (by ev_known_i WalkCongrOracleLeaf)
  | exact keepsT (by ev_known_i S1WF)
  | (intro x)
  | ev_casesOn
  | ev_cases)

theorem congrFullTranslate (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (el : acc.el = EL0) :
    WalkCongrOn TScope (AArch64_FullTranslate va acc aligned) := by
  unfold AArch64_FullTranslate
  refine walkCongrBindT ?_ ?_ (fun _ => ?_)
  · walk_t_step
  · walk_t_step
  refine walkCongrBindWhenT (reachable := fun r => r = .Regime_EL20)
    (fun hs ran => regimeStep acc el hs ran)
    (congrToOn (WalkCongrLeaf.ArmFull.Functions.TranslationRegime _)) ?_
  rintro r rfl
  rw [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl]
  walk_t_step

/-- Bundled `TScope`-scoped single-run congruence + scope preservation. -/
structure WK {α : Type} (m : SailM α) : Prop where
  sc : WalkCongrOn TScope m
  ks : KeepsScope TScope m

theorem WK.pure {α : Type} (a : α) : WK (Pure.pure a : SailM α) :=
  ⟨congrToOn (congrPure a), fun hs ran => by cases ran; exact hs⟩

theorem WK.bind {α β : Type} {m : SailM α} {k : α → SailM β} (h : WK m) (next : ∀ a, WK (k a)) :
    WK (m >>= k) :=
  ⟨walkCongrBindT h.sc h.ks (fun a => (next a).sc), keepsScopeBind h.ks (fun a => (next a).ks)⟩

theorem WK.bindWhen {α β : Type} {m : SailM α} {k : α → SailM β} {reachable : α → Prop}
    (project : ∀ {s t : State} {a : α}, TScope s → m s = .ok a t → reachable a ∧ TScope t)
    (h : WK m) (next : ∀ a, reachable a → WK (k a)) : WK (m >>= k) := by
  refine ⟨walkCongrBindWhenT project h.sc (fun a r => (next a r).sc), ?_⟩
  intro s t v hs ran
  obtain ⟨a, mid, r1, r2⟩ := bind_success _ _ ran
  obtain ⟨ra, hm⟩ := project hs r1
  exact (next a ra).ks hm r2

theorem wkSpeStart : WK (SPEStartCounter SPECounterPosTranslationLatency) := by
  refine ⟨congrToOn congrSpeStart, ?_⟩
  unfold SPEStartCounter
  exact keepsScopeBind (keepsAssertT _ _) (fun _ =>
    keepsScopeBind (keepsReadRegAny _) (fun _ => keepsWritePending _))

theorem wkSpeStop : WK (SPEStopCounter SPECounterPosTranslationLatency) := by
  refine ⟨congrToOn congrSpeStop, ?_⟩
  unfold SPEStopCounter
  exact keepsScopeBind (keepsReadRegAny _) (fun _ => keepsScopeBind (keepsWriteValid _) (fun _ =>
    keepsScopeBind (keepsReadRegAny _) (fun _ => keepsWritePending _)))

macro "wk_one" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Pure.pure; exact WK.pure _)
  | (ev_head SPEStartCounter; exact wkSpeStart)
  | (ev_head SPEStopCounter; exact wkSpeStop)
  | (ev_head Bind.bind; first
      | rw [pure_bind]
      | refine WK.bind ?_ (fun _ => ?_))
  | (ev_head ite; first
      | rw [ite_eq_right Bool.false_ne_true]
      | split)
  | (constructor <;> walk_t_step <;> done)
  | (intro x)
  | ev_casesOn
  | ev_cases)

macro "wk_step0" : tactic => `(tactic| repeat' wk_one)

theorem wkCheckDebug (va : BitVec 64) (acc : AccessDescriptor) (size : Int) :
    WK (AArch64_CheckDebug va acc size) := by
  unfold AArch64_CheckDebug
  refine WK.bind ?_ (fun _ => ?_)
  · wk_step0
  refine WK.bind ?_ (fun _ => ?_)
  · wk_step0
  refine WK.bind ?_ (fun _ => ?_)
  · wk_step0
  refine WK.bind ?_ (fun _ => ?_)
  · wk_step0
  repeat ev_jp
  refine WK.bindWhen (reachable := fun g => g = false) ?_ ?_ ?_
  · intro s t a hs ran
    split at ran
    · dsimp only at ran
      obtain ⟨ss, s1, r1, r2⟩ := bind_success _ _ ran
      have h1 := keepsT (S1WF.ArmFull.Functions.CurrentSecurityState ()) hs r1
      obtain ⟨b, s2, r3, r4⟩ := bind_success _ _ r2
      have h2 := keepsT (S1WF.ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom _ _ _) h1 r3
      exact mdeTail b h2 r4
    · obtain ⟨b, s2, r3, r4⟩ := bind_success _ _ ran
      have h2 := keepsT (S1WF.ArmFull.Functions.AArch64_GenerateDebugExceptions ()) hs r3
      exact mdeTail b h2 r4
  · wk_step0
  rintro _ rfl
  refine WK.bindWhen (reachable := fun g => g = false) ?_ ?_ ?_
  · intro s t a hs ran
    have hk := keepsT (S1WF.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ()) hs ran
    refine ⟨?_, hk⟩
    unfold HaltOnBreakpointOrWatchpoint at ran
    obtain ⟨allowed, s0, q1, q2⟩ := bind_success _ _ ran
    have q1' : HaltingAllowed () s = .ok allowed s0 := q1
    have h0 := keepsT (S1WF.ArmFull.Functions.HaltingAllowed ()) hs q1'
    have hde : (_get_EDSCR_Type_HDE (IsaWitness.Std.Exception.edscrB s0.regs) == 1#1) = false := by
      have hf := (IsaWitness.Std.Debug.edscrHaltFields (Register._EDSCR.get s0.regs)
        (BitVec.slice (Register.MDCCSR_EL0.get s0.regs) 29 2)).1
      simp only [IsaWitness.Std.Exception.edscrB] at hf ⊢
      rw [hf, h0.2.2.2]
      rfl
    dsimp only at q2
    cases allowed
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at q2
      exact (pure_inv q2).1
    · simp only [↓reduceIte] at q2
      obtain ⟨c, s1, r1, r2⟩ := bind_success _ _ q2
      obtain ⟨w, s0', q3, q4⟩ := bind_success _ _ r1
      rw [IsaWitness.Std.Exception.edscr_read_run] at q3
      cases q3
      obtain ⟨rfl, rfl⟩ := pure_inv q4
      rw [hde] at r2
      simp only [Bool.false_eq_true, ↓reduceIte] at r2
      exact (pure_inv r2).1
  · wk_step0
  rintro _ rfl
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact WK.pure _

macro "wk_step" : tactic => `(tactic| repeat'
  first
  | (ev_head AArch64_CheckDebug; exact wkCheckDebug _ _ _)
  | wk_one)

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.UserView.Decode.CacheWalk.stageOne_snapshot,\
    IsaWitness.Std.UserView.Decode.CacheWalk.stageTwo_snapshot" in
source_footprint_frame walkFullTranslate_snapshot :
  (fun (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) =>
    AArch64_FullTranslate va acc aligned) using walkSnapshot

/-- Single-run `TScope`-scoped register congruence of `AArch64_TranslateAddress` for EL0. -/
theorem translateAddress_walkCongr (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (size : Int) (el : acc.el = EL0) :
    WalkCongrOn TScope (AArch64_TranslateAddress va acc aligned size) := by
  suffices WK (AArch64_TranslateAddress va acc aligned size) from this.sc
  unfold AArch64_TranslateAddress
  refine WK.bind ?_ (fun _ => ?_)
  · wk_step
  ev_jp
  rotate_left
  · wk_step
  refine WK.bindWhen (reachable := fun r => r = .Regime_EL20)
    (fun hs ran => regimeStep acc el hs ran)
    ⟨congrToOn (WalkCongrLeaf.ArmFull.Functions.TranslationRegime _),
     keepsT (S1WF.ArmFull.Functions.TranslationRegime _)⟩ ?_
  rintro _ rfl
  refine WK.bind ?_ (fun _ => ?_)
  · wk_step
  refine WK.bind ?_ (fun _ => ?_)
  · wk_step
  refine WK.bind
    ⟨congrFullTranslate _ _ _ el, keepsT (walkFullTranslate_snapshot _ _ _)⟩ (fun _ => ?_)
  refine WK.bind ?_ (fun _ => ?_)
  · wk_step
  refine WK.bindWhen (reachable := fun b => b = false) ?_ ?_ ?_
  · intro s t a hs ran
    simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at ran
    cases ran
    exact ⟨rfl, hs⟩
  · refine ⟨walkCongrOn_congr (n := (Pure.pure false : SailM Bool))
      (fun _ _ => tScope_transfer) (fun s hs => ?_) (congrToOn (congrPure false)), ?_⟩
    · simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
    · intro s t a hs ran
      simp only [Bind.bind, EStateM.bind, rmeOffRun hs.1, Pure.pure, EStateM.pure, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at ran
      cases ran
      exact hs
  rintro _ rfl
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  wk_step

/-- Weakened `WalkLeakDetermined`: requires only `WalkRegsEq` instead of `UserContentRegsEq`. -/
def WalkLeakDeterminedWeak (Release : State → Prop) : Prop :=
  ∀ (s1 s2 : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    (ad1 ad2 : AddressDescriptor) (t1 t2 : State),
    Release s1 → Register.__tlb_enabled.get s1.regs = false → featureAt s1.regs .FEAT_RME = false →
    acc.el = EL0 →
    WalkRegsEq s1.regs s2.regs → s1.choiceState = s2.choiceState →
    s1.choiceOcc = s2.choiceOcc →
    AArch64_TranslateAddress va acc aligned size s1 = .ok ad1 t1 →
    AArch64_TranslateAddress va acc aligned size s2 = .ok ad2 t2 →
    (∀ pa ∈ (eventDelta s1 t1).flatMap readBytes, memOf s1 pa = memOf s2 pa) →
      ad1 = ad2 ∧ (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
        WalkRegsEq t1.regs t2.regs ∧ t1.choiceState = t2.choiceState ∧
        t1.choiceOcc = t2.choiceOcc ∧
        ∀ pa, memOf s1 pa = memOf s2 pa → memOf t1 pa = memOf t2 pa

/-- Transitivity bridge: weakens `walkLeak_of_releaseControls` from `UserContentRegsEq` to
    `WalkRegsEq` using single-run `translateAddress_walkCongr`. -/
theorem walkLeak_of_releaseControls_weak (release : State → Prop)
    (controls : ∀ s, release s →
      IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1) :
    WalkLeakDeterminedWeak release := by
  have hstrong := walkLeak_of_releaseControls release controls
  unfold WalkLeakDeterminedWeak
  intro s1 s2 va acc aligned size ad1 ad2 t1 t2 hrel htlb hrme hel hwregs hcs hocc hrun1 hrun2 hmem
  obtain ⟨hreg, hmde, hhde⟩ := controls s1 hrel
  have hs1 : TScope s1 := ⟨⟨htlb, hrme⟩, hreg, hmde, hhde⟩
  have hs2 : TScope s2 := tScope_transfer hwregs hs1
  let s2p : State := { s2 with regs := s1.regs }
  have hsame2 : SameNonReg s2 s2p := ⟨walkRegsEq_symm hwregs, rfl⟩
  obtain ⟨t2p, hrun2p, hsamet⟩ :=
    (translateAddress_walkCongr va acc aligned size hel).run s2 s2p t2 ad2 hs2 hsame2 hrun2
  have hmemp : ∀ pa ∈ (eventDelta s1 t1).flatMap readBytes, memOf s1 pa = memOf s2p pa := hmem
  obtain ⟨had, hev, hureg, hcs1, hocc1, hmem1⟩ :=
    hstrong s1 s2p va acc aligned size ad1 ad2 t1 t2p
      hrel htlb hrme hel (userContentRegsEq_refl s1.regs) hcs hocc hrun1 hrun2p hmemp
  have hev_eq : eventDelta s2 t2 = eventDelta s2p t2p := by
    have ht2 : t2.events = t2p.events := by
      have h := congrArg (fun st : State => st.events) hsamet.2
      exact h
    simp only [eventDelta, s2p, ht2]
  refine ⟨had, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hev, hev_eq]
  · exact walkRegsEq_trans (walkRegsEq_of_userContentRegsEq hureg) (walkRegsEq_symm hsamet.1)
  · have h : t2.choiceState = t2p.choiceState := by
      have h0 := congrArg (fun st : State => st.choiceState) hsamet.2; exact h0
    exact hcs1.trans h.symm
  · have h : t2.choiceOcc = t2p.choiceOcc := by
      have h0 := congrArg (fun st : State => st.choiceOcc) hsamet.2; exact h0
    exact hocc1.trans h.symm
  · intro pa hpa
    have h : memOf t2 pa = memOf t2p pa := by
      have h0 := congrArg (fun st : State => memOf st pa) hsamet.2; exact h0
    exact (hmem1 pa hpa).trans h.symm

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
