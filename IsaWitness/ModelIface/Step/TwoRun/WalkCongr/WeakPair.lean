/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Translate
public import IsaWitness.ModelIface.Step.TwoRun.FetchPair
public import IsaWitness.ModelIface.Step.Shims

/-!
# Walk Congruence (b) W7 — Weakened Two-Run Pair & Register-Preservation Helpers

Provides:
- `translateAddress_ok_transfer`: shape agreement for identical non-register state (`SameNonReg`,
  including identical memory; CT-memory shape agreement under differing secret memory remains
  open / tracked with `tworun` StepPair lockstep).
- `translateAddress_pair_weak`: direct drop-in replacement for `walkLeak_of_releaseControls`
  requiring only `WalkRegsEq s1.regs s2.regs` instead of `UserContentRegsEq`.
- `congrGenMpamIfetch` / `congrCreateAccDescIFetch`: `WalkCongr` for instruction-fetch descriptor
  creation (`NewAccDesc .AccessType_IFETCH`).
- `WalkRegsEq` preservation helpers (`walkRegsEq_set_gpr`, `walkRegsEq_set_btype`,
  `walkRegsEq_set_step`, `walkRegsEq_fetchInstrRegs_none`, `walkRegsEq_of_sysBaseline_pair`)
  so `tworun` can drop `CC-TR-SYSREGEQ` without touching `ArmFull.Regs` internals.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Translate IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false

/-- O12: `AArch64_TranslateAddress` shape agreement under `pubMem`-only memory agreement
    (tables public; secret memory outside `pubMem` may differ arbitrarily). -/
theorem translateAddress_ok_transfer_pubMem
    {pubMem : Nat → Prop} {s1 s2 t1 : State} {va : BitVec 64} {acc : AccessDescriptor}
    {aligned : Bool} {size : Int} {ad : AddressDescriptor}
    (hs1 : TScope s1) (hel : acc.el = EL0) (hsame : SamePub pubMem s1 s2)
    (hrun1 : AArch64_TranslateAddress va acc aligned size s1 = .ok ad t1)
    (hreads : ∀ pa ∈ (eventDelta s1 t1).flatMap readBytes, pubMem pa) :
    ∃ t2, AArch64_TranslateAddress va acc aligned size s2 = .ok ad t2 ∧ SamePub pubMem t1 t2 :=
  (translateAddress_walkCongr va acc aligned size hel).run pubMem s1 s2 t1 ad hs1 hsame hrun1 hreads

/-- Symmetry of `SamePub pubMem`. -/
theorem samePub_symm {pubMem : Nat → Prop} {s1 s2 : State} (h : SamePub pubMem s1 s2) :
    SamePub pubMem s2 s1 :=
  ⟨walkRegsEq_symm h.regs, h.choiceState.symm, h.choiceOcc.symm, h.tags.symm,
   h.cycleCount.symm, h.sailOutput.symm, h.events.symm, fun pa hpa => (h.mem pa hpa).symm⟩

/-- Two-sided O12 shape agreement for `AArch64_TranslateAddress` under `pubMem`-only memory
    agreement (`SamePub pubMem s1 s2` + `TScope` on both states). -/
theorem translateAddress_shape_iff_pubMem
    {pubMem : Nat → Prop} {s1 s2 : State} {va : BitVec 64} {acc : AccessDescriptor}
    {aligned : Bool} {size : Int} {ad : AddressDescriptor}
    (hs1 : TScope s1) (hs2 : TScope s2) (hel : acc.el = EL0) (hsame : SamePub pubMem s1 s2)
    (hreads1 : ∀ t1, AArch64_TranslateAddress va acc aligned size s1 = .ok ad t1 →
      ∀ pa ∈ (eventDelta s1 t1).flatMap readBytes, pubMem pa)
    (hreads2 : ∀ t2, AArch64_TranslateAddress va acc aligned size s2 = .ok ad t2 →
      ∀ pa ∈ (eventDelta s2 t2).flatMap readBytes, pubMem pa) :
    (∃ t1, AArch64_TranslateAddress va acc aligned size s1 = .ok ad t1) ↔
    (∃ t2, AArch64_TranslateAddress va acc aligned size s2 = .ok ad t2) :=
  ⟨fun ⟨t1, h1⟩ =>
      let ⟨t2, h2, _⟩ := translateAddress_ok_transfer_pubMem hs1 hel hsame h1 (hreads1 t1 h1)
      ⟨t2, h2⟩,
   fun ⟨t2, h2⟩ =>
      let ⟨t1, h1, _⟩ :=
        translateAddress_ok_transfer_pubMem hs2 hel (samePub_symm hsame) h2 (hreads2 t2 h2)
      ⟨t1, h1⟩⟩

/-- Shape agreement for identical non-register state (`SameNonReg`, including memory). -/
theorem translateAddress_ok_transfer
    {s1 s2 t1 : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int}
    {ad : AddressDescriptor}
    (hs1 : TScope s1) (hel : acc.el = EL0) (hsame : SameNonReg s1 s2)
    (hrun1 : AArch64_TranslateAddress va acc aligned size s1 = .ok ad t1) :
    ∃ t2, AArch64_TranslateAddress va acc aligned size s2 = .ok ad t2 ∧
      SamePub (fun _ => True) t1 t2 :=
  translateAddress_ok_transfer_pubMem hs1 hel (samePub_of_sameNonReg hsame) hrun1
    (fun _ _ => trivial)

/-- Direct drop-in two-run translation pair requiring only `WalkRegsEq` (not `UserContentRegsEq -/
theorem translateAddress_pair_weak
    {s1 s2 t1 t2 : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int}
    {ad1 ad2 : AddressDescriptor}
    (hreg : runVal (TranslationRegime EL0) s1 = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s1.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s1.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s1.regs = false)
    (hrme : featureAt s1.regs .FEAT_RME = false)
    (hel : acc.el = EL0)
    (hwregs : WalkRegsEq s1.regs s2.regs)
    (hcs : s1.choiceState = s2.choiceState)
    (hocc : s1.choiceOcc = s2.choiceOcc)
    (hrun1 : AArch64_TranslateAddress va acc aligned size s1 = .ok ad1 t1)
    (hrun2 : AArch64_TranslateAddress va acc aligned size s2 = .ok ad2 t2)
    (hmem : ∀ pa ∈ (eventDelta s1 t1).flatMap readBytes, memOf s1 pa = memOf s2 pa) :
    ad1 = ad2 ∧ (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      WalkRegsEq t1.regs t2.regs ∧ t1.choiceState = t2.choiceState ∧
      t1.choiceOcc = t2.choiceOcc ∧
      ∀ pa, memOf s1 pa = memOf s2 pa → memOf t1 pa = memOf t2 pa :=
  walkLeak_of_releaseControls_weak
    (fun s => runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (fun _ h => h)
    s1 s2 va acc aligned size ad1 ad2 t1 t2
    ⟨hreg, hmde, hhde⟩ htlb hrme hel hwregs hcs hocc hrun1 hrun2 hmem

/-- `WalkCongr` for `GenMPAMatEL .AccessType_IFETCH`. -/
theorem congrGenMpamIfetch (el : BitVec 2) :
    WalkCongr (_root_.ArmFull.Functions.GenMPAMatEL .AccessType_IFETCH el) := by
  unfold _root_.ArmFull.Functions.GenMPAMatEL
  refine congrRunE (congrBindE ?_ (fun _ => ?_))
  · exact congrBindE (congrLiftE (congrOccLabel 768))
      (fun label => congrLiftE (congrUnknownVector label 2))
  · refine congrBindE (congrLiftE (WalkCongrLeaf.ArmFull.Functions.SecurityStateAtEL el)) ?_
    intro security
    dsimp only
    walk_congr_step
    · change WalkCongrE (do
        let p ← liftM (ArmFull.readReg Register.PSTATE)
        liftM (_root_.ArmFull.Functions.ELFromM32 p.M) : SailME MPAMinfo (Bool × BitVec 2))
      refine congrPstateBindE (fun _ => rfl) fun p => ?_
      exact congrLiftE (WalkCongrLeaf.ArmFull.Functions.ELFromM32 p.M)
    · exact congrExceptCont _ _ (fun _ => congrPureE _)
    · exact congrPureE _
    · refine congrExceptCont _ _ ?_
      intro pair
      walk_congr_step

/-- `WalkCongr` for `CreateAccDescIFetch ()`. -/
theorem congrCreateAccDescIFetch : WalkCongr (CreateAccDescIFetch ()) :=
  congrNewDescriptorFromQueries .AccessType_IFETCH
    WalkCongrLeaf.ArmFull.Functions.SecurityStateAtEL
    (congrCurrentMPAM .AccessType_IFETCH congrGenMpamIfetch)

/-! ## `WalkRegsEq` preservation helpers for two-run callers -/

theorem walkRegsEq_set_gpr {r1 r2 : Regs} (h : WalkRegsEq r1 r2) (i : Nat) (v : BitVec 64) :
    WalkRegsEq r1 { r2 with gpr := r2.gpr.setIfInBounds i v } :=
  ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, h.b32, h.b2,
   h.bInt, h.bBool, h.bVecBool32, h.bOptIrq, h.bSignal⟩

theorem walkRegsEq_set_btype {r1 r2 : Regs} (h : WalkRegsEq r1 r2) (b : Bool) :
    WalkRegsEq (Register.BTypeCompatible.set b r1) (Register.BTypeCompatible.set b r2) :=
  ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, h.b32, h.b2,
   h.bInt, h.bBool, h.bVecBool32, h.bOptIrq, h.bSignal⟩

theorem walkRegsEq_set_step {r1 r2 : Regs} (h : WalkRegsEq r1 r2) (b : Bool) :
    WalkRegsEq (Register.__InstructionStep.set b r1) (Register.__InstructionStep.set b r2) := by
  refine ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, h.b32, h.b2,
    h.bInt, ?_, h.bVecBool32, h.bOptIrq, h.bSignal⟩
  intro reg hreg
  have hne : reg ≠ .__InstructionStep := fun e => by subst e; cases hreg
  simpa only [Register.__InstructionStep, Regs.ref_Bool, RegMap.set, hne, ite_false] using
    h.bBool reg hreg

theorem walkRegsEq_fetchInstrRegs_none {r1 r2 : Regs} (h : WalkRegsEq r1 r2) :
    WalkRegsEq (fetchInstrRegs r1 none) (fetchInstrRegs r2 none) :=
  walkRegsEq_set_step (walkRegsEq_set_btype h false) false

theorem walkRegsEq_of_sysBaseline_pair {r0 r1 r2 : Regs}
    (h1 : WalkRegsEq (Register.SEE.set (Register.SEE.get r1) r0) r1)
    (h2 : WalkRegsEq (Register.SEE.set (Register.SEE.get r2) r0) r2)
    (hsee : Register.SEE.get r1 = Register.SEE.get r2) :
    WalkRegsEq r1 r2 := by
  rw [hsee] at h1
  exact walkRegsEq_trans (walkRegsEq_symm h1) h2


theorem walkRegsEq_set_igp {r1 r2 : Regs} (h : WalkRegsEq r1 r2) (b : Bool) :
    WalkRegsEq (Register.InGuardedPage.set b r1) (Register.InGuardedPage.set b r2) := by
  refine ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, h.b32, h.b2,
    h.bInt, ?_, h.bVecBool32, h.bOptIrq, h.bSignal⟩
  intro reg hreg
  by_cases hne : reg = .InGuardedPage
  · subst hne; simp [Register.InGuardedPage, Regs.ref_Bool, RegMap.set]
  · simpa only [Register.InGuardedPage, Regs.ref_Bool, RegMap.set, hne, ite_false] using
      h.bBool reg hreg

/-- `fetchInstrRegs` preserves `WalkRegsEq` for any `gp : Option Bool`. -/
theorem walkRegsEq_fetchInstrRegs {r1 r2 : Regs} (h : WalkRegsEq r1 r2) (gp : Option Bool) :
    WalkRegsEq (fetchInstrRegs r1 gp) (fetchInstrRegs r2 gp) := by
  unfold fetchInstrRegs
  have h1 := walkRegsEq_set_step (walkRegsEq_set_btype h false) false
  cases gp with
  | none => exact h1
  | some b => exact walkRegsEq_set_igp h1 b

/-- Any `WalkCongr` query has equal `runVal` on `SamePub (fun _ => True)` states. -/
theorem runVal_eq_of_walkCongr {α : Type} {m : SailM α} (hm : WalkCongr m)
    {s1 s2 : State} (hs : SamePub (fun _ => True) s1 s2) :
    runVal m s1 = runVal m s2 := by
  unfold runVal
  cases h1 : m s1 with
  | ok v t1 =>
    obtain ⟨t2, h2, _⟩ := hm.run (fun _ => True) s1 s2 t1 v trivial hs h1 (fun _ _ => trivial)
    rw [h2]
  | error e1 t1 =>
    cases h2 : m s2 with
    | ok v t2 =>
      obtain ⟨t1', h1', _⟩ :=
        hm.run (fun _ => True) s2 s1 t2 v trivial (samePub_symm hs) h2 (fun _ _ => trivial)
      rw [h1] at h1'; cases h1'
    | error e2 t2 => rfl

private theorem congrHaveS1TG (tg : TGx) : WalkCongr (AArch64_HaveS1TG tg) := by
  cases tg <;> (
    simp only [AArch64_HaveS1TG, __IMPDEF_boolean, ImpDefBool, String.reduceBEq,
      Bool.false_eq_true, ↓reduceIte]
    exact congrPure _)

private theorem congrContigFault :
    WalkCongr (__IMPDEF_boolean "Translation fault on misprogrammed contiguous bit") := by
  simp only [__IMPDEF_boolean, ImpDefBool, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact congrPure _

/-- `cfgAt` depends only on `WalkRegsEq`: two states with `WalkRegsEq s1.regs s2.regs` have
identical `cfgAt s1 va = cfgAt s2 va` (for arbitrary memory, events, and choice counters). -/
theorem cfgAt_eq_of_walkRegsEq {s1 s2 : State} (hw : WalkRegsEq s1.regs s2.regs)
    (va : BitVec 64) : cfgAt s1 va = cfgAt s2 va := by
  let sMid : State := { s1 with regs := s2.regs }
  have hmid : cfgAt sMid va = cfgAt s2 va :=
    IsaWitness.Std.Translate.Proof.cfgAt_regs_only s2 sMid va rfl
  rw [← hmid]
  have hs : SamePub (fun _ => True) s1 sMid := samePub_of_sameNonReg ⟨hw, rfl⟩
  have hrv := fun {α : Type} {m : SailM α} (hm : WalkCongr m) => runVal_eq_of_walkCongr hm hs
  have tlb : Register.__tlb_enabled.get s1.regs = Register.__tlb_enabled.get sMid.regs :=
    hw.bBool .__tlb_enabled (by decide)
  have tcr1 : Register.TCR_EL1.get s1.regs = Register.TCR_EL1.get sMid.regs :=
    hw.b64 .TCR_EL1 (by decide)
  have tcr2 : Register.TCR_EL2.get s1.regs = Register.TCR_EL2.get sMid.regs :=
    hw.b64 .TCR_EL2 (by decide)
  have e_s1en : ∀ r, runVal (AArch64_S1Enabled r .AccessType_GPR) s1 =
      runVal (AArch64_S1Enabled r .AccessType_GPR) sMid :=
    fun r => hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_S1Enabled r .AccessType_GPR)
  have e_el2 : runVal (EL2Enabled ()) s1 = runVal (EL2Enabled ()) sMid :=
    hrv (WalkCongrLeaf.ArmFull.Functions.EL2Enabled ())
  have e_rme : runVal (HaveRME ()) s1 = runVal (HaveRME ()) sMid :=
    hrv (WalkCongrLeaf.ArmFull.Functions.HaveRME ())
  have e_wp : ∀ r, runVal (AArch64_GetS1TTWParams r .SS_NonSecure va) s1 =
      runVal (AArch64_GetS1TTWParams r .SS_NonSecure va) sMid :=
    fun r => hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_GetS1TTWParams r .SS_NonSecure va)
  have e_tg : ∀ tg, runVal (AArch64_HaveS1TG tg) s1 = runVal (AArch64_HaveS1TG tg) sMid :=
    fun tg => hrv (congrHaveS1TG tg)
  have e_poe : ∀ r b, runVal (AArch64_S1E0POEnabled r b) s1 =
      runVal (AArch64_S1E0POEnabled r b) sMid :=
    fun r b => hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_S1E0POEnabled r b)
  have e_min : ∀ r d ds g, runVal (AArch64_S1MinTxSZ r d ds g) s1 =
      runVal (AArch64_S1MinTxSZ r d ds g) sMid :=
    fun r d ds g => hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_S1MinTxSZ r d ds g)
  have e_max : ∀ g, runVal (AArch64_MaxTxSZ g) s1 = runVal (AArch64_MaxTxSZ g) sMid :=
    fun g => hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_MaxTxSZ g)
  have e_res : ∀ a, runVal (S1ConstrainUnpredictableRESMAIR a true) s1 =
      runVal (S1ConstrainUnpredictableRESMAIR a true) sMid :=
    fun a => hrv (WalkCongrLeaf.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR a true)
  have e_epd : ∀ r, runVal (AArch64_S1EPD r va) s1 = runVal (AArch64_S1EPD r va) sMid :=
    fun r => hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_S1EPD r va)
  have e_tt : ∀ r, runVal (AArch64_S1TTBR r va) s1 = runVal (AArch64_S1TTBR r va) sMid :=
    fun r => hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_S1TTBR r va)
  have e_lpa : runVal (Have52BitPAExt ()) s1 = runVal (Have52BitPAExt ()) sMid :=
    hrv (WalkCongrLeaf.ArmFull.Functions.Have52BitPAExt ())
  have e_pamax : runVal (AArch64_PAMax ()) s1 = runVal (AArch64_PAMax ()) sMid :=
    hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_PAMax ())
  have e_pas : ∀ a p g, runVal (AArch64_PhysicalAddressSize a p g) s1 =
      runVal (AArch64_PhysicalAddressSize a p g) sMid :=
    fun a p g => hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_PhysicalAddressSize a p g)
  have e_dc : ∀ r, runVal (AArch64_S1DCacheEnabled r) s1 =
      runVal (AArch64_S1DCacheEnabled r) sMid :=
    fun r => hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_S1DCacheEnabled r)
  have e_ic : ∀ r, runVal (AArch64_S1ICacheEnabled r) s1 =
      runVal (AArch64_S1ICacheEnabled r) sMid :=
    fun r => hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_S1ICacheEnabled r)
  have e_imp : runVal (__IMPDEF_boolean "Translation fault on misprogrammed contiguous bit") s1 =
      runVal (__IMPDEF_boolean "Translation fault on misprogrammed contiguous bit") sMid :=
    hrv congrContigFault
  have e_nt : ∀ x : BitVec 64, runVal (AArch64_BlocknTFaults 0#1 x) s1 =
      runVal (AArch64_BlocknTFaults 0#1 x) sMid :=
    fun x => hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_BlocknTFaults 0#1 x)
  unfold cfgAt
  rw [hrv (WalkCongrLeaf.ArmFull.Functions.TranslationRegime EL0)]
  cases runVal (TranslationRegime EL0) sMid with
  | none => dsimp only [Bind.bind, Option.bind]
  | some r =>
    dsimp only [Bind.bind, Option.bind]
    simp only [e_s1en, e_el2, e_rme, e_tg, e_poe, e_min, e_max, e_res, e_epd, e_lpa, e_pamax,
      e_pas, e_dc, e_ic, e_imp, e_nt, e_wp, e_tt, tlb, tcr1, tcr2]

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
