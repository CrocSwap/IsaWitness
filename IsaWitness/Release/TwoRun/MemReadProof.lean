/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SBridge
public import IsaWitness.Release.TwoRun.TablesPres
public import IsaWitness.ModelIface.Step.Export.TwoRunMemRead
public import IsaWitness.Forms.Interface.STwoRunE
import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.SveV1.Step

/-!
# `Release.TwoRun.MemReadProof`: aligned EL0 `Mem_read` discharge (D1678)

Discharges the call-scoped memory-read pairing (`Forms.TwoRun.sloadU_decode_pair_at`) for aligned
EL0 GPR data loads (`n ∈ {1, 2, 4, 8}`) covering **both** normal-return loads (backed non-MMIO
RAM) and translation-faulting loads (`AArch64_Abort` -> `.error (.User (.Error_ExceptionTaken ()))`
with equal `FaultRecord`, equal erased events, and preserved `pubMem` byte agreement), using
`ModelIface.Step.TwoRun.memRead_aligned_pair_both` and `Release.TwoRun.tablesPublic_applyUpdate`.

## Honest Claim Scope (Reviewer-2 WS3 MED-1a / MED-2)
* **Covered**: aligned (`isAligned va n = true`) EL0 GPR loads of width `n ∈ {1, 2, 4, 8}`
  (`LDR{,B,H,SB,SH,SW}` unsigned offset) in `Regime_EL20` (VHE host), both normal-return (backed
  non-MMIO RAM) and translation-faulting (`AArch64_Abort`), under:
  - `__tlb_enabled = false`, `MDSCR_EL1.MDE = 0`, `EDSCR.HDE = 0`, `FEAT_RME = false`,
    `SPESampleInFlight = false`, `MemPremises` (`FEAT_LSE2 = true`, `FEAT_MTE2 = false`,
    alignment checking off), uniform walk endianness (`eeUniform`), `TablesPublic pubMem`,
    and `DataAbortReady` (`CycleExecReady`, `EntryLivenessConfig`, `FEAT_TME = false`,
    `FEAT_NV2 = false`, `__ThisInstrEnc ≠ .__T16`).
* **Fault post-state note**: on Data Abort, `SPairAtE` asserts equal error
  `.User (.Error_ExceptionTaken ())`, equal erased events (including `.takeException (some fault)`
  with equal `FaultRecord`), and `FaultPostRel pubMem`
  (`∀ pa, pubMem pa → memOf t₁ pa = memOf t₂ pa`).
  Post-exception `choiceOcc` equality is omitted because `Exception*Agreement` is proved over
  `SameNonRegs`. `TwoRunStepFullP` (single-step + progress equivalence) is unweakened.
* **Outside this claim (OPEN)**: unaligned loads (`isAligned va n = false`), MMIO / unbacked RAM on
  normal-return translations, and `spAlignmentFault` (still carried by `hexc`).
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.Grades
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- `Leak.eraseValue` and `Grades.gradeEraseValue` are definitionally equal on every `Event`. -/
theorem eraseValue_eq_gradeEraseValue (e : Event) : eraseValue e = gradeEraseValue e := by
  cases e <;> rfl

/-- System-register baseline: all registers outside EL0 user content (and `SEE`) match `r₀`. -/
@[expose] noncomputable def SysBaseline (r₀ r : Regs) : Prop :=
  UserContentRegsEq (Register.SEE.set (Register.SEE.get r) r₀) r

/-- Fault post-state relation for `SPairAtE`: public memory bytes (`memOf`) still agree. -/
@[expose] def FaultPostRel (pubMem : Nat → Prop) (t₁ t₂ : State) : Prop :=
  ∀ pa, pubMem pa → memOf t₁ pa = memOf t₂ pa


/-- OPEN premise (WS4 MED-1 / O7): strengthening the Data Abort fault post-state from
`FaultPostRel pubMem` (public memory agreement) to full `SLow S` (including post-exception
`choiceOcc` equality across `AArch64_Abort`). Currently `Exception*Agreement` is proved over
`SameNonRegs`, which does not track `choiceOcc` across differing secret memory. -/
@[expose] def FaultSLowPair (S : SLab) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (pair : Bool) : Prop :=
  ∀ s₁ s₂ t₁ t₂ : State, SLow S s₁ s₂ →
    (if pair then Mem_read__1 va n acc true s₁ else Mem_read va n acc s₁) =
      .error (.User (.Error_ExceptionTaken ())) t₁ →
    (if pair then Mem_read__1 va n acc true s₂ else Mem_read va n acc s₂) =
      .error (.User (.Error_ExceptionTaken ())) t₂ →
    SLow S t₁ t₂

theorem faultPostRel_of_slow {pub : List Loc} {pubMem : Nat → Prop} {inv : Regs → Prop}
    {sinv : State → Prop} {t₁ t₂ : State}
    (h : SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv }, sinv⟩ t₁ t₂) :
    FaultPostRel pubMem t₁ t₂ :=
  fun _ hp => memOf_low h.1 hp

/-- State-level invariant carried across aligned EL0 loads: `TablesPublic pubMem`, `SysBaseline`,
and the release walk/memory/abort controls (all preserved by `choiceOcc`, `SEE.set`, `writeX64`,
and hardware AF/DBM `applyUpdate`). -/
structure LoadTableInv (r₀ : Regs) (pubMem : Nat → Prop) (s : State) : Prop where
  tables : TablesPublic pubMem s
  baseline : SysBaseline r₀ s.regs
  el20 : ∀ t : State, SysBaseline r₀ t.regs →
    Translate.runVal (TranslationRegime EL0) t = some .Regime_EL20
  mde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1
  hde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1
  tlbOff : Register.__tlb_enabled.get s.regs = false
  rmeOff : featureAt s.regs .FEAT_RME = false
  memPrem : ∀ t : State, SysBaseline r₀ t.regs → MemPremises t
  abortReady : ∀ t : State, SysBaseline r₀ t.regs → DataAbortReady t
  noSPE : Register.SPESampleInFlight.get s.regs = false
  eeUniform : ∀ va₁ va₂ c₁ c₂, cfgAt s va₁ = some c₁ → cfgAt s va₂ = some c₂ → c₁.ee = c₂.ee

/-- Per-load aligned in-scope domain predicate (covering **both** normal-return backed non-MMIO
RAM and translation faults, Reviewer-2 WS3 MED-1a): `isAligned va n = true`, `InScope`, and any
normal-return alternative targets backed non-MMIO RAM. Translation-fault alternatives are allowed
unconditionally. -/
-- DEPRECATED (vacuous: unconstrained `r`); use `AlignedInScopeAtP` in `TwoRunLoadDischargedP`.
def AlignedInScopeAt (va : BitVec 64) (n : Nat) (tag : Bool) (s : State) : Prop :=
  isAligned va n = true ∧
  ∀ (D : AccessDescriptor) (r : Regs),
    let acc := Mem.accGPR0 .MemOp_LOAD false false tag D r
    ∃ c, InScope s va acc c ∧
      ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)

/-! ## `SysBaseline` & `LoadTableInv` preservation lemmas -/

theorem userContentRegsEq_of_sysBaseline {r₀ r₁ r₂ : Regs}
    (h₁ : SysBaseline r₀ r₁) (h₂ : SysBaseline r₀ r₂)
    (hsee : Register.SEE.get r₁ = Register.SEE.get r₂) :
    UserContentRegsEq r₁ r₂ := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact userContentRegsEq_of_sysBaseline_pair h₁ h₂ hsee

theorem sysBaseline_see (r₀ r : Regs) (see : Int) (h : SysBaseline r₀ r) :
    SysBaseline r₀ (Register.SEE.set see r) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  unfold SysBaseline UserContentRegsEq at h ⊢
  have hget : Register.SEE.get (Register.SEE.set see r) = see := by
    simp [Register.SEE]
  rw [hget]
  have hset : Register.SEE.set see (Register.SEE.set (Register.SEE.get r) r₀) =
      Register.SEE.set see r₀ := by
    simp [Register.SEE]
  calc Register.SEE.set see r
      = Register.SEE.set see (userContentOf (Register.SEE.set (Register.SEE.get r) r₀) r) :=
          congrArg (Register.SEE.set see) h
    _ = userContentOf (Register.SEE.set see (Register.SEE.set (Register.SEE.get r) r₀))
          (Register.SEE.set see r) := (userContentOf_set_see _ _ _).symm
    _ = userContentOf (Register.SEE.set see r₀) (Register.SEE.set see r) := by rw [hset]

theorem sysBaseline_writeX64 (r₀ r : Regs) (Rt : BitVec 5) (v : BitVec 64)
    (h : SysBaseline r₀ r) :
    SysBaseline r₀ (Forms.AddSubShift.writeX64 Rt v r) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  unfold SysBaseline at h ⊢
  unfold Forms.AddSubShift.writeX64
  split
  · exact h
  · exact userContentRegsEq_set_gpr h Rt.toNat v

theorem cfgAt_eq_of_regs_eq {s t : State} (h : t.regs = s.regs) (va : BitVec 64) :
    cfgAt t va = cfgAt s va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  exact IsaWitness.Export.C2.cfgAtControlLocal s t va
    (fun l _ => by
      rw [h]
      exact hA.agree_of_frames (fp := []) (g := id) (fun _ => rfl) (fun _ hm => nomatch hm)
        s.regs l (List.mem_singleton_self l))

private theorem see_not_in_ctl : Loc.bInt .SEE ∉ ArchFacts.translationControlLocs := by
  decide

private theorem gpr_not_in_ctl (i : Fin 31) : Loc.gpr i ∉ ArchFacts.translationControlLocs := by
  revert i; decide

theorem cfgAt_set_see (s : State) (see : Int) (va : BitVec 64) :
    cfgAt { s with regs := Register.SEE.set see s.regs } va = cfgAt s va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  have hdisj : ∀ l ∈ ArchFacts.translationControlLocs,
      ∀ w ∈ Forms.Impl.BtiStep.seeFootprint, w.overlaps l = false := by
    intro l hl w hw
    simp only [Forms.Impl.BtiStep.seeFootprint, List.mem_singleton] at hw
    subst hw
    cases h : (Loc.bInt .SEE).overlaps l
    · rfl
    · exfalso
      rcases Forms.TwoRun.overlaps_eq h with he | ⟨_, he, _⟩ | ⟨_, he, _⟩
      · exact see_not_in_ctl (he ▸ hl)
      · cases he
      · cases he
  exact IsaWitness.Export.C2.cfgAtControlLocal s { s with regs := Register.SEE.set see s.regs } va
    (fun l hl => hA.agree_of_frames (Forms.Impl.BtiStep.see_frames see)
      (fun w hw => hdisj l hl w hw) s.regs l (List.mem_singleton_self l))

theorem cfgAt_writeX64 (s : State) (Rt : BitVec 5) (v : BitVec 64) (va : BitVec 64) :
    cfgAt { s with regs := Forms.AddSubShift.writeX64 Rt v s.regs } va = cfgAt s va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  have hdisj : ∀ l ∈ ArchFacts.translationControlLocs,
      ∀ w ∈ Forms.Impl.LdstKit.xFp Rt, w.overlaps l = false := fun l hl w hw =>
    Forms.TwoRun.xFp_misses (fun i e => gpr_not_in_ctl i (e ▸ hl)) w hw
  exact IsaWitness.Export.C2.cfgAtControlLocal s
    { s with regs := Forms.AddSubShift.writeX64 Rt v s.regs } va
    (fun l hl => hA.agree_of_frames (Forms.Impl.LdstKit.x_frames Rt v)
      (fun w hw => hdisj l hl w hw) s.regs l (List.mem_singleton_self l))

theorem loadTableInv_occIndep (r₀ : Regs) (pubMem : Nat → Prop) :
    SInvOccIndep (LoadTableInv r₀ pubMem) := by
  intro s f h
  refine ⟨?_, h.baseline, h.el20, h.mde, h.hde, h.tlbOff, h.rmeOff, h.memPrem, h.abortReady,
    h.noSPE, ?_⟩
  · intro va c acc hc a ha i hi
    exact h.tables va c acc
      ((cfgAt_eq_of_regs_eq (s := s) (t := { s with choiceOcc := f s.choiceOcc }) rfl va).symm.trans
        hc)
      a ha i hi
  · intro va₁ va₂ c₁ c₂ h₁ h₂
    exact h.eeUniform va₁ va₂ c₁ c₂
      ((cfgAt_eq_of_regs_eq (s := s) (t := { s with choiceOcc := f s.choiceOcc }) rfl
        va₁).symm.trans h₁)
      ((cfgAt_eq_of_regs_eq (s := s) (t := { s with choiceOcc := f s.choiceOcc }) rfl
        va₂).symm.trans h₂)

theorem loadTableInv_see (r₀ : Regs) (pubMem : Nat → Prop) (see : Int) (s : State)
    (h : LoadTableInv r₀ pubMem s) :
    LoadTableInv r₀ pubMem { s with regs := Register.SEE.set see s.regs } where
  tables := fun va c acc hc a ha i hi =>
    h.tables va c acc ((cfgAt_set_see s see va).symm.trans hc) a ha i hi
  baseline := sysBaseline_see r₀ s.regs see h.baseline
  el20 := h.el20
  mde := h.mde
  hde := h.hde
  tlbOff := h.tlbOff
  rmeOff := h.rmeOff
  memPrem := h.memPrem
  abortReady := h.abortReady
  noSPE := h.noSPE
  eeUniform := fun va₁ va₂ c₁ c₂ h₁ h₂ =>
    h.eeUniform va₁ va₂ c₁ c₂
      ((cfgAt_set_see s see va₁).symm.trans h₁)
      ((cfgAt_set_see s see va₂).symm.trans h₂)

private theorem sp_not_in_ctl : Loc.field .SP_EL0 ∉ ArchFacts.translationControlLocs := by
  decide

theorem sysBaseline_setSP (r₀ r : Regs) (v : BitVec 64) (h : SysBaseline r₀ r) :
    SysBaseline r₀ { r with SP_EL0 := v } := by
  unfold SysBaseline UserContentRegsEq at h ⊢
  have h1 := congrArg (fun q : Regs => { q with SP_EL0 := v }) h
  simpa [userContentOf, Register.SEE, Register.TPIDR_EL0, Register.TPIDR2_EL0,
    Register.SPSR_EL1, Register.SPSR_EL2] using h1

theorem cfgAt_setSP (s : State) (v : BitVec 64) (va : BitVec 64) :
    cfgAt { s with regs := { s.regs with SP_EL0 := v } } va = cfgAt s va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  have hfr : Footprint.Frames ([Loc.field .SP_EL0] : Footprint)
      (fun r : Regs => { r with SP_EL0 := v }) := Forms.Impl.LdstKit.sp_frames v
  have hdisj : ∀ l ∈ ArchFacts.translationControlLocs,
      ∀ w ∈ ([Loc.field .SP_EL0] : Footprint), w.overlaps l = false := by
    intro l hl w hw
    simp only [List.mem_singleton] at hw; subst hw
    cases h : (Loc.field .SP_EL0).overlaps l
    · rfl
    · exfalso
      rcases Forms.TwoRun.overlaps_eq h with he | ⟨_, he, _⟩ | ⟨_, he, _⟩
      · exact sp_not_in_ctl (he ▸ hl)
      · cases he
      · cases he
  exact IsaWitness.Export.C2.cfgAtControlLocal s { s with regs := { s.regs with SP_EL0 := v } } va
    (fun l hl => hA.agree_of_frames hfr (fun w hw => hdisj l hl w hw)
      s.regs l (List.mem_singleton_self l))

theorem loadTableInv_setSP (r₀ : Regs) (pubMem : Nat → Prop) (v : BitVec 64) (s : State)
    (h : LoadTableInv r₀ pubMem s) :
    LoadTableInv r₀ pubMem { s with regs := { s.regs with SP_EL0 := v } } where
  tables := fun va c acc hc a ha i hi =>
    h.tables va c acc ((cfgAt_setSP s v va).symm.trans hc) a ha i hi
  baseline := sysBaseline_setSP r₀ s.regs v h.baseline
  el20 := h.el20
  mde := h.mde
  hde := h.hde
  tlbOff := h.tlbOff
  rmeOff := h.rmeOff
  memPrem := h.memPrem
  abortReady := h.abortReady
  noSPE := h.noSPE
  eeUniform := fun va₁ va₂ c₁ c₂ h₁ h₂ =>
    h.eeUniform va₁ va₂ c₁ c₂
      ((cfgAt_setSP s v va₁).symm.trans h₁)
      ((cfgAt_setSP s v va₂).symm.trans h₂)

theorem loadTableInv_writeX64 (r₀ : Regs) (pubMem : Nat → Prop) (Rt : BitVec 5) (v : BitVec 64)
    (s : State) (h : LoadTableInv r₀ pubMem s) :
    LoadTableInv r₀ pubMem { s with regs := Forms.AddSubShift.writeX64 Rt v s.regs } where
  tables := fun va c acc hc a ha i hi =>
    h.tables va c acc ((cfgAt_writeX64 s Rt v va).symm.trans hc) a ha i hi
  baseline := sysBaseline_writeX64 r₀ s.regs Rt v h.baseline
  el20 := h.el20
  mde := by unfold Forms.AddSubShift.writeX64; split <;> exact h.mde
  hde := by unfold Forms.AddSubShift.writeX64; split <;> exact h.hde
  tlbOff := by unfold Forms.AddSubShift.writeX64; split <;> exact h.tlbOff
  rmeOff := by unfold Forms.AddSubShift.writeX64; split <;> exact h.rmeOff
  memPrem := h.memPrem
  abortReady := h.abortReady
  noSPE := by unfold Forms.AddSubShift.writeX64; split <;> exact h.noSPE
  eeUniform := fun va₁ va₂ c₁ c₂ h₁ h₂ =>
    h.eeUniform va₁ va₂ c₁ c₂
      ((cfgAt_writeX64 s Rt v va₁).symm.trans h₁)
      ((cfgAt_writeX64 s Rt v va₂).symm.trans h₂)

theorem loadTableInv_of_regs_mem_eq {r₀ : Regs} {pubMem : Nat → Prop} {s t : State}
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (h : LoadTableInv r₀ pubMem s) :
    LoadTableInv r₀ pubMem t where
  tables := fun va c acc hc a ha i hi =>
    h.tables va c acc ((cfgAt_eq_of_regs_eq hr va).symm.trans hc) a
      (by unfold memOf at ha ⊢; rw [← hm]; exact ha) i hi
  baseline := hr ▸ h.baseline
  el20 := h.el20
  mde := hr ▸ h.mde
  hde := hr ▸ h.hde
  tlbOff := hr ▸ h.tlbOff
  rmeOff := hr ▸ h.rmeOff
  memPrem := h.memPrem
  abortReady := h.abortReady
  noSPE := hr ▸ h.noSPE
  eeUniform := fun va₁ va₂ c₁ c₂ h₁ h₂ =>
    h.eeUniform va₁ va₂ c₁ c₂
      ((cfgAt_eq_of_regs_eq hr va₁).symm.trans h₁)
      ((cfgAt_eq_of_regs_eq hr va₂).symm.trans h₂)

theorem loadTableInv_applyUpdate {r₀ : Regs} {pubMem : Nat → Prop} {s : State}
    {va₀ : BitVec 64} {c₀ : Cfg} {acc₀ : Access} {alt : Alt}
    (hcfg : cfgAt s va₀ = some c₀)
    (halt : alt ∈ (translate c₀ (memOf s) acc₀ va₀).alts)
    (h : LoadTableInv r₀ pubMem s) :
    LoadTableInv r₀ pubMem { s with mem := applyUpdate c₀.ee s.mem alt.update } where
  tables := tablesPublic_applyUpdate halt (fun va c hc => h.eeUniform va va₀ c c₀ hc hcfg) h.tables
  baseline := h.baseline
  el20 := h.el20
  mde := h.mde
  hde := h.hde
  tlbOff := h.tlbOff
  rmeOff := h.rmeOff
  memPrem := h.memPrem
  abortReady := h.abortReady
  noSPE := h.noSPE
  eeUniform := fun va₁ va₂ c₁ c₂ h₁ h₂ =>
    h.eeUniform va₁ va₂ c₁ c₂
      ((cfgAt_with_mem s _ va₁).symm.trans h₁)
      ((cfgAt_with_mem s _ va₂).symm.trans h₂)

/-! ## `accGPR0` satisfies `DataLoadAcc` and `.AccessType_GPR` -/

theorem accGPR0_load_dataLoadAcc (tag : Bool) (D : AccessDescriptor) (r : Regs) :
    DataLoadAcc (Mem.accGPR0 .MemOp_LOAD false false tag D r) ∧
    (Mem.accGPR0 .MemOp_LOAD false false tag D r).acctype = .AccessType_GPR := by
  refine ⟨?_, rfl⟩
  exact ⟨Or.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

/-! ## Discharged `SPairAtE` for aligned EL0 GPR `Mem_read` (both normal and fault branches) -/

/-- Discharges `SPairAtE gradeEraseValue (FaultPostRel pubMem) S (fun _ _ => True)` for
`(Call.mem (Mem.Call.read va n acc)).run` on any `SLow S` pair in the aligned in-scope domain
(covering both normal-return backed RAM and translation faults), with ZERO open `MemReadPair`
premise. -/
theorem memRead_spairAtE_discharged {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {inv : Regs → Prop}
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub)
    (va : BitVec 64) (n : Nat) (tag : Bool)
    (hsize : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (acc : AccessDescriptor)
    (hacc : ∃ D r, acc = Mem.accGPR0 .MemOp_LOAD false false tag D r)
    {s₁ s₂ : State}
    (hs : SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv }, LoadTableInv r₀ pubMem⟩ s₁ s₂)
    (hb₁ : AlignedInScopeAt va n tag s₁) (hb₂ : AlignedInScopeAt va n tag s₂) :
    SPairAtE gradeEraseValue (FaultPostRel pubMem)
      ⟨{ pub := pub, pubMem := pubMem, inv := inv }, LoadTableInv r₀ pubMem⟩
      (fun _ _ => True)
      (Call.mem (Mem.Call.read va n acc)).run
      (Call.mem (Mem.Call.read va n acc)).run s₁ s₂ := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨D, r, rfl⟩ := hacc
  obtain ⟨hA, hgpr⟩ := accGPR0_load_dataLoadAcc tag D r
  have hseeEq : Register.SEE.get s₁.regs = Register.SEE.get s₂.regs := by
    have := congrArg (fun q : Regs => Register.SEE.get q) (hs.1.regs _ hsee)
    simpa [Loc.copy, Register.SEE] using this
  have huregs : UserContentRegsEq s₁.regs s₂.regs :=
    userContentRegsEq_of_sysBaseline hs.2.1.baseline hs.2.2.baseline hseeEq
  obtain ⟨c₁, I₁, hback₁⟩ := hb₁.2 D r
  obtain ⟨c₂, I₂, hback₂⟩ := hb₂.2 D r
  have hcfgEq : c₂ = c₁ := by
    have htr : cfgAt s₂ va = cfgAt s₁ va :=
      IsaWitness.Export.C2.cfgAtControlLocal s₁ s₂ va (fun l hl => hs.1.regs l (hctl l hl))
    rw [I₁.cfg, I₂.cfg] at htr
    exact Option.some.inj htr
  rw [hcfgEq] at I₂ hback₂
  have htrMemEq : translate c₁ (memOf s₂) (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r)
      true) va =
      translate c₁ (memOf s₁) (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va := by
    have htab := hs.2.1.tables va c₁
      (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) I₁.cfg
    exact readSetLocal c₁ _ va (memOf s₁) (memOf s₂) (fun a ha i hi => memOf_low hs.1 (htab a ha i
      hi))
  have hbackedOk : ∀ alt ∈ (translate c₁ (memOf s₁)
      (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c₁.ee s₁.mem alt.update).get? (pa + i)).isSome) ∧
        (∀ i < n, ((applyUpdate c₁.ee s₂.mem alt.update).get? (pa + i)).isSome) := by
    intro alt halt pa a g p hok
    obtain ⟨hmmio, hwrap, hpres₁⟩ := hback₁ alt halt pa a g p hok
    obtain ⟨_, _, hpres₂⟩ := hback₂ alt (by rw [htrMemEq]; exact halt) pa a g p hok
    exact ⟨hmmio, hwrap, hpres₁, hpres₂⟩
  rcases memRead_aligned_pair_both (hs.2.1.el20 s₁ hs.2.1.baseline) hs.2.1.mde hs.2.1.hde
      hs.2.1.tlbOff hs.2.1.rmeOff huregs hs.1.choice hs.1.occ hs.1.mem
      (hs.2.1.tables va c₁ _ I₁.cfg) I₁ I₂ hA hgpr
      (hs.2.1.memPrem s₁ hs.2.1.baseline) (hs.2.2.memPrem s₂ hs.2.2.baseline)
      (hs.2.1.abortReady s₁ hs.2.1.baseline) (hs.2.2.abortReady s₂ hs.2.2.baseline)
      hsize hb₁.1 hbackedOk with
    ⟨v₁, t₁, v₂, t₂, es₁, es₂, alt, hmr₁, hmr₂, hev₁, hev₂, heveq, hr₁, hr₂,
      hcs₁, hcs₂, hocc', halt, htm₁, htm₂⟩ |
    ⟨fault, t₁, t₂, es₁, es₂, _, _, hmr₁, hmr₂, hev₁, hev₂, heveq, _, _, _, _, hmp⟩
  · show SResRelE gradeEraseValue (FaultPostRel pubMem) _ (fun _ _ => True) s₁ s₂
      (Mem_read va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) s₁)
      (Mem_read va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) s₂)
    rw [hmr₁, hmr₂]
    refine ⟨trivial, ⟨es₁, es₂, hev₁, hev₂, ?_⟩,
      ⟨⟨hr₁ ▸ hr₂ ▸ hs.1.regs, hcs₁.trans (hs.1.choice.trans hcs₂.symm), hocc',
        fun pa hp => by rw [htm₁, htm₂]; exact applyUpdate_get?_agree hs.1.mem alt.update pa hp,
        hr₁ ▸ hs.1.inv, hr₂ ▸ hs.1.inv'⟩, ?_, ?_⟩⟩
    · have her : eraseValue = gradeEraseValue := funext eraseValue_eq_gradeEraseValue
      rw [← her]; exact heveq
    · exact loadTableInv_of_regs_mem_eq
        (s := { s₁ with mem := applyUpdate c₁.ee s₁.mem alt.update }) hr₁ htm₁
        (loadTableInv_applyUpdate I₁.cfg halt hs.2.1)
    · have halt₂ : alt ∈ (translate c₁ (memOf s₂)
          (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va).alts := by
        rw [htrMemEq]; exact halt
      exact loadTableInv_of_regs_mem_eq
        (s := { s₂ with mem := applyUpdate c₁.ee s₂.mem alt.update }) hr₂ htm₂
        (loadTableInv_applyUpdate I₂.cfg halt₂ hs.2.2)
  · show SResRelE gradeEraseValue (FaultPostRel pubMem) _ (fun _ _ => True) s₁ s₂
      (Mem_read va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) s₁)
      (Mem_read va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) s₂)
    rw [hmr₁, hmr₂]
    refine ⟨rfl, ⟨es₁ ++ [.takeException (some fault)], es₂ ++ [.takeException (some fault)],
      hev₁, hev₂, ?_⟩, fun pa hp => hmp pa (memOf_low hs.1 hp)⟩
    have her : eraseValue = gradeEraseValue := funext eraseValue_eq_gradeEraseValue
    simp only [List.map_append, List.map_cons, List.map_nil, ← her, heveq]

/-- Two sequential aligned EL0 GPR reads (`Mem_read va₁ n acc` then `Mem_read va₂ n acc`, used by
`LDPSW`): discharged from `memRead_pair_both` + `memRead_spairAtE_discharged`, preserving `regs`
between the first and second read so `haligned₂` applies to the post-first-read state. -/
theorem memRead_two_spairAtE_discharged {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {inv : Regs → Prop}
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub)
    (va₁ va₂ : BitVec 64) (n : Nat) (tag : Bool)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (acc : AccessDescriptor)
    (hacc : ∃ D r, acc = Mem.accGPR0 .MemOp_LOAD false false tag D r)
    {s₁ s₂ : State}
    (hs : SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv }, LoadTableInv r₀ pubMem⟩ s₁ s₂)
    (hb₁ : AlignedInScopeAt va₁ n tag s₁) (hb₂ : AlignedInScopeAt va₁ n tag s₂)
    (hc₂ : ∀ u : State, LoadTableInv r₀ pubMem u → u.regs = s₁.regs →
      AlignedInScopeAt va₂ n tag u)
    (hc₂' : ∀ u : State, LoadTableInv r₀ pubMem u → u.regs = s₂.regs →
      AlignedInScopeAt va₂ n tag u) :
    SPairAtE gradeEraseValue (FaultPostRel pubMem)
      ⟨{ pub := pub, pubMem := pubMem, inv := inv }, LoadTableInv r₀ pubMem⟩
      (fun _ _ => True)
      (do let d1 ← (Call.mem (Mem.Call.read va₁ n acc)).run
          let d2 ← (Call.mem (Mem.Call.read va₂ n acc)).run
          pure (d1, d2))
      (do let d1 ← (Call.mem (Mem.Call.read va₁ n acc)).run
          let d2 ← (Call.mem (Mem.Call.read va₂ n acc)).run
          pure (d1, d2)) s₁ s₂ := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨D, r, rfl⟩ := hacc
  obtain ⟨hA, hgpr⟩ := accGPR0_load_dataLoadAcc tag D r
  obtain ⟨c₁, I₁, hback₁⟩ := hb₁.2 D r
  obtain ⟨c₂, I₂, hback₂⟩ := hb₂.2 D r
  have hcfg : c₂ = c₁ := by
    have htr : cfgAt s₂ va₁ = cfgAt s₁ va₁ :=
      IsaWitness.Export.C2.cfgAtControlLocal s₁ s₂ va₁ (fun l hl => hs.1.regs l (hctl l hl))
    rw [I₁.cfg, I₂.cfg] at htr
    exact Option.some.inj htr
  rw [hcfg] at I₂ hback₂
  have hseeEq : Register.SEE.get s₁.regs = Register.SEE.get s₂.regs := by
    have := congrArg (fun q : Regs => Register.SEE.get q) (hs.1.regs _ hsee)
    simpa [Loc.copy, Register.SEE] using this
  have huregs : UserContentRegsEq s₁.regs s₂.regs :=
    userContentRegsEq_of_sysBaseline hs.2.1.baseline hs.2.2.baseline hseeEq
  have htrMemEq : translate c₁ (memOf s₂)
      (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va₁ =
      translate c₁ (memOf s₁)
        (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va₁ := by
    have htab := hs.2.1.tables va₁ c₁
      (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) I₁.cfg
    exact readSetLocal c₁ _ va₁ (memOf s₁) (memOf s₂)
      (fun a ha i hi => memOf_low hs.1 (htab a ha i hi))
  have hbackedOk : ∀ alt ∈ (translate c₁ (memOf s₁)
      (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va₁).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c₁.ee s₁.mem alt.update).get? (pa + i)).isSome) ∧
        (∀ i < n, ((applyUpdate c₁.ee s₂.mem alt.update).get? (pa + i)).isSome) := by
    intro alt halt pa a g p hok
    obtain ⟨hmmio, hwrap, hpres₁⟩ := hback₁ alt halt pa a g p hok
    obtain ⟨_, _, hpres₂⟩ := hback₂ alt (by rw [htrMemEq]; exact halt) pa a g p hok
    exact ⟨hmmio, hwrap, hpres₁, hpres₂⟩
  have hpair := memRead_aligned_pair_both (hs.2.1.el20 s₁ hs.2.1.baseline) hs.2.1.mde hs.2.1.hde
    hs.2.1.tlbOff hs.2.1.rmeOff huregs hs.1.choice hs.1.occ hs.1.mem
    (hs.2.1.tables va₁ c₁ _ I₁.cfg) I₁ I₂ hA hgpr
    (hs.2.1.memPrem s₁ hs.2.1.baseline) (hs.2.2.memPrem s₂ hs.2.2.baseline)
    (hs.2.1.abortReady s₁ hs.2.1.baseline) (hs.2.2.abortReady s₂ hs.2.2.baseline)
    hn hb₁.1 hbackedOk
  have her : eraseValue = gradeEraseValue := funext eraseValue_eq_gradeEraseValue
  rcases hpair with
    ⟨v₁, t₁, v₂, t₂, es₁, es₂, alt, hmr₁, hmr₂, hev₁, hev₂, heveq, hr₁, hr₂,
      hcs₁, hcs₂, hocc', halt, htm₁, htm₂⟩ |
    ⟨fault, t₁, t₂, es₁, es₂, _, _, hmr₁, hmr₂, hev₁, hev₂, heveq, _, _, _, _, hmp⟩
  · have hlt₁ : LoadTableInv r₀ pubMem t₁ :=
      loadTableInv_of_regs_mem_eq
        (s := { s₁ with mem := applyUpdate c₁.ee s₁.mem alt.update }) hr₁ htm₁
        (loadTableInv_applyUpdate I₁.cfg halt hs.2.1)
    have halt₂ : alt ∈ (translate c₁ (memOf s₂)
        (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va₁).alts := by
      rw [htrMemEq]; exact halt
    have hlt₂ : LoadTableInv r₀ pubMem t₂ :=
      loadTableInv_of_regs_mem_eq
        (s := { s₂ with mem := applyUpdate c₁.ee s₂.mem alt.update }) hr₂ htm₂
        (loadTableInv_applyUpdate I₂.cfg halt₂ hs.2.2)
    have ht : SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv }, LoadTableInv r₀ pubMem⟩ t₁ t₂ :=
      ⟨⟨hr₁ ▸ hr₂ ▸ hs.1.regs, hcs₁.trans (hs.1.choice.trans hcs₂.symm), hocc',
        fun pa hp => by rw [htm₁, htm₂]; exact applyUpdate_get?_agree hs.1.mem alt.update pa hp,
        hr₁ ▸ hs.1.inv, hr₂ ▸ hs.1.inv'⟩, hlt₁, hlt₂⟩
    have hstep1 : SResRelE gradeEraseValue (FaultPostRel pubMem)
        ⟨{ pub := pub, pubMem := pubMem, inv := inv }, LoadTableInv r₀ pubMem⟩
        (fun _ _ => True) s₁ s₂
        ((Call.mem (Mem.Call.read va₁ n (Mem.accGPR0 .MemOp_LOAD false false tag D r))).run s₁)
        ((Call.mem (Mem.Call.read va₁ n
          (Mem.accGPR0 .MemOp_LOAD false false tag D r))).run s₂) := by
      show SResRelE gradeEraseValue (FaultPostRel pubMem) _ (fun _ _ => True) s₁ s₂
        (Mem_read va₁ n (Mem.accGPR0 .MemOp_LOAD false false tag D r) s₁)
        (Mem_read va₁ n (Mem.accGPR0 .MemOp_LOAD false false tag D r) s₂)
      rw [hmr₁, hmr₂]
      exact ⟨trivial, ⟨es₁, es₂, hev₁, hev₂, by rw [← her]; exact heveq⟩, ht⟩
    have hstep2 := memRead_spairAtE_discharged hctl hsee va₂ n tag hn
      (Mem.accGPR0 .MemOp_LOAD false false tag D r) ⟨D, r, rfl⟩ ht
      (hc₂ t₁ hlt₁ hr₁) (hc₂' t₂ hlt₂ hr₂)
    unfold SPairAtE at hstep2 ⊢
    change SResRelE _ _ _ _ s₁ s₂
      (EStateM.bind ((Call.mem (Mem.Call.read va₁ n _)).run)
        (fun d1 => EStateM.bind ((Call.mem (Mem.Call.read va₂ n _)).run)
          (fun d2 => pure (d1, d2))) s₁)
      (EStateM.bind ((Call.mem (Mem.Call.read va₁ n _)).run)
        (fun d1 => EStateM.bind ((Call.mem (Mem.Call.read va₂ n _)).run)
          (fun d2 => pure (d1, d2))) s₂)
    have hbind₁ : ((Call.mem (Mem.Call.read va₁ n
        (Mem.accGPR0 .MemOp_LOAD false false tag D r))).run s₁) = .ok v₁ t₁ := hmr₁
    have hbind₂ : ((Call.mem (Mem.Call.read va₁ n
        (Mem.accGPR0 .MemOp_LOAD false false tag D r))).run s₂) = .ok v₂ t₂ := hmr₂
    simp only [EStateM.bind, hbind₁, hbind₂]
    exact SResRelE.prefix ⟨es₁, es₂, hev₁, hev₂, by rw [← her]; exact heveq⟩
      (SPairAtE.bind hstep2 (fun _ _ u₁ u₂ _ hu => ⟨trivial, SameObs.nil rfl rfl, hu⟩))
  · show SResRelE gradeEraseValue (FaultPostRel pubMem) _ (fun _ _ => True) s₁ s₂
      (EStateM.bind (Mem_read va₁ n (Mem.accGPR0 .MemOp_LOAD false false tag D r)) _ s₁)
      (EStateM.bind (Mem_read va₁ n (Mem.accGPR0 .MemOp_LOAD false false tag D r)) _ s₂)
    simp only [EStateM.bind, hmr₁, hmr₂]
    refine ⟨rfl, ⟨es₁ ++ [.takeException (some fault)], es₂ ++ [.takeException (some fault)],
      hev₁, hev₂, ?_⟩, fun pa hp => hmp pa (memOf_low hs.1 hp)⟩
    simp only [List.map_append, List.map_cons, List.map_nil, ← her, heveq]

/-! ## Non-vacuity witness: distinct secret in `X0` -/

/-- Concrete non-vacuity witness: for any state `s` satisfying `NoBti s.regs ∧ LoadTableInv s.regs
pubMem s`, changing secret register `X0` (not in `pub`) produces a distinct state `s'` (`s'.regs ≠
s.regs`) with `SLow ⟨aluLab pub pubMem, LoadTableInv s.regs pubMem⟩ s s'`. -/
theorem loadTableInv_distinct_secret_witness {pub : List Loc} {pubMem : Nat → Prop}
    (hx0 : Loc.gpr ⟨0, by omega⟩ ∉ pub)
    (s : State) (hbti : NoBti s.regs) (hlt : LoadTableInv s.regs pubMem s) :
    ∃ s' : State, s'.regs ≠ s.regs ∧
      SLow ⟨aluLab pub pubMem, LoadTableInv s.regs pubMem⟩ s s' := by
  let v' : BitVec 64 := s.regs.gpr[0] ^^^ 1#64
  let r' : Regs := Forms.AddSubShift.writeX64 0#5 v' s.regs
  let s' : State := { s with regs := r' }
  have hvne : v' ≠ s.regs.gpr[0] := by
    intro h
    have h0 := congrArg (fun b : BitVec 64 => b.getLsbD 0) h
    simp only [v', BitVec.getLsbD_xor] at h0
    cases s.regs.gpr[0].getLsbD 0 <;> simp at h0
  have hne : s'.regs ≠ s.regs := by
    intro h
    have h0 := congrArg (fun q : Regs => q.gpr[0]) h
    simp only [s', r', Forms.AddSubShift.writeX64] at h0
    exact hvne (by simpa using h0)
  have hfr : (Forms.Impl.LdstKit.xFp 0#5).Frames (Forms.AddSubShift.writeX64 0#5 v') :=
    Forms.Impl.LdstKit.x_frames 0#5 v'
  have hdisj : ∀ l ∈ pub, ∀ w ∈ Forms.Impl.LdstKit.xFp 0#5, w.overlaps l = false := by
    intro l hl w hw
    have hweq : w = Loc.gpr ⟨0, by omega⟩ := by
      have : Forms.Impl.LdstKit.xFp 0#5 = [Loc.gpr ⟨0, by omega⟩] := by decide
      rw [this, List.mem_singleton] at hw
      exact hw
    subst hweq
    cases h : (Loc.gpr ⟨0, by omega⟩).overlaps l
    · rfl
    · exfalso
      rcases Forms.TwoRun.overlaps_eq h with he | ⟨_, he, _⟩ | ⟨_, he, _⟩
      · exact hx0 (he ▸ hl)
      · cases he
      · cases he
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  have hregs : Agree pub s.regs s'.regs := fun l hl =>
    hA.agree_of_frames hfr (fun w hw => hdisj l hl w hw) s.regs l (List.mem_singleton_self l)
  have hbti' : NoBti s'.regs := by
    have hxb : ∀ w ∈ Forms.Impl.LdstKit.xFp 0#5, ∀ l ∈ Forms.Impl.BtiStep.btiReads,
        w.overlaps l = false := by decide
    exact Forms.TwoRun.noBti_frames hfr hxb hbti
  have hlt' : LoadTableInv s.regs pubMem s' :=
    loadTableInv_writeX64 s.regs pubMem 0#5 v' s hlt
  exact ⟨s', hne, ⟨⟨hregs, rfl, rfl, fun _ _ => rfl, hbti, hbti'⟩, hlt, hlt'⟩⟩

end IsaWitness.Release.TwoRun
