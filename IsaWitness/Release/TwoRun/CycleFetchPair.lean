/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleFetchAt
public import IsaWitness.Release.TwoRun.MemReadProof
public import IsaWitness.ModelIface.Step.Export.TwoRunFetch
public import IsaWitness.Release.Export.SveV1.Step

/-!
# `Release.TwoRun.CycleFetchPair`: discharge of `SFetchPairAt` (D1678 b1)

Discharges `tworun`'s narrowed cycle fetch premise `SFetchPairAt eraseValue S S S (fun _ => True)`
(and its `gradeEraseValue` twin) for AArch64 EL0 normal-return instruction fetch on backed public
code memory under `TablesPublic S.lab.pubMem`, `UserContentRegsEq`, and software step off.

## Honest Claim Scope
* **Covered**: AArch64 EL0 (`PSTATE.EL = EL0`, `PSTATE.nRW = 0#1`, `PSTATE.IL = 0#1`), 4-byte
  aligned public `_PC` (`Loc.field ._PC ∈ S.lab.pub`), `Regime_EL20` (VHE host), `noAArch32Above`,
  `SecurityEncodingValid`, `security0 = .SS_NonSecure`, software step off (`MDSCR_EL1.SS = 0#1`),
  release walk controls (`MDSCR_EL1.MDE = 0`, `EDSCR.HDE = 0`, `__tlb_enabled = false`,
  `FEAT_RME = false`, `FEAT_LSE2 = true`), `TablesPublic S.lab.pubMem`, and normal-return
  instruction fetch (`okResult = some (pa, upd)`) targeting backed non-MMIO public code memory.
* **Register preservation**: `__FetchInstr` modifies only `BTypeCompatible := false`,
  `__InstructionStep := false`, and `InGuardedPage := gp` (identical constant/public values in
  both runs), so `Agree S.lab.pub` holds **unconditionally** for any `S.lab.pub` (including
  `cyclePubE`).
* **Outside this claim (OPEN)**: Instruction Aborts (translation/permission/alignment faults on
  fetch), AArch32 fetch, software step enabled (`MDSCR_EL1.SS = 1`), and unbacked/MMIO code
  addresses.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.Grades
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false
set_option maxRecDepth 8192

/-! ## Unconditional `Agree` preservation across `fetchInstrRegs` -/

private theorem loc_copy_set_btype (l : Loc) (b : Bool) (r₁ r₂ : Regs)
    (h : l.copy r₁ r₂ = r₂) :
    l.copy (Register.BTypeCompatible.set b r₁) (Register.BTypeCompatible.set b r₂) =
      Register.BTypeCompatible.set b r₂ := by
  by_cases hl : l = Loc.field .BTypeCompatible
  · subst hl; rfl
  · have hc := congrArg (Register.BTypeCompatible.set b) h
    cases l with
    | field f =>
      cases f <;> (try exact absurd rfl hl) <;>
        simpa [Loc.copy, Register.BTypeCompatible] using hc
    | _ => simpa [Loc.copy, Register.BTypeCompatible] using hc

private theorem loc_copy_set_boolBank (k₀ : Bank_Bool) (l : Loc) (b : Bool) (r₁ r₂ : Regs)
    (h : l.copy r₁ r₂ = r₂) :
    l.copy { r₁ with bank_Bool := r₁.bank_Bool.set k₀ b }
      { r₂ with bank_Bool := r₂.bank_Bool.set k₀ b } =
      { r₂ with bank_Bool := r₂.bank_Bool.set k₀ b } := by
  cases l with
  | bBool k =>
    have hk := congrArg (fun r : Regs => r.bank_Bool k) h
    simp only [Loc.copy, RegMap.set, ↓reduceIte] at hk
    simp only [Loc.copy]
    congr 1
    funext k'
    simp only [RegMap.set]
    by_cases h1 : k' = k
    · subst h1
      by_cases h2 : k' = k₀
      · subst h2; simp
      · simp [h2, hk]
    · simp [h1]
  | field f =>
    have hc := congrArg (fun r : Regs => { r with bank_Bool := r.bank_Bool.set k₀ b }) h
    cases f <;> simpa [Loc.copy] using hc
  | _ =>
    have hc := congrArg (fun r : Regs => { r with bank_Bool := r.bank_Bool.set k₀ b }) h
    simpa [Loc.copy] using hc

/-- `fetchInstrRegs` sets `BTypeCompatible`, `__InstructionStep`, and `InGuardedPage` to identical
values in both runs, preserving `Agree pub` for **any** `pub : List Loc`. -/
theorem agree_fetchInstrRegs {pub : List Loc} {r₁ r₂ : Regs}
    (h : Agree pub r₁ r₂) (gp : Option Bool) :
    Agree pub (fetchInstrRegs r₁ gp) (fetchInstrRegs r₂ gp) := by
  intro l hl
  unfold fetchInstrRegs
  have h1 := loc_copy_set_boolBank .__InstructionStep l false _ _
    (loc_copy_set_btype l false r₁ r₂ (h l hl))
  cases gp with
  | none => exact h1
  | some b => exact loc_copy_set_boolBank .InGuardedPage l b _ _ h1

/-! ## `cfgAt` equality under `UserContentRegsEq` -/

private theorem regmap_set_self' {κ α : Type} [DecidableEq κ] (m : RegMap κ α) (k : κ) :
    m.set k (m k) = m := by
  funext k'; simp only [RegMap.set]; split <;> simp_all

private theorem control_classify (l : Loc) (hl : l ∈ ArchFacts.translationControlLocs) :
    match l with
    | .field f => f = .FeatureImpl ∨ f = .VariantImplemented
    | .pstate pf => pf = .EL ∨ pf = .nRW
    | .bBitVec_64 k => k ≠ .TPIDR_EL0 ∧ k ≠ .TPIDR2_EL0 ∧ k ≠ .SPSR_EL1 ∧ k ≠ .SPSR_EL2
    | .gpr _ | .nzcv | .z _ | .vlow _ | .p _ => False
    | _ => True := by
  have h : ArchFacts.translationControlLocs.all (fun x =>
      match x with
      | .field f => f == .FeatureImpl || f == .VariantImplemented
      | .pstate pf => pf == .EL || pf == .nRW
      | .bBitVec_64 k =>
          k != .TPIDR_EL0 && k != .TPIDR2_EL0 && k != .SPSR_EL1 && k != .SPSR_EL2
      | .gpr _ | .nzcv | .z _ | .vlow _ | .p _ => false
      | _ => true) = true := by decide
  have hm := List.all_eq_true.mp h l hl
  cases l with
  | field f =>
    simpa [Bool.or_eq_true, beq_iff_eq] using hm
  | pstate pf =>
    simpa [Bool.or_eq_true, beq_iff_eq] using hm
  | bBitVec_64 k =>
    simpa [Bool.and_eq_true, bne_iff_ne, and_assoc] using hm
  | gpr _ | nzcv | z _ | vlow _ | p _ => exact absurd hm Bool.false_ne_true
  | _ => trivial

private theorem loc_copy_userContentOf_control (l : Loc)
    (hl : l ∈ ArchFacts.translationControlLocs) (r₁ r₂ : Regs) :
    l.copy r₁ (userContentOf r₁ r₂) = userContentOf r₁ r₂ := by
  have hcl := control_classify l hl
  let u := userContentOf r₁ r₂
  show l.copy r₁ u = u
  cases l with
  | gpr _ | nzcv | z _ | vlow _ | p _ => exact hcl.elim
  | field f =>
    rcases hcl with rfl | rfl
    · have h : r₁.FeatureImpl = u.FeatureImpl := rfl
      simp only [Loc.copy, h]
    · have h : r₁.VariantImplemented = u.VariantImplemented := rfl
      simp only [Loc.copy, h]
  | pstate pf =>
    rcases hcl with rfl | rfl
    · have h : r₁.PSTATE.EL = u.PSTATE.EL := rfl
      simp only [Loc.copy, PField.get, PField.set, h]
    · have h : r₁.PSTATE.nRW = u.PSTATE.nRW := rfl
      simp only [Loc.copy, PField.get, PField.set, h]
  | bBitVec_64 k =>
    obtain ⟨h1, h2, h3, h4⟩ := hcl
    have hk : r₁.bank_BitVec_64 k = u.bank_BitVec_64 k := by
      show r₁.bank_BitVec_64 k = (userContentOf r₁ r₂).bank_BitVec_64 k
      unfold userContentOf
      simp only [Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2,
        Regs.ref_BitVec_64, RegMap.set, h1, h2, h3, h4, ↓reduceIte]
    simp only [Loc.copy, hk, regmap_set_self']
  | bBitVec_32 k =>
    have h : r₁.bank_BitVec_32 = u.bank_BitVec_32 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bVector_BitVec_32_16 k =>
    have h : r₁.bank_Vector_BitVec_32_16 = u.bank_Vector_BitVec_32_16 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bVector_BitVec_32_4 k =>
    have h : r₁.bank_Vector_BitVec_32_4 = u.bank_Vector_BitVec_32_4 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bVector_BitVec_64_32 k =>
    have h : r₁.bank_Vector_BitVec_64_32 = u.bank_Vector_BitVec_64_32 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bVector_BitVec_64_16 k =>
    have h : r₁.bank_Vector_BitVec_64_16 = u.bank_Vector_BitVec_64_16 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bVector_BitVec_64_4 k =>
    have h : r₁.bank_Vector_BitVec_64_4 = u.bank_Vector_BitVec_64_4 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bVector_BitVec_32_31 k =>
    have h : r₁.bank_Vector_BitVec_32_31 = u.bank_Vector_BitVec_32_31 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bBool k =>
    have h : r₁.bank_Bool = u.bank_Bool := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bInt k =>
    have h : r₁.bank_Int = u.bank_Int := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bBitVec_1 k =>
    have h : r₁.bank_BitVec_1 = u.bank_BitVec_1 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bBitVec_56 k =>
    have h : r₁.bank_BitVec_56 = u.bank_BitVec_56 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bBitVec_16 k =>
    have h : r₁.bank_BitVec_16 = u.bank_BitVec_16 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bBitVec_4 k =>
    have h : r₁.bank_BitVec_4 = u.bank_BitVec_4 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bBitVec_128 k =>
    have h : r₁.bank_BitVec_128 = u.bank_BitVec_128 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bVector_Bool_32 k =>
    have h : r₁.bank_Vector_Bool_32 = u.bank_Vector_Bool_32 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bVector_BitVec_64_64 k =>
    have h : r₁.bank_Vector_BitVec_64_64 = u.bank_Vector_BitVec_64_64 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bOption_InterruptID k =>
    have h : r₁.bank_Option_InterruptID = u.bank_Option_InterruptID := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bBitVec_8 k =>
    have h : r₁.bank_BitVec_8 = u.bank_BitVec_8 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bBitVec_2 k =>
    have h : r₁.bank_BitVec_2 = u.bank_BitVec_2 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bVector_BitVec_64_7 k =>
    have h : r₁.bank_Vector_BitVec_64_7 = u.bank_Vector_BitVec_64_7 := rfl
    simp only [Loc.copy, h, regmap_set_self']
  | bSignal k =>
    have h : r₁.bank_Signal = u.bank_Signal := rfl
    simp only [Loc.copy, h, regmap_set_self']

private theorem cfgAt_eq_of_userContentRegsEq {s₁ s₂ : State}
    (h : UserContentRegsEq s₁.regs s₂.regs) (va : BitVec 64) :
    cfgAt s₁ va = cfgAt s₂ va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact (IsaWitness.Export.C2.cfgAtControlLocal s₁ s₂ va fun l hl => by
    rw [h]
    exact loc_copy_userContentOf_control l hl s₁.regs s₂.regs).symm

/-! ## Single-state fetch preconditions & `SFetchPairAt` discharge -/

/-- Single-state preconditions for AArch64 EL0 normal-return instruction fetch on backed public
code memory. -/
structure FetchReady (pubMem : Nat → Prop) (s : State) : Prop where
  aligned : s.regs._PC.toNat % 4 = 0
  a64 : s.regs.PSTATE.nRW = 0#1
  legal : s.regs.PSTATE.IL = 0#1
  el0 : s.regs.PSTATE.EL = EL0
  no32 : noAArch32Above s.regs
  secValid : SecurityEncodingValid s.regs
  nonSecure : security0 s.regs = .SS_NonSecure
  ssOff : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1
  mdeOff : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1
  hdeOff : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1
  tlbOff : Register.__tlb_enabled.get s.regs = false
  rmeOff : featureAt s.regs .FEAT_RME = false
  lse2On : featureAt s.regs .FEAT_LSE2 = true
  tables : TablesPublic pubMem { s with regs := fetchInstrRegs s.regs none }
  inScope : ∃ acc c pa upd,
    ifetchAcc s = some acc ∧
    acc.acctype = .AccessType_IFETCH ∧
    c.regime = .Regime_EL20 ∧
    InScope { s with regs := fetchInstrRegs s.regs none } s.regs._PC acc c ∧
    okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) ∧
    ∀ i < 4, isMMIO (pa + i) = false ∧ pubMem (pa + i) ∧
      ((applyUpdate c.ee s.mem upd).get? (pa + i)).isSome

/-- Discharge of `SFetchPairAt eraseValue S S S (fun _ => True)` with the exact post-fetch
`(c, pa, upd, gp)` witnesses passed to `hsinvF` (strictly easier to instantiate than the
unqualified `hsinvF` in `sFetchPairAt_discharged`). -/
theorem sFetchPairAt_discharged_ok {S : SLab}
    (hpcPub : Loc.field ._PC ∈ S.lab.pub)
    (huregs : ∀ s₁ s₂, SLow S s₁ s₂ → UserContentRegsEq s₁.regs s₂.regs)
    (hfetch : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :
    SFetchPairAt eraseValue S S S (fun _ => True) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  intro s₁ s₂ hs
  have hpcEq : s₁.regs._PC = s₂.regs._PC := by
    have h := congrArg Regs._PC (hs.1.regs (Loc.field ._PC) hpcPub)
    simpa [Loc.copy] using h
  have hf₁ := hfetch s₁ hs.2.1
  have hf₂ := hfetch s₂ hs.2.2
  have hur := huregs s₁ s₂ hs
  obtain ⟨acc₁, c₁, pa₁, upd₁, hacc₁, hifetch₁, hreg₁, hI₁, hok₁, hcode₁⟩ := hf₁.inScope
  obtain ⟨acc₂, c₂, _, _, hacc₂, _, _, hI₂, _, _⟩ := hf₂.inScope
  -- Identify c₁ = c₂ via cfgAt_eq_of_userContentRegsEq on fetchInstrRegs _ none
  have hcfgEq : c₁ = c₂ := by
    have hurN := userContentRegsEq_fetchInstrRegs_none hur
    have hce := cfgAt_eq_of_userContentRegsEq
      (s₁ := { s₁ with regs := fetchInstrRegs s₁.regs none })
      (s₂ := { s₂ with regs := fetchInstrRegs s₂.regs none }) hurN s₁.regs._PC
    have h1 := hI₁.cfg
    have h2 : cfgAt { s₂ with regs := fetchInstrRegs s₂.regs none } s₁.regs._PC = some c₂ := by
      rw [hpcEq]; exact hI₂.cfg
    rw [h1, h2] at hce
    exact Option.some.inj hce
  subst hcfgEq
  have hI₂' : InScope { s₂ with regs := fetchInstrRegs s₂.regs none } s₁.regs._PC acc₂ c₁ := by
    rw [hpcEq]; exact hI₂
  have htab : ∀ a ∈ (translate c₁ (memOf s₁) fetchAccess s₁.regs._PC).reads,
      ∀ i < 8, S.lab.pubMem (a + i) :=
    hf₁.tables s₁.regs._PC c₁ fetchAccess hI₁.cfg
  obtain ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, htregs₁, htregs₂,
      htcs₁, htcs₂, htocc, htmem₁, htmem₂⟩ :=
    fetchInstr_pair hpcEq hf₁.aligned hf₁.a64 hf₂.a64 hf₁.legal hf₂.legal hf₁.el0 hf₂.el0
      hf₁.no32 hf₂.no32 hf₁.secValid hf₂.secValid hf₁.nonSecure hf₂.nonSecure
      hf₁.ssOff hf₂.ssOff hacc₁ hacc₂ hreg₁ hf₁.mdeOff hf₁.hdeOff hf₁.tlbOff hf₁.rmeOff
      hur hs.1.choice hs.1.occ hs.1.mem htab hifetch₁ hI₁ hI₂' hf₁.lse2On hf₂.lse2On
      hok₁ hcode₁
  have htrEq : translate c₁ (memOf s₂) fetchAccess s₂.regs._PC =
      translate c₁ (memOf s₁) fetchAccess s₁.regs._PC := by
    rw [← hpcEq]
    refine readSetLocal c₁ fetchAccess s₁.regs._PC (memOf s₁) (memOf s₂)
      fun a ha i hi => ?_
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [hs.1.mem (a + i) (htab a ha i hi)]
  let gp := fetchInstrGp (translate c₁ (memOf s₁) fetchAccess s₁.regs._PC)
  unfold SPairAt
  rw [hfi₁, hfi₂]
  refine ⟨⟨rfl, trivial⟩, ⟨es₁, es₂, hev₁, hev₂, hevEq⟩, ?_⟩
  refine ⟨⟨?_, htcs₁.trans (hs.1.choice.trans htcs₂.symm), htocc, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [htregs₁, htregs₂]; exact agree_fetchInstrRegs hs.1.regs gp
  · intro a ha
    rw [htmem₁, htmem₂]
    exact applyUpdate_get?_agree hs.1.mem upd₁ a ha
  · rw [htregs₁]; exact hinvF s₁.regs gp hs.1.inv
  · rw [htregs₂]; exact hinvF s₂.regs gp hs.1.inv'
  · exact hsinvF s₁ t₁ c₁ pa₁ upd₁ hs.2.1 hI₁.cfg hok₁ htregs₁ htmem₁ htcs₁
  · exact hsinvF s₂ t₂ c₁ pa₁ upd₁ hs.2.2 hI₂.cfg (htrEq ▸ hok₁) (htrEq ▸ htregs₂) htmem₂ htcs₂

/-- Convenience specialization of `sFetchPairAt_discharged_ok` for `S.lab.pub = cyclePubE`. -/
theorem sFetchPairAt_cyclePubE_ok {S : SLab} (hS : S.lab.pub = cyclePubE)
    (huregs : ∀ s₁ s₂, SLow S s₁ s₂ → UserContentRegsEq s₁.regs s₂.regs)
    (hfetch : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :
    SFetchPairAt eraseValue S S S (fun _ => True) :=
  sFetchPairAt_discharged_ok (hS ▸ cyclePubE_pc) huregs hfetch hinvF hsinvF

/-- Compatibility wrapper for `sFetchPairAt_discharged_ok` (over-quantified `hsinvF`; prefer
`sFetchPairAt_discharged_ok`; no witness exists for this form). -/
theorem sFetchPairAt_discharged {S : SLab}
    (hpcPub : Loc.field ._PC ∈ S.lab.pub)
    (huregs : ∀ s₁ s₂, SLow S s₁ s₂ → UserContentRegsEq s₁.regs s₂.regs)
    (hfetch : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t gp (c : Cfg) upd, S.sinv s → t.regs = fetchInstrRegs s.regs gp →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :
    SFetchPairAt eraseValue S S S (fun _ => True) :=
  sFetchPairAt_discharged_ok hpcPub huregs hfetch hinvF
    (fun s t c _ upd hs _ _ hr hm hc => hsinvF s t _ c upd hs hr hm hc)

/-- `gradeEraseValue` twin of `sFetchPairAt_discharged` (over-quantified `hsinvF`; prefer the
`_ok` form; no witness exists for this form). -/
theorem sFetchPairAt_discharged_grade {S : SLab}
    (hpcPub : Loc.field ._PC ∈ S.lab.pub)
    (huregs : ∀ s₁ s₂, SLow S s₁ s₂ → UserContentRegsEq s₁.regs s₂.regs)
    (hfetch : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t gp (c : Cfg) upd, S.sinv s → t.regs = fetchInstrRegs s.regs gp →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :
    SFetchPairAt gradeEraseValue S S S (fun _ => True) := by
  have h := sFetchPairAt_discharged hpcPub huregs hfetch hinvF hsinvF
  have her : eraseValue = gradeEraseValue := funext eraseValue_eq_gradeEraseValue
  rwa [← her]

/-- Compatibility specialization for `S.lab.pub = cyclePubE` (over-quantified `hsinvF`; prefer
`sFetchPairAt_cyclePubE_ok`; no witness exists for this form). -/
theorem sFetchPairAt_cyclePubE {S : SLab} (hS : S.lab.pub = cyclePubE)
    (huregs : ∀ s₁ s₂, SLow S s₁ s₂ → UserContentRegsEq s₁.regs s₂.regs)
    (hfetch : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t gp (c : Cfg) upd, S.sinv s → t.regs = fetchInstrRegs s.regs gp →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :
    SFetchPairAt eraseValue S S S (fun _ => True) :=
  sFetchPairAt_discharged (hS ▸ cyclePubE_pc) huregs hfetch hinvF hsinvF


/-! ## O11: Weak (`WalkRegsEq`) fetch pairing & non-vacuous per-step pair form -/

/-- O11 non-vacuous per-step fetch pairing on `SLow S s₁ s₂ ∧ WalkRegsEq s₁.regs s₂.regs`:
eliminates the universal `∀ s₁ s₂, SLow S s₁ s₂ → UserContentRegsEq s₁.regs s₂.regs` premise
(which is vacuous when `S.lab.pub = cyclePubE` because `_EDSCR` is excluded from `cyclePubE`).
Preserves both `SLow S t₁ t₂` and `WalkRegsEq t₁.regs t₂.regs` across `__FetchInstr`. -/
theorem sFetchPairAt_walkPair {S : SLab}
    (hpcPub : Loc.field ._PC ∈ S.lab.pub)
    (hfetch : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t)
    {s₁ s₂ : State} (hs : SLow S s₁ s₂)
    (hwregs : WalkCongr.WalkRegsEq s₁.regs s₂.regs) :
    ∃ (w : BitVec 32) (t₁ t₂ : State) (es₁ es₂ : List Event),
      (__FetchInstr s₁.regs._PC : SailM (__InstrEnc × BitVec 32)) s₁ = .ok (.__A64, w) t₁ ∧
      (__FetchInstr s₂.regs._PC : SailM (__InstrEnc × BitVec 32)) s₂ = .ok (.__A64, w) t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      SLow S t₁ t₂ ∧ WalkCongr.WalkRegsEq t₁.regs t₂.regs := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hpcEq : s₁.regs._PC = s₂.regs._PC := by
    have h := congrArg Regs._PC (hs.1.regs (Loc.field ._PC) hpcPub)
    simpa [Loc.copy] using h
  have hf₁ := hfetch s₁ hs.2.1
  have hf₂ := hfetch s₂ hs.2.2
  obtain ⟨acc₁, c₁, pa₁, upd₁, hacc₁, hifetch₁, hreg₁, hI₁, hok₁, hcode₁⟩ := hf₁.inScope
  obtain ⟨acc₂, c₂, _, _, hacc₂, _, _, hI₂, _, _⟩ := hf₂.inScope
  have hcfgEq : c₁ = c₂ := by
    have hwN := WalkCongr.walkRegsEq_fetchInstrRegs_none hwregs
    have hce := WalkCongr.cfgAt_eq_of_walkRegsEq
      (s1 := { s₁ with regs := fetchInstrRegs s₁.regs none })
      (s2 := { s₂ with regs := fetchInstrRegs s₂.regs none }) hwN s₁.regs._PC
    have h1 := hI₁.cfg
    have h2 : cfgAt { s₂ with regs := fetchInstrRegs s₂.regs none } s₁.regs._PC = some c₂ := by
      rw [hpcEq]; exact hI₂.cfg
    rw [h1, h2] at hce
    exact Option.some.inj hce
  subst hcfgEq
  have hI₂' : InScope { s₂ with regs := fetchInstrRegs s₂.regs none } s₁.regs._PC acc₂ c₁ := by
    rw [hpcEq]; exact hI₂
  have htab : ∀ a ∈ (translate c₁ (memOf s₁) fetchAccess s₁.regs._PC).reads,
      ∀ i < 8, S.lab.pubMem (a + i) :=
    hf₁.tables s₁.regs._PC c₁ fetchAccess hI₁.cfg
  obtain ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, htregs₁, htregs₂,
      htcs₁, htcs₂, htocc, htmem₁, htmem₂⟩ :=
    fetchInstr_pair_weak hpcEq hf₁.aligned hf₁.a64 hf₂.a64 hf₁.legal hf₂.legal hf₁.el0 hf₂.el0
      hf₁.no32 hf₂.no32 hf₁.secValid hf₂.secValid hf₁.nonSecure hf₂.nonSecure
      hf₁.ssOff hf₂.ssOff hacc₁ hacc₂ hreg₁ hf₁.mdeOff hf₁.hdeOff hf₁.tlbOff hf₁.rmeOff
      hwregs hs.1.choice hs.1.occ hs.1.mem htab hifetch₁ hI₁ hI₂' hf₁.lse2On hf₂.lse2On
      hok₁ hcode₁
  have htrEq : translate c₁ (memOf s₂) fetchAccess s₂.regs._PC =
      translate c₁ (memOf s₁) fetchAccess s₁.regs._PC := by
    rw [← hpcEq]
    refine readSetLocal c₁ fetchAccess s₁.regs._PC (memOf s₁) (memOf s₂)
      fun a ha i hi => ?_
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [hs.1.mem (a + i) (htab a ha i hi)]
  let gp := fetchInstrGp (translate c₁ (memOf s₁) fetchAccess s₁.regs._PC)
  refine ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, ?_, ?_⟩
  · refine ⟨⟨?_, htcs₁.trans (hs.1.choice.trans htcs₂.symm), htocc, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [htregs₁, htregs₂]; exact agree_fetchInstrRegs hs.1.regs gp
    · intro a ha
      rw [htmem₁, htmem₂]
      exact applyUpdate_get?_agree hs.1.mem upd₁ a ha
    · rw [htregs₁]; exact hinvF s₁.regs gp hs.1.inv
    · rw [htregs₂]; exact hinvF s₂.regs gp hs.1.inv'
    · exact hsinvF s₁ t₁ c₁ pa₁ upd₁ hs.2.1 hI₁.cfg hok₁ htregs₁ htmem₁ htcs₁
    · exact hsinvF s₂ t₂ c₁ pa₁ upd₁ hs.2.2 hI₂.cfg (htrEq ▸ hok₁) (htrEq ▸ htregs₂) htmem₂ htcs₂
  · rw [htregs₁, htregs₂]
    exact WalkCongr.walkRegsEq_fetchInstrRegs hwregs gp

/-- O11 `SFetchPairAt` discharge using `WalkRegsEq` instead of `UserContentRegsEq` (for labels
whose `SLow S` implies `WalkRegsEq`, e.g. when scope pins non-`cyclePubE` walk registers). -/
theorem sFetchPairAt_discharged_ok_weak {S : SLab}
    (hpcPub : Loc.field ._PC ∈ S.lab.pub)
    (hwregs : ∀ s₁ s₂, SLow S s₁ s₂ → WalkCongr.WalkRegsEq s₁.regs s₂.regs)
    (hfetch : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :
    SFetchPairAt eraseValue S S S (fun _ => True) := by
  intro s₁ s₂ hs
  obtain ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, hslow, _⟩ :=
    sFetchPairAt_walkPair hpcPub hfetch hinvF hsinvF hs (hwregs s₁ s₂ hs)
  unfold SPairAt
  rw [hfi₁, hfi₂]
  exact ⟨⟨rfl, trivial⟩, ⟨es₁, es₂, hev₁, hev₂, hevEq⟩, hslow⟩

/-- Convenience specialization of `sFetchPairAt_discharged_ok_weak` for `S.lab.pub = cyclePubE`. -/
theorem sFetchPairAt_cyclePubE_ok_weak {S : SLab} (hS : S.lab.pub = cyclePubE)
    (hwregs : ∀ s₁ s₂, SLow S s₁ s₂ → WalkCongr.WalkRegsEq s₁.regs s₂.regs)
    (hfetch : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :
    SFetchPairAt eraseValue S S S (fun _ => True) :=
  sFetchPairAt_discharged_ok_weak (hS ▸ cyclePubE_pc) hwregs hfetch hinvF hsinvF

end IsaWitness.Release.TwoRun
