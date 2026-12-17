/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.MemReadPPair
public import IsaWitness.ModelIface.Step.TwoRun.MemReadPairW
public import IsaWitness.ModelIface.Step.TwoRun.MemReadPairWH

/-!
# `ModelIface.Step.TwoRun.MemReadPPairWH`: `MemReadPPairW` on `WalkRegsEqHDE` (O11-load, HDE)

Add-only `WalkRegsEqHDE` counterpart of `MemReadPPairW` over `MemReadPairWH`, with the second
run's release controls; `regime0Sites` reads no `_EDSCR` bit (`regime0Sites_eq_of_walkRegsEqHDE`).
Original text follows.


`memReadP_qty_pair_bothW` / `memReadP_cross_pair_bothW` are `MemReadPPair`'s
`memReadP_qty_pair_both` / `memReadP_cross_pair_both` (both alignment geometries; normal return,
first- and second-half Data Abort) with the register premise `UserContentRegsEq s₁.regs s₂.regs`
weakened to `WalkCongr.WalkRegsEq s₁.regs s₂.regs`. The proofs are verbatim with
`MemReadPairW`'s weak single reads; the remaining register use, the big-endian check's oracle
sites (`regime0Sites`: `FEAT_*` bits and `SCR_EL3`), reads only walk registers
(`regime0Sites_eq_of_walkRegsEq`). `UserContentRegsEq` is unavailable at labels whose public list
omits `_EDSCR` (`cyclePubE`, the CT0 chain). The private helpers of `MemReadPPair` are restated
(TODO dedupe with MemReadPPair).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.ModelIface.Step.TwoRun.MemReadPairWH
namespace IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

theorem regime0Sites_eq_of_walkRegsEqHDE {r₁ r₂ : Regs} (hw : WalkRegsEqHDE r₁ r₂) :
    LdstKit.regime0Sites r₁ = LdstKit.regime0Sites r₂ := by
  have hf : ∀ x, featureAt r₁ x = featureAt r₂ x := fun x => by
    unfold featureAt; rw [hw.1.feat]; rfl
  have hs : Register.SCR_EL3.get r₁ = Register.SCR_EL3.get r₂ :=
    (hw.1.b64 .SCR_EL3 rfl).trans rfl
  unfold LdstKit.regime0Sites IsaWitness.Std.SimdAccess.hostSites
    IsaWitness.Std.SimdAccess.el2Sites IsaWitness.Std.SimdAccess.hasEL3
    IsaWitness.Std.SimdAccess.hasEL2 IsaWitness.Std.SimdAccess.nonSecure
    IsaWitness.Std.SimdAccess.secureEL2
  simp only [hf, hs]

private theorem bigEndState_choiceOcc_eq {t₁ t₂ : State}
    (hwregs : WalkRegsEqHDE t₁.regs t₂.regs) (hocc : t₁.choiceOcc = t₂.choiceOcc) :
    (LdstKit.bigEndState t₁).choiceOcc = (LdstKit.bigEndState t₂).choiceOcc := by
  have hregSites : LdstKit.regime0Sites t₁.regs = LdstKit.regime0Sites t₂.regs :=
    regime0Sites_eq_of_walkRegsEqHDE hwregs
  have hbump : ∀ (k : Nat) (a b : State), a.choiceOcc = b.choiceOcc →
      (bumpState k a).choiceOcc = (bumpState k b).choiceOcc := by
    intro k a b h; unfold bumpState; simp only [h]
  have hskip : ∀ (ks : List Nat) (a b : State), a.choiceOcc = b.choiceOcc →
      (skipState ks a).choiceOcc = (skipState ks b).choiceOcc := by
    intro ks; induction ks with
    | nil => intro a b h; exact h
    | cons k ks ih => intro a b h; exact ih (bumpState k a) (bumpState k b) (hbump k a b h)
  unfold LdstKit.bigEndState
  rw [hregSites]
  exact hbump 667 _ _ (hskip _ _ _ (hbump 739 t₁ t₂ hocc))

private theorem foldl_insert_get?_agree (ee : Bool) (u : LeafUpdate) (is : List Nat) :
    ∀ {m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)} {pubMem : Nat → Prop},
      (∀ pa, pubMem pa → m₁.get? pa = m₂.get? pa) →
      ∀ pa, pubMem pa →
        (is.foldl (fun m i =>
          let sh := 8 * (if ee then 7 - i else i)
          m.insert (u.addr + i) (BitVec.ofNat 8 (u.new.toNat >>> sh))) m₁).get? pa =
        (is.foldl (fun m i =>
          let sh := 8 * (if ee then 7 - i else i)
          m.insert (u.addr + i) (BitVec.ofNat 8 (u.new.toNat >>> sh))) m₂).get? pa := by
  induction is with
  | nil => intro m₁ m₂ pubMem h pa hp; exact h pa hp
  | cons i is ih =>
    intro m₁ m₂ pubMem h pa hp
    apply ih (fun a ha => ?_) pa hp
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · simpa only [Std.ExtHashMap.get?_eq_getElem?] using h a ha

private theorem applyUpdate_get?_agree_step {m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)}
    {pubMem : Nat → Prop} (ee : Bool) (h : ∀ pa, pubMem pa → m₁.get? pa = m₂.get? pa)
    (u : Option LeafUpdate) :
    ∀ pa, pubMem pa → (applyUpdate ee m₁ u).get? pa = (applyUpdate ee m₂ u).get? pa := by
  cases u with
  | none => exact h
  | some u => exact foldl_insert_get?_agree ee u (List.range 8) h

private theorem applyUpdate_getD_agree_step {m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)}
    (ee : Bool) (pa : Nat) (h : m₁.getD pa 0#8 = m₂.getD pa 0#8) (u : Option LeafUpdate) :
    (applyUpdate ee m₁ u).getD pa 0#8 = (applyUpdate ee m₂ u).getD pa 0#8 := by
  cases u with
  | none => exact h
  | some u =>
    have hfold : ∀ (is : List Nat) (a b : Std.ExtHashMap Nat (BitVec 8)),
        a.getD pa 0#8 = b.getD pa 0#8 →
        (is.foldl (fun m i =>
          let sh := 8 * (if ee then 7 - i else i)
          m.insert (u.addr + i) (BitVec.ofNat 8 (u.new.toNat >>> sh))) a).getD pa 0#8 =
        (is.foldl (fun m i =>
          let sh := 8 * (if ee then 7 - i else i)
          m.insert (u.addr + i) (BitVec.ofNat 8 (u.new.toNat >>> sh))) b).getD pa 0#8 := by
      intro is; induction is with
      | nil => intro a b hab; exact hab
      | cons i is ih =>
        intro a b hab
        apply ih
        simp only [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getElem?_insert]
        split
        · rfl
        · simpa only [Std.ExtHashMap.getD_eq_getD_getElem?] using hab
    exact hfold (List.range 8) m₁ m₂ h

private theorem isAligned1_pair_half {va : BitVec 64} {n : Nat}
    (hn : n = 8 ∨ n = 16) (haligned : isAligned va (n / 2) = true) :
    IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true := by
  have h1 : Int.toNatChecked ((n : Int).ediv 2) = n / 2 := by
    rcases hn with rfl | rfl <;> decide
  rw [h1]
  have hpos : 0 < n / 2 := by rcases hn with rfl | rfl <;> omega
  exact isAligned1_of va (n / 2) hpos (by unfold isAligned at haligned; simpa using haligned)

private theorem isAligned_add_half {va : BitVec 64} {n : Nat}
    (hn : n = 8 ∨ n = 16) (haligned : isAligned va (n / 2) = true) :
    isAligned (Sail.BitVec.addInt va (n / 2 : Nat)) (n / 2) = true := by
  unfold isAligned at haligned ⊢
  simp only [beq_iff_eq] at haligned ⊢
  simp only [Sail.BitVec.addInt, BitVec.toNat_add, BitVec.toNat_ofInt]
  rcases hn with rfl | rfl <;> omega

/-! ## Case A: `inQuantity16 va n = true` (single 8B or 16B `AArch64_MemSingle_read__1`) -/

/-- Unified two-run pairing for `Mem_read__1 va n acc true` when `inQuantity16 va n = true`
(e.g. 16-byte aligned 64-bit `LDP`), covering both normal-return backed RAM and Data Abort. -/
theorem memReadP_qty_pair_bothWH
    {s₁ s₂ : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    {pubMem : Nat → Prop}
    (hreg : runVal (TranslationRegime EL0) s₁ = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (hmde₂ : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₂.regs) = 0#1)
    (hhde₂ : _get_EDSCR_Type_HDE (Register._EDSCR.get s₂.regs) = 0#1)
    (htlb₂ : Register.__tlb_enabled.get s₂.regs = false)
    (hrme₂ : featureAt s₂.regs .FEAT_RME = false)
    (hwregs : WalkRegsEqHDE s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ pa, pubMem pa → s₁.mem.get? pa = s₂.mem.get? pa)
    (htab : ∀ a ∈ (translate c (memOf s₁) (accessOf acc true) va).reads, ∀ i < 8, pubMem (a + i))
    (I₁ : InScope s₁ va acc c) (I₂ : InScope s₂ va acc c)
    (A : DataLoadAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (M₁ : MemPremises s₁) (M₂ : MemPremises s₂)
    (D₁ : DataAbortReady s₁) (D₂ : DataAbortReady s₂)
    (hn : n = 8 ∨ n = 16)
    (haligned : isAligned va (n / 2) = true)
    (qty : inQuantity16 va n)
    (backedOk : ∀ alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c.ee s₁.mem alt.update).get? (pa + i)).isSome) ∧
        (∀ i < n, ((applyUpdate c.ee s₂.mem alt.update).get? (pa + i)).isSome)) :
    (∃ v₁ t₁ v₂ t₂ es₁ es₂ alt,
      Mem_read__1 va n acc true s₁ = .ok v₁ t₁ ∧
      Mem_read__1 va n acc true s₂ = .ok v₂ t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      t₁.regs = s₁.regs ∧ t₂.regs = s₂.regs ∧
      t₁.choiceState = s₁.choiceState ∧ t₂.choiceState = s₂.choiceState ∧
      t₁.choiceOcc = t₂.choiceOcc ∧
      alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      t₁.mem = applyUpdate c.ee s₁.mem alt.update ∧
      t₂.mem = applyUpdate c.ee s₂.mem alt.update) ∨
    (∃ (fault : FaultRecord) (t₁ t₂ : State) (es₁ es₂ : List Event) (alt₁ alt₂ : Alt),
      Mem_read__1 va n acc true s₁ = .error (.User (.Error_ExceptionTaken ())) t₁ ∧
      Mem_read__1 va n acc true s₂ = .error (.User (.Error_ExceptionTaken ())) t₂ ∧
      t₁.events.toList = s₁.events.toList ++ (es₁ ++ [.takeException (some fault)]) ∧
      t₂.events.toList = s₂.events.toList ++ (es₂ ++ [.takeException (some fault)]) ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      alt₁ ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      alt₂ ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      t₁.mem = applyUpdate c.ee s₁.mem alt₁.update ∧
      t₂.mem = applyUpdate c.ee s₂.mem alt₂.update ∧
      (∀ pa, memOf s₁ pa = memOf s₂ pa → memOf t₁ pa = memOf t₂ pa)) := by
  have size5 : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by rcases hn with rfl | rfl <;> simp
  have le16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl <;> rfl
  have al : IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true :=
    isAligned1_pair_half hn haligned
  have noASIMD : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
    rw [gpr]; rfl
  have nf : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  obtain ⟨l₁, u₁, u₂, hl₁, hl₂, fu₁, fu₂, huocc⟩ := occ_pair (site := 1640) hocc
  obtain ⟨cVal, hv₁, hv₂⟩ := undefConstraint_pair l₁
    (fu₁.2.2.2.1.trans (hcs.trans fu₂.2.2.2.1.symm))
  obtain ⟨l₂, q₁, q₂, hw₁, hw₂, fw₁, fw₂, hqocc⟩ := occ_pair (site := 1641) huocc
  obtain ⟨bVal, hq₁, hq₂⟩ := undefBvAt_pair l₂ (Sail.Int.toNatChecked ((n : Int) * 8))
    (fw₁.2.2.2.1.trans (fu₁.2.2.2.1.trans (hcs.trans (fu₂.2.2.2.1.symm.trans fw₂.2.2.2.1.symm))))
  have f₁ : Frame s₁ q₁ := fu₁.trans fw₁
  have f₂ : Frame s₂ q₂ := fu₂.trans fw₂
  have M₁' : MemPremises q₁ :=
    ⟨f₁.1 ▸ M₁.lse2, f₁.1 ▸ M₁.noMTE2,
      (runVal_regs (alignmentEnforced_det s₁ I₁.execEL0) f₁.1).trans M₁.noAlignCheck⟩
  have M₂' : MemPremises q₂ :=
    ⟨f₂.1 ▸ M₂.lse2, f₂.1 ▸ M₂.noMTE2,
      (runVal_regs (alignmentEnforced_det s₂ I₂.execEL0) f₂.1).trans M₂.noAlignCheck⟩
  have hmem₁ : memOf q₁ = memOf s₁ := by unfold memOf; rw [f₁.2.1]
  have hreg₁ : runVal (TranslationRegime EL0) q₁ = some .Regime_EL20 := by
    obtain ⟨_, hFI₁⟩ := cfgAt_facts I₁.cfg
    obtain ⟨_, hFQ₁⟩ := cfgAt_facts (inScope_same_regs_mem I₁ f₁.1 f₁.2.1).cfg
    have hcreg : c.regime = .Regime_EL20 := by
      have h1 := hFI₁.regime; rw [hreg] at h1; exact Option.some.inj h1.symm
    exact hcreg ▸ hFQ₁.regime
  have hpre : ∀ (s u q : State) (f : Frame s q) (M : MemPremises s)
      (hl : (occLabel 1640 : SailM ChoiceLabel) s = .ok l₁ u)
      (hv : undefined_Constraint l₁ () u = .ok cVal u)
      (hw : (occLabel 1641 : SailM ChoiceLabel) u = .ok l₂ q)
      (hq : undefined_bitvector_at l₂ (Sail.Int.toNatChecked ((n : Int) * 8)) q = .ok bVal q),
      Mem_read__1 va n acc true s =
        (Sail.BitVec.castWidth <$>
          (AArch64_MemSingle_read__1 va n acc true true >>= fun data => do
            let be ← BigEndian acc.acctype
            pure (Sail.BitVec.castWidth (m := n * 8)
              (if be then reverse_endianness (Sail.BitVec.castWidth (m := n * 8) data)
               else Sail.BitVec.castWidth (m := n * 8) data)))) q := by
    intro s u q f M hl hv hw hq
    unfold Mem_read__1
    rw [bind_okS (show ArmFull.assert _ _ s = .ok () s by rcases hn with rfl | rfl <;> rfl)]
    simp only [Functor.map, EStateM.map]
    have h2 : Mem_read__2 va n acc true false s =
        (AArch64_MemSingle_read__1 va n acc true true >>= fun data => do
          let be ← BigEndian acc.acctype
          pure (Sail.BitVec.castWidth (m := n * 8)
            (if be then reverse_endianness (Sail.BitVec.castWidth (m := n * 8) data)
             else Sail.BitVec.castWidth (m := n * 8) data))) q := by
      unfold Mem_read__2
      dsimp only
      rw [bind_okS (show (do let l ← occLabel 1640; undefined_Constraint l ()) s = .ok cVal u by
        simp only [bind, EStateM.bind, hl, hv])]
      rw [bind_okS (show (do let l ← occLabel 1641; Sail.BitVec.castWidth (m := n * 8) <$>
          undefined_bitvector_at l (Sail.Int.toNatChecked ((n : Int) * 8))) u =
          .ok (Sail.BitVec.castWidth bVal) q by
        simp only [bind, EStateM.bind, hw, Functor.map, EStateM.map, hq])]
      simp only [al, ↓reduceIte, Bool.not_true, noASIMD, Bool.false_eq_true, pure_bind]
      have hlse : (HaveLSE2Ext () >>= fun b =>
          if b then AllInAlignedQuantity va (↑n) 16 else pure false) q = .ok true q := by
        rw [bind_okS (show HaveLSE2Ext () q = .ok true q by
          rw [HaveLSE2Ext, feature_run, f.1, M.lse2])]
        simp only [↓reduceIte]
        unfold AllInAlignedQuantity
        rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16)
          "sail-inputs/03-v8_base.sail:22745.28-22745.29" q = .ok () q by rw [le16]; rfl)]
        unfold inQuantity16 at qty
        exact congrArg (fun b => EStateM.Result.ok b q) qty
      simp only [bind, EStateM.bind, pure, EStateM.pure] at hlse ⊢
      rw [hlse]
      simp only [↓reduceIte, Functor.map, EStateM.map]
      cases AArch64_MemSingle_read__1 va n acc true true q with
      | error e t => rfl
      | ok d t => rfl
    rw [h2]
  have hp₁ := hpre s₁ u₁ q₁ f₁ M₁ hl₁ hv₁ hw₁ hq₁
  have hp₂ := hpre s₂ u₂ q₂ f₂ M₂ hl₂ hv₂ hw₂ hq₂
  rcases dataTranslation_cases c (memOf s₁) (accessOf acc true) va nf with
    ⟨alt₀, pa, attrs, ng, gp, hsing, hok⟩ | hfaults
  · left
    have hback : ∀ alt ∈ (translate c (memOf q₁) (accessOf acc true) va).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          (∀ i < n, ((applyUpdate c.ee q₁.mem alt.update).get? (pa + i)).isSome) ∧
          (∀ i < n, ((applyUpdate c.ee q₂.mem alt.update).get? (pa + i)).isSome) := by
      intro alt halt
      rw [hmem₁, hsing, List.mem_singleton] at halt
      subst halt
      obtain ⟨h1, h2, h3, h4⟩ := backedOk alt (by rw [hsing]; exact List.mem_singleton_self _)
        pa attrs ng gp hok
      rw [f₁.2.1, f₂.2.1]
      exact ⟨pa, attrs, ng, gp, hok, h1, h2, h3, h4⟩
    obtain ⟨v₁, t₁, v₂, t₂, es₁, es₂, alt, hs₁, hs₂, hev₁, hev₂, heveq, hr₁, hr₂,
        hcs₁, hcs₂, hocc', halt, htm₁, htm₂⟩ :=
      memSingleRead_qty_pairWH true hreg₁ (f₁.1 ▸ hmde) (f₁.1 ▸ hhde) (f₁.1 ▸ htlb) (f₁.1 ▸ hrme)
        (f₂.1 ▸ hmde₂) (f₂.1 ▸ hhde₂) (f₂.1 ▸ htlb₂) (f₂.1 ▸ hrme₂)
        (f₁.1.symm ▸ f₂.1.symm ▸ hwregs) (f₁.2.2.2.1.trans (hcs.trans f₂.2.2.2.1.symm)) hqocc
        (fun p hp => by rw [f₁.2.1, f₂.2.1]; exact hmem p hp) (by rw [hmem₁]; exact htab)
        (inScope_same_regs_mem I₁ f₁.1 f₁.2.1) (inScope_same_regs_mem I₂ f₂.1 f₂.2.1)
        A M₁' M₂' size5 (fun _ => hn) qty hback
    have hbe₁ := LdstKit.bigEndian_run t₁ ((hr₁.trans f₁.1) ▸ I₁.execEL0)
      ((hr₁.trans f₁.1) ▸ I₁.aarch64) ((hr₁.trans f₁.1) ▸ I₁.noA32) ((hr₁.trans f₁.1) ▸ I₁.aa64el0)
    have hbe₂ := LdstKit.bigEndian_run t₂ ((hr₂.trans f₂.1) ▸ I₂.execEL0)
      ((hr₂.trans f₂.1) ▸ I₂.aarch64) ((hr₂.trans f₂.1) ▸ I₂.noA32) ((hr₂.trans f₂.1) ▸ I₂.aa64el0)
    have hbf₁ := frame_bigEndState t₁
    have hbf₂ := frame_bigEndState t₂
    have hbeocc := bigEndState_choiceOcc_eq
      (show WalkRegsEqHDE t₁.regs t₂.regs by rw [hr₁, hr₂, f₁.1, f₂.1]; exact hwregs) hocc'
    rw [gpr] at hp₁ hp₂
    simp only [Functor.map, EStateM.map, bind, EStateM.bind, hs₁, hbe₁, pure, EStateM.pure] at hp₁
    simp only [Functor.map, EStateM.map, bind, EStateM.bind, hs₂, hbe₂, pure, EStateM.pure] at hp₂
    refine ⟨_, LdstKit.bigEndState t₁, _, LdstKit.bigEndState t₂, es₁, es₂, alt, hp₁, hp₂,
      ?_, ?_, heveq, hbf₁.1.trans (hr₁.trans f₁.1), hbf₂.1.trans (hr₂.trans f₂.1),
      hbf₁.2.2.2.1.trans (hcs₁.trans f₁.2.2.2.1), hbf₂.2.2.2.1.trans (hcs₂.trans f₂.2.2.2.1),
      hbeocc, by rw [← hmem₁]; exact halt,
      hbf₁.2.1.trans (htm₁.trans (by rw [f₁.2.1])),
      hbf₂.2.1.trans (htm₂.trans (by rw [f₂.2.1]))⟩
    · rw [hbf₁.2.2.1, hev₁, f₁.2.2.1]
    · rw [hbf₂.2.2.1, hev₂, f₂.2.2.1]
  · right
    obtain ⟨fault, t₁, t₂, es₁, es₂, alt₁, alt₂, hs₁, hs₂, hev₁, hev₂, heveq, halt₁, halt₂,
        htm₁, htm₂, hmp⟩ :=
      memSingleRead_qty_fault_pairWH true hreg₁ (f₁.1 ▸ hmde) (f₁.1 ▸ hhde) (f₁.1 ▸ htlb)
        (f₁.1 ▸ hrme)
        (f₂.1 ▸ hmde₂) (f₂.1 ▸ hhde₂) (f₂.1 ▸ htlb₂) (f₂.1 ▸ hrme₂)
        (f₁.1.symm ▸ f₂.1.symm ▸ hwregs)
        (f₁.2.2.2.1.trans (hcs.trans f₂.2.2.2.1.symm)) hqocc
        (fun p hp => by rw [f₁.2.1, f₂.2.1]; exact hmem p hp) (by rw [hmem₁]; exact htab)
        (inScope_same_regs_mem I₁ f₁.1 f₁.2.1) (inScope_same_regs_mem I₂ f₂.1 f₂.2.1)
        A M₁' M₂' (dataAbortReady_of_regs_eq f₁.1 D₁) (dataAbortReady_of_regs_eq f₂.1 D₂)
        size5 qty (by rw [hmem₁]; exact hfaults)
    simp only [Functor.map, EStateM.map, bind, EStateM.bind, hs₁] at hp₁
    simp only [Functor.map, EStateM.map, bind, EStateM.bind, hs₂] at hp₂
    refine ⟨fault, t₁, t₂, es₁, es₂, alt₁, alt₂, hp₁, hp₂, ?_, ?_, heveq,
      by rw [← hmem₁]; exact halt₁, by rw [← hmem₁]; exact halt₂,
      htm₁.trans (by rw [f₁.2.1]), htm₂.trans (by rw [f₂.2.1]),
      fun pa hpa => hmp pa (by unfold memOf; rw [f₁.2.1, f₂.2.1]; exact hpa)⟩
    · rw [hev₁, f₁.2.2.1]
    · rw [hev₂, f₂.2.2.1]

/-! ## Case B: `inQuantity16 va n = false` (two half-width `AArch64_MemSingle_read__1` calls) -/

/-- Unified two-run pairing for `Mem_read__1 va n acc true` when `inQuantity16 va n = false`
(e.g. 8-byte-aligned 64-bit `LDP` at `va % 16 = 8`, splitting into two aligned half-width reads at
`va` and `va + n / 2`), covering normal-return, first-half Data Abort, and
second-half Data Abort. -/
theorem memReadP_cross_pair_bothWH
    {s₁ s₂ : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c₁ c₂ : Cfg}
    {pubMem : Nat → Prop}
    (hreg : runVal (TranslationRegime EL0) s₁ = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (hmde₂ : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₂.regs) = 0#1)
    (hhde₂ : _get_EDSCR_Type_HDE (Register._EDSCR.get s₂.regs) = 0#1)
    (htlb₂ : Register.__tlb_enabled.get s₂.regs = false)
    (hrme₂ : featureAt s₂.regs .FEAT_RME = false)
    (hwregs : WalkRegsEqHDE s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ pa, pubMem pa → s₁.mem.get? pa = s₂.mem.get? pa)
    (htab₁ : ∀ a ∈ (translate c₁ (memOf s₁) (accessOf acc true) va).reads, ∀ i < 8, pubMem (a + i))
    (I₁ : InScope s₁ va acc c₁) (I₂ : InScope s₂ va acc c₁)
    (A : DataLoadAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (M₁ : MemPremises s₁) (M₂ : MemPremises s₂)
    (D₁ : DataAbortReady s₁) (D₂ : DataAbortReady s₂)
    (hn : n = 8 ∨ n = 16)
    (haligned : isAligned va (n / 2) = true)
    (hcross : ¬ inQuantity16 va n)
    (backedOk₁ : ∀ alt ∈ (translate c₁ (memOf s₁) (accessOf acc true) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n / 2, isMMIO (pa + i) = false) ∧ pa + n / 2 ≤ 2 ^ 56 ∧
        (∀ i < n / 2, ((applyUpdate c₁.ee s₁.mem alt.update).get? (pa + i)).isSome) ∧
        (∀ i < n / 2, ((applyUpdate c₁.ee s₂.mem alt.update).get? (pa + i)).isSome))
    (hsecond : ∀ alt₁ ∈ (translate c₁ (memOf s₁) (accessOf acc true) va).alts,
      let va₂ := Sail.BitVec.addInt va (n / 2 : Nat)
      let m₁' := applyUpdate c₁.ee s₁.mem alt₁.update
      let m₂' := applyUpdate c₁.ee s₂.mem alt₁.update
      (∀ a ∈ (translate c₂ (memOf { s₁ with mem := m₁' }) (accessOf acc true) va₂).reads,
        ∀ i < 8, pubMem (a + i)) ∧
      InScope { s₁ with mem := m₁' } va₂ acc c₂ ∧
      InScope { s₂ with mem := m₂' } va₂ acc c₂ ∧
      (∀ alt₂ ∈ (translate c₂ (memOf { s₁ with mem := m₁' }) (accessOf acc true) va₂).alts,
        ∀ pa a g p, alt₂.outcome = .ok pa a g p →
          (∀ i < n / 2, isMMIO (pa + i) = false) ∧ pa + n / 2 ≤ 2 ^ 56 ∧
          (∀ i < n / 2, ((applyUpdate c₂.ee m₁' alt₂.update).get? (pa + i)).isSome) ∧
          (∀ i < n / 2, ((applyUpdate c₂.ee m₂' alt₂.update).get? (pa + i)).isSome))) :
    (∃ v₁ t₁ v₂ t₂ es₁ es₂ alt₁ alt₂,
      Mem_read__1 va n acc true s₁ = .ok v₁ t₁ ∧
      Mem_read__1 va n acc true s₂ = .ok v₂ t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      t₁.regs = s₁.regs ∧ t₂.regs = s₂.regs ∧
      t₁.choiceState = s₁.choiceState ∧ t₂.choiceState = s₂.choiceState ∧
      t₁.choiceOcc = t₂.choiceOcc ∧
      alt₁ ∈ (translate c₁ (memOf s₁) (accessOf acc true) va).alts ∧
      alt₂ ∈ (translate c₂ (memOf { s₁ with mem := applyUpdate c₁.ee s₁.mem alt₁.update })
        (accessOf acc true) (Sail.BitVec.addInt va (n / 2 : Nat))).alts ∧
      t₁.mem = applyUpdate c₂.ee (applyUpdate c₁.ee s₁.mem alt₁.update) alt₂.update ∧
      t₂.mem = applyUpdate c₂.ee (applyUpdate c₁.ee s₂.mem alt₁.update) alt₂.update) ∨
    (∃ (fault : FaultRecord) (t₁ t₂ : State) (es₁ es₂ : List Event),
      Mem_read__1 va n acc true s₁ = .error (.User (.Error_ExceptionTaken ())) t₁ ∧
      Mem_read__1 va n acc true s₂ = .error (.User (.Error_ExceptionTaken ())) t₂ ∧
      t₁.events.toList = s₁.events.toList ++ (es₁ ++ [.takeException (some fault)]) ∧
      t₂.events.toList = s₂.events.toList ++ (es₂ ++ [.takeException (some fault)]) ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      (∀ pa, memOf s₁ pa = memOf s₂ pa → memOf t₁ pa = memOf t₂ pa)) := by
  have hhalf5 : n / 2 = 1 ∨ n / 2 = 2 ∨ n / 2 = 4 ∨ n / 2 = 8 ∨ n / 2 = 16 := by
    rcases hn with rfl | rfl <;> simp
  have qty₁ : inQuantity16 va (n / 2) := inQuantity16_of_aligned hhalf5 haligned
  have qty₂ : inQuantity16 (Sail.BitVec.addInt va (n / 2 : Nat)) (n / 2) :=
    inQuantity16_of_aligned hhalf5 (isAligned_add_half hn haligned)
  have le16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl <;> rfl
  have al : IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true :=
    isAligned1_pair_half hn haligned
  have noASIMD : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
    rw [gpr]; rfl
  have qFalse : (Align_bits (Sail.BitVec.subInt (Sail.BitVec.addInt va (n : Int)) 1) 16 ==
      Align_bits va 16) = false := by
    unfold inQuantity16 at hcross
    cases h : (Align_bits (Sail.BitVec.subInt (Sail.BitVec.addInt va (n : Int)) 1) 16 ==
      Align_bits va 16)
    · rfl
    · exact absurd h hcross
  have nf : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  -- Prefix draws: 1640, 1641, 1644, 1645
  obtain ⟨l₁, u₁, u₂, hl₁, hl₂, fu₁, fu₂, huocc⟩ := occ_pair (site := 1640) hocc
  obtain ⟨cVal, hv₁, hv₂⟩ := undefConstraint_pair l₁
    (fu₁.2.2.2.1.trans (hcs.trans fu₂.2.2.2.1.symm))
  obtain ⟨l₂, q₁, q₂, hw₁, hw₂, fw₁, fw₂, hqocc⟩ := occ_pair (site := 1641) huocc
  obtain ⟨bVal, hq₁, hq₂⟩ := undefBvAt_pair l₂ (Sail.Int.toNatChecked ((n : Int) * 8))
    (fw₁.2.2.2.1.trans (fu₁.2.2.2.1.trans (hcs.trans (fu₂.2.2.2.1.symm.trans fw₂.2.2.2.1.symm))))
  obtain ⟨l₃, v₁', v₂', hx₁, hx₂, fx₁, fx₂, hvocc⟩ := occ_pair (site := 1644) hqocc
  obtain ⟨hVal₁, hv₁', hv₂'⟩ := undefBvAt_pair l₃ (Sail.Int.toNatChecked ((n / 2 : Nat) * 8))
    (fx₁.2.2.2.1.trans (fw₁.2.2.2.1.trans (fu₁.2.2.2.1.trans (hcs.trans
      (fu₂.2.2.2.1.symm.trans (fw₂.2.2.2.1.symm.trans fx₂.2.2.2.1.symm))))))
  obtain ⟨l₄, b₁, b₂, hy₁, hy₂, fy₁, fy₂, hbocc⟩ := occ_pair (site := 1645) hvocc
  obtain ⟨hVal₂, hy₁', hy₂'⟩ := undefBvAt_pair l₄ (Sail.Int.toNatChecked ((n / 2 : Nat) * 8))
    (fy₁.2.2.2.1.trans (fx₁.2.2.2.1.trans (fw₁.2.2.2.1.trans (fu₁.2.2.2.1.trans (hcs.trans
      (fu₂.2.2.2.1.symm.trans (fw₂.2.2.2.1.symm.trans (fx₂.2.2.2.1.symm.trans
        fy₂.2.2.2.1.symm))))))))
  have f₁ : Frame s₁ b₁ := ((fu₁.trans fw₁).trans fx₁).trans fy₁
  have f₂ : Frame s₂ b₂ := ((fu₂.trans fw₂).trans fx₂).trans fy₂
  have M₁' : MemPremises b₁ :=
    ⟨f₁.1 ▸ M₁.lse2, f₁.1 ▸ M₁.noMTE2,
      (runVal_regs (alignmentEnforced_det s₁ I₁.execEL0) f₁.1).trans M₁.noAlignCheck⟩
  have M₂' : MemPremises b₂ :=
    ⟨f₂.1 ▸ M₂.lse2, f₂.1 ▸ M₂.noMTE2,
      (runVal_regs (alignmentEnforced_det s₂ I₂.execEL0) f₂.1).trans M₂.noAlignCheck⟩
  have hmem₁ : memOf b₁ = memOf s₁ := by unfold memOf; rw [f₁.2.1]
  have hreg₁ : runVal (TranslationRegime EL0) b₁ = some .Regime_EL20 := by
    obtain ⟨_, hFI₁⟩ := cfgAt_facts I₁.cfg
    obtain ⟨_, hFB₁⟩ := cfgAt_facts (inScope_same_regs_mem I₁ f₁.1 f₁.2.1).cfg
    have hcreg : c₁.regime = .Regime_EL20 := by
      have h1 := hFI₁.regime; rw [hreg] at h1; exact Option.some.inj h1.symm
    exact hcreg ▸ hFB₁.regime
  have hpre : ∀ (s u q v b : State) (f : Frame s q) (M : MemPremises s)
      (hl : (occLabel 1640 : SailM ChoiceLabel) s = .ok l₁ u)
      (hv : undefined_Constraint l₁ () u = .ok cVal u)
      (hw : (occLabel 1641 : SailM ChoiceLabel) u = .ok l₂ q)
      (hq : undefined_bitvector_at l₂ (Sail.Int.toNatChecked ((n : Int) * 8)) q = .ok bVal q)
      (hx : (occLabel 1644 : SailM ChoiceLabel) q = .ok l₃ v)
      (hxv : undefined_bitvector_at l₃ (Sail.Int.toNatChecked ((n / 2 : Nat) * 8)) v = .ok hVal₁ v)
      (hy : (occLabel 1645 : SailM ChoiceLabel) v = .ok l₄ b)
      (hyv : undefined_bitvector_at l₄ (Sail.Int.toNatChecked ((n / 2 : Nat) * 8)) b = .ok hVal₂ b),
      Mem_read__1 va n acc true s =
        (Sail.BitVec.castWidth <$>
          ((AArch64_MemSingle_read__1 va (n / 2) acc true false >>= fun lo =>
            AArch64_MemSingle_read__1 (Sail.BitVec.addInt va (n / 2 : Nat)) (n / 2) acc true false
              >>= fun hi =>
              pure (Sail.BitVec.castWidth (m := n * 8)
                (Sail.BitVec.castWidth (m := n / 2 * 8) hi ++
                 Sail.BitVec.castWidth (m := n / 2 * 8) lo))) >>= fun data => do
            let be ← BigEndian acc.acctype
            pure (Sail.BitVec.castWidth (m := n * 8)
              (if be then reverse_endianness data else data)))) b := by
    intro s u q v b f M hl hv hw hq hx hxv hy hyv
    unfold Mem_read__1
    rcases hn with rfl | rfl <;>
    · rw [bind_okS (show ArmFull.assert _ _ s = .ok () s by rfl)]
      simp only [Functor.map, EStateM.map]
      unfold Mem_read__2
      dsimp only
      rw [bind_okS (show (do let l ← occLabel 1640; undefined_Constraint l ()) s = .ok cVal u by
        simp only [bind, EStateM.bind, hl, hv])]
      rw [bind_okS (show (do let l ← occLabel 1641; Sail.BitVec.castWidth <$>
          undefined_bitvector_at l _) u = .ok (Sail.BitVec.castWidth bVal) q by
        simp only [bind, EStateM.bind, hw, Functor.map, EStateM.map, hq])]
      simp only [al, ↓reduceIte, Bool.not_true, noASIMD, Bool.false_eq_true, pure_bind]
      have hlse : ∀ (sz : Int), (sz ≤b 16) = true →
          (Align_bits (Sail.BitVec.subInt (Sail.BitVec.addInt va sz) 1) 16 ==
            Align_bits va 16) = false →
          (HaveLSE2Ext () >>= fun fl =>
            if fl then AllInAlignedQuantity va sz 16 else pure false) q = .ok false q := by
        intro sz hsz hqf
        rw [bind_okS (show HaveLSE2Ext () q = .ok true q by
          rw [HaveLSE2Ext, feature_run, f.1, M.lse2])]
        simp only [↓reduceIte]
        unfold AllInAlignedQuantity
        rw [bind_okS (show ArmFull.assert (sz ≤b 16) _ q = .ok () q by rw [hsz]; rfl)]
        rw [hqf]; rfl
      have hlse' := hlse _ le16 qFalse
      have hlrcpc : HaveLRCPC3Ext () b = .ok (featureAt b.regs .FEAT_LRCPC3) b := by
        rw [HaveLRCPC3Ext, feature_run]
      simp only [bind, EStateM.bind, pure, EStateM.pure, Functor.map] at hlse' ⊢
      rw [hlse']
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_false,
        EStateM.bind, EStateM.map, EStateM.pure]
      rw [show ArmFull.assert _ _ q = .ok () q by rfl]
      dsimp only
      rw [hx]; dsimp only
      have hdiv8 : Sail.Int.toNatChecked (((8 : Nat) : Int).ediv 2) = 8 / 2 := rfl
      have hdiv16 : Sail.Int.toNatChecked (((16 : Nat) : Int).ediv 2) = 16 / 2 := rfl
      try rw [hdiv8]
      try rw [hdiv16]
      rw [hxv]; dsimp only
      rw [hy]; dsimp only
      rw [hyv]; dsimp only
      rw [hlrcpc]; dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, AArch64_MemSingle_read,
        Functor.map, EStateM.map, EStateM.bind, EStateM.pure]
      cases hlo : AArch64_MemSingle_read__1 va _ acc true false b with
      | error e t => rfl
      | ok lo mid =>
        dsimp only
        cases hhi : AArch64_MemSingle_read__1 (Sail.BitVec.addInt va _) _ acc true false mid with
        | error e t => rfl
        | ok hi fin => rfl
  have hp₁ := hpre s₁ u₁ q₁ v₁' b₁ (fu₁.trans fw₁) M₁ hl₁ hv₁ hw₁ hq₁ hx₁ hv₁' hy₁ hy₁'
  have hp₂ := hpre s₂ u₂ q₂ v₂' b₂ (fu₂.trans fw₂) M₂ hl₂ hv₂ hw₂ hq₂ hx₂ hv₂' hy₂ hy₂'
  rcases dataTranslation_cases c₁ (memOf s₁) (accessOf acc true) va nf with
    ⟨alt₀, pa₁, attrs₁, ng₁, gp₁, hsing₁, hok₁⟩ | hfaults₁
  · -- First half succeeds
    have hback₁ : ∀ alt ∈ (translate c₁ (memOf b₁) (accessOf acc true) va).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          (∀ i < n / 2, isMMIO (pa + i) = false) ∧ pa + n / 2 ≤ 2 ^ 56 ∧
          (∀ i < n / 2, ((applyUpdate c₁.ee b₁.mem alt.update).get? (pa + i)).isSome) ∧
          (∀ i < n / 2, ((applyUpdate c₁.ee b₂.mem alt.update).get? (pa + i)).isSome) := by
      intro alt halt
      rw [hmem₁, hsing₁, List.mem_singleton] at halt
      subst halt
      obtain ⟨h1, h2, h3, h4⟩ := backedOk₁ alt (by rw [hsing₁]; exact List.mem_singleton_self _)
        pa₁ attrs₁ ng₁ gp₁ hok₁
      rw [f₁.2.1, f₂.2.1]
      exact ⟨pa₁, attrs₁, ng₁, gp₁, hok₁, h1, h2, h3, h4⟩
    obtain ⟨lo₁, m₁, lo₂, m₂, es₁, es₂, alt₁, hm₁, hm₂, hev₁, hev₂, heveq₁, hmr₁, hmr₂,
        hmcs₁, hmcs₂, hmocc, halt₁, hmm₁, hmm₂⟩ :=
      memSingleRead_qty_pairWH false hreg₁ (f₁.1 ▸ hmde) (f₁.1 ▸ hhde) (f₁.1 ▸ htlb) (f₁.1 ▸ hrme)
        (f₂.1 ▸ hmde₂) (f₂.1 ▸ hhde₂) (f₂.1 ▸ htlb₂) (f₂.1 ▸ hrme₂)
        (f₁.1.symm ▸ f₂.1.symm ▸ hwregs) (f₁.2.2.2.1.trans (hcs.trans f₂.2.2.2.1.symm)) hbocc
        (fun p hp => by rw [f₁.2.1, f₂.2.1]; exact hmem p hp) (by rw [hmem₁]; exact htab₁)
        (inScope_same_regs_mem I₁ f₁.1 f₁.2.1) (inScope_same_regs_mem I₂ f₂.1 f₂.2.1)
        A M₁' M₂' hhalf5 (fun h => nomatch h) qty₁ hback₁
    have halt₁' : alt₁ ∈ (translate c₁ (memOf s₁) (accessOf acc true) va).alts := by
      rw [← hmem₁]; exact halt₁
    obtain ⟨htab₂, J₁, J₂, hbackedOk₂⟩ := hsecond alt₁ halt₁'
    have hm₁mem : m₁.mem = applyUpdate c₁.ee s₁.mem alt₁.update := hmm₁.trans (by rw [f₁.2.1])
    have hm₂mem : m₂.mem = applyUpdate c₁.ee s₂.mem alt₁.update := hmm₂.trans (by rw [f₂.2.1])
    have hm₁regs : m₁.regs = s₁.regs := hmr₁.trans f₁.1
    have hm₂regs : m₂.regs = s₂.regs := hmr₂.trans f₂.1
    have hm₁memOf : memOf m₁ = memOf { s₁ with mem := applyUpdate c₁.ee s₁.mem alt₁.update } := by
      unfold memOf; rw [hm₁mem]
    have hmem_mid : ∀ pa, pubMem pa → m₁.mem.get? pa = m₂.mem.get? pa := by
      rw [hm₁mem, hm₂mem]; exact applyUpdate_get?_agree_step c₁.ee hmem alt₁.update
    have J₁' : InScope m₁ (Sail.BitVec.addInt va (n / 2 : Nat)) acc c₂ :=
      inScope_same_regs_mem J₁ hm₁regs hm₁mem
    have J₂' : InScope m₂ (Sail.BitVec.addInt va (n / 2 : Nat)) acc c₂ :=
      inScope_same_regs_mem J₂ hm₂regs hm₂mem
    have Mm₁ : MemPremises m₁ :=
      ⟨hm₁regs ▸ M₁.lse2, hm₁regs ▸ M₁.noMTE2,
        (runVal_regs (alignmentEnforced_det s₁ I₁.execEL0) hm₁regs).trans M₁.noAlignCheck⟩
    have Mm₂ : MemPremises m₂ :=
      ⟨hm₂regs ▸ M₂.lse2, hm₂regs ▸ M₂.noMTE2,
        (runVal_regs (alignmentEnforced_det s₂ I₂.execEL0) hm₂regs).trans M₂.noAlignCheck⟩
    have hreg_m₁ : runVal (TranslationRegime EL0) m₁ = some .Regime_EL20 := by
      obtain ⟨_, hFI₁⟩ := cfgAt_facts I₁.cfg
      obtain ⟨_, hFM₁⟩ := cfgAt_facts (cfgAt_some_of_regs I₁.cfg hm₁regs)
      have hcreg : c₁.regime = .Regime_EL20 := by
        have h1 := hFI₁.regime; rw [hreg] at h1; exact Option.some.inj h1.symm
      exact hcreg ▸ hFM₁.regime
    rcases dataTranslation_cases c₂ (memOf { s₁ with mem := applyUpdate c₁.ee s₁.mem alt₁.update })
        (accessOf acc true) (Sail.BitVec.addInt va (n / 2 : Nat)) nf with
      ⟨alt₀', pa₂, attrs₂, ng₂, gp₂, hsing₂, hok₂⟩ | hfaults₂
    · -- Second half succeeds too
      left
      have hback₂ : ∀ alt ∈ (translate c₂ (memOf m₁) (accessOf acc true)
          (Sail.BitVec.addInt va (n / 2 : Nat))).alts,
          ∃ pa a g p, alt.outcome = .ok pa a g p ∧
            (∀ i < n / 2, isMMIO (pa + i) = false) ∧ pa + n / 2 ≤ 2 ^ 56 ∧
            (∀ i < n / 2, ((applyUpdate c₂.ee m₁.mem alt.update).get? (pa + i)).isSome) ∧
            (∀ i < n / 2, ((applyUpdate c₂.ee m₂.mem alt.update).get? (pa + i)).isSome) := by
        intro alt halt
        rw [hm₁memOf, hsing₂, List.mem_singleton] at halt
        subst halt
        obtain ⟨h1, h2, h3, h4⟩ := hbackedOk₂ alt (by rw [hsing₂]; exact List.mem_singleton_self _)
          pa₂ attrs₂ ng₂ gp₂ hok₂
        rw [hm₁mem, hm₂mem]
        exact ⟨pa₂, attrs₂, ng₂, gp₂, hok₂, h1, h2, h3, h4⟩
      obtain ⟨hi₁, t₁, hi₂, t₂, es₁', es₂', alt₂, ht₁, ht₂, hev₁', hev₂', heveq₂, htr₁, htr₂,
          htcs₁, htcs₂, htocc, halt₂, httm₁, httm₂⟩ :=
        memSingleRead_qty_pairWH false hreg_m₁ (hm₁regs ▸ hmde) (hm₁regs ▸ hhde) (hm₁regs ▸ htlb)
          (hm₁regs ▸ hrme)
          (hm₂regs ▸ hmde₂) (hm₂regs ▸ hhde₂) (hm₂regs ▸ htlb₂) (hm₂regs ▸ hrme₂)
          (hm₁regs.symm ▸ hm₂regs.symm ▸ hwregs)
          (hmcs₁.trans (f₁.2.2.2.1.trans (hcs.trans (f₂.2.2.2.1.symm.trans hmcs₂.symm)))) hmocc
          hmem_mid (by rw [hm₁memOf]; exact htab₂) J₁' J₂' A Mm₁ Mm₂ hhalf5
          (fun h => nomatch h) qty₂ hback₂
      have hbe₁ := LdstKit.bigEndian_run t₁ ((htr₁.trans hm₁regs) ▸ I₁.execEL0)
        ((htr₁.trans hm₁regs) ▸ I₁.aarch64) ((htr₁.trans hm₁regs) ▸ I₁.noA32)
        ((htr₁.trans hm₁regs) ▸ I₁.aa64el0)
      have hbe₂ := LdstKit.bigEndian_run t₂ ((htr₂.trans hm₂regs) ▸ I₂.execEL0)
        ((htr₂.trans hm₂regs) ▸ I₂.aarch64) ((htr₂.trans hm₂regs) ▸ I₂.noA32)
        ((htr₂.trans hm₂regs) ▸ I₂.aa64el0)
      have hbf₁ := frame_bigEndState t₁
      have hbf₂ := frame_bigEndState t₂
      have hbeocc := bigEndState_choiceOcc_eq
        (show WalkRegsEqHDE t₁.regs t₂.regs by rw [htr₁, htr₂, hm₁regs, hm₂regs]; exact hwregs)
        htocc
      rw [gpr] at hp₁ hp₂
      simp only [Functor.map, EStateM.map, bind, EStateM.bind, hm₁, ht₁, hbe₁, pure, EStateM.pure]
        at hp₁
      simp only [Functor.map, EStateM.map, bind, EStateM.bind, hm₂, ht₂, hbe₂, pure, EStateM.pure]
        at hp₂
      refine ⟨_, LdstKit.bigEndState t₁, _, LdstKit.bigEndState t₂,
        es₁ ++ es₁', es₂ ++ es₂', alt₁, alt₂, hp₁, hp₂, ?_, ?_, ?_,
        hbf₁.1.trans (htr₁.trans hm₁regs), hbf₂.1.trans (htr₂.trans hm₂regs),
        hbf₁.2.2.2.1.trans (htcs₁.trans (hmcs₁.trans f₁.2.2.2.1)),
        hbf₂.2.2.2.1.trans (htcs₂.trans (hmcs₂.trans f₂.2.2.2.1)),
        hbeocc, halt₁', by rw [← hm₁memOf]; exact halt₂,
        hbf₁.2.1.trans (httm₁.trans (by rw [hm₁mem])),
        hbf₂.2.1.trans (httm₂.trans (by rw [hm₂mem]))⟩
      · rw [hbf₁.2.2.1, hev₁', hev₁, f₁.2.2.1, List.append_assoc]
      · rw [hbf₂.2.2.1, hev₂', hev₂, f₂.2.2.1, List.append_assoc]
      · simp only [List.map_append, heveq₁, heveq₂]
    · -- Second half faults
      right
      obtain ⟨fault, t₁, t₂, es₁', es₂', _, _, ht₁, ht₂, hev₁', hev₂', heveq₂, _, _, _, _, hmp⟩ :=
        memSingleRead_qty_fault_pairWH false hreg_m₁ (hm₁regs ▸ hmde) (hm₁regs ▸ hhde)
          (hm₁regs ▸ htlb) (hm₁regs ▸ hrme)
          (hm₂regs ▸ hmde₂) (hm₂regs ▸ hhde₂) (hm₂regs ▸ htlb₂) (hm₂regs ▸ hrme₂)
          (hm₁regs.symm ▸ hm₂regs.symm ▸ hwregs)
          (hmcs₁.trans (f₁.2.2.2.1.trans (hcs.trans (f₂.2.2.2.1.symm.trans hmcs₂.symm)))) hmocc
          hmem_mid (by rw [hm₁memOf]; exact htab₂) J₁' J₂' A Mm₁ Mm₂
          (dataAbortReady_of_regs_eq hm₁regs D₁) (dataAbortReady_of_regs_eq hm₂regs D₂)
          hhalf5 qty₂ (by rw [hm₁memOf]; exact hfaults₂)
      simp only [Functor.map, EStateM.map, bind, EStateM.bind, hm₁, ht₁] at hp₁
      simp only [Functor.map, EStateM.map, bind, EStateM.bind, hm₂, ht₂] at hp₂
      refine ⟨fault, t₁, t₂, es₁ ++ es₁', es₂ ++ es₂', hp₁, hp₂, ?_, ?_, ?_, fun pa hpa => ?_⟩
      · rw [hev₁', hev₁, f₁.2.2.1, List.append_assoc, List.append_assoc]
      · rw [hev₂', hev₂, f₂.2.2.1, List.append_assoc, List.append_assoc]
      · simp only [List.map_append, heveq₁, heveq₂]
      · apply hmp pa
        unfold memOf at hpa ⊢
        rw [hm₁mem, hm₂mem]
        exact applyUpdate_getD_agree_step c₁.ee pa hpa alt₁.update
  · -- First half faults
    right
    obtain ⟨fault, t₁, t₂, es₁, es₂, _, _, hm₁, hm₂, hev₁, hev₂, heveq, _, _, _, _, hmp⟩ :=
      memSingleRead_qty_fault_pairWH false hreg₁ (f₁.1 ▸ hmde) (f₁.1 ▸ hhde) (f₁.1 ▸ htlb)
        (f₁.1 ▸ hrme)
        (f₂.1 ▸ hmde₂) (f₂.1 ▸ hhde₂) (f₂.1 ▸ htlb₂) (f₂.1 ▸ hrme₂)
        (f₁.1.symm ▸ f₂.1.symm ▸ hwregs)
        (f₁.2.2.2.1.trans (hcs.trans f₂.2.2.2.1.symm)) hbocc
        (fun p hp => by rw [f₁.2.1, f₂.2.1]; exact hmem p hp) (by rw [hmem₁]; exact htab₁)
        (inScope_same_regs_mem I₁ f₁.1 f₁.2.1) (inScope_same_regs_mem I₂ f₂.1 f₂.2.1)
        A M₁' M₂' (dataAbortReady_of_regs_eq f₁.1 D₁) (dataAbortReady_of_regs_eq f₂.1 D₂)
        hhalf5 qty₁ (by rw [hmem₁]; exact hfaults₁)
    simp only [Functor.map, EStateM.map, bind, EStateM.bind, hm₁] at hp₁
    simp only [Functor.map, EStateM.map, bind, EStateM.bind, hm₂] at hp₂
    refine ⟨fault, t₁, t₂, es₁, es₂, hp₁, hp₂, ?_, ?_, heveq,
      fun pa hpa => hmp pa (by unfold memOf; rw [f₁.2.1, f₂.2.1]; exact hpa)⟩
    · rw [hev₁, f₁.2.2.1]
    · rw [hev₂, f₂.2.2.1]

end IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH
