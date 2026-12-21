/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.MemWriteReadyWH
import IsaWitness.ModelIface.Step.TwoRun.FetchPairHDE
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData

public import IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH

/-! Aligned single general-purpose loads preserve public memory agreement and erased events. -/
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

theorem memRead_aligned_pairWH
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
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (haligned : isAligned va n = true)
    (backed : ∀ alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c.ee s₁.mem alt.update).get? (pa + i)).isSome) ∧
        (∀ i < n, ((applyUpdate c.ee s₂.mem alt.update).get? (pa + i)).isSome)) :
    ∃ v₁ t₁ v₂ t₂ es₁ es₂ alt,
      Mem_read va n acc s₁ = .ok v₁ t₁ ∧
      Mem_read va n acc s₂ = .ok v₂ t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      t₁.regs = s₁.regs ∧ t₂.regs = s₂.regs ∧
      t₁.choiceState = s₁.choiceState ∧ t₂.choiceState = s₂.choiceState ∧
      t₁.choiceOcc = t₂.choiceOcc ∧
      alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      t₁.mem = applyUpdate c.ee s₁.mem alt.update ∧
      t₂.mem = applyUpdate c.ee s₂.mem alt.update := by
  have size5 : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
    rcases size with rfl | rfl | rfl | rfl <;> simp
  have sizeOk : ((n == 1) || ((n == 2) || ((n == 4) || ((n == 8) || (n == 16))))) = true := by
    rcases size with rfl | rfl | rfl | rfl <;> rfl
  have al : IsAligned__1 va (n : Int) = true :=
    isAligned1_of va n (by omega) (by unfold isAligned at haligned; simpa using haligned)
  have qty : inQuantity16 va n := inQuantity16_of_aligned size5 haligned
  have le16 : ((n : Int) ≤b 16) = true := by
    rcases size with rfl | rfl | rfl | rfl <;> rfl
  have not16 : (n == 16) = false := by rcases size with rfl | rfl | rfl | rfl <;> rfl
  -- Two prefix draws in Mem_read__2
  obtain ⟨l₁, u₁, u₂, hl₁, hl₂, fu₁, fu₂, huocc⟩ := occ_pair (site := 1640) hocc
  obtain ⟨_, hv₁, hv₂⟩ := undefConstraint_pair l₁
    (fu₁.2.2.2.1.trans (hcs.trans fu₂.2.2.2.1.symm))
  obtain ⟨l₂, q₁, q₂, hw₁, hw₂, fw₁, fw₂, hqocc⟩ := occ_pair (site := 1641) huocc
  obtain ⟨_, hq₁, hq₂⟩ := undefBvAt_pair l₂ (Sail.Int.toNatChecked ((n : Int) * 8))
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
  have hmem₂ : memOf q₂ = memOf s₂ := by unfold memOf; rw [f₂.2.1]
  obtain ⟨val₁, t₁, val₂, t₂, es₁, es₂, alt, hs₁, hs₂, hev₁, hev₂, heveq, hr₁, hr₂,
      hcs₁, hcs₂, hocc', halt, htm₁, htm₂⟩ :=
    memSingleRead_qty_pairWH false
      (by
        obtain ⟨_, hFI₁⟩ := cfgAt_facts I₁.cfg
        obtain ⟨_, hFQ₁⟩ := cfgAt_facts (inScope_same_regs_mem I₁ f₁.1 f₁.2.1).cfg
        have hcreg : c.regime = .Regime_EL20 := by
          have h1 := hFI₁.regime
          rw [hreg] at h1; exact Option.some.inj h1.symm
        exact hcreg ▸ hFQ₁.regime)
      (f₁.1 ▸ hmde) (f₁.1 ▸ hhde)
      (f₁.1 ▸ htlb) (f₁.1 ▸ hrme) (f₂.1 ▸ hmde₂) (f₂.1 ▸ hhde₂) (f₂.1 ▸ htlb₂) (f₂.1 ▸ hrme₂)
      (f₁.1.symm ▸ f₂.1.symm ▸ hwregs)
      (f₁.2.2.2.1.trans (hcs.trans f₂.2.2.2.1.symm)) hqocc
      (fun pa hp => by rw [f₁.2.1, f₂.2.1]; exact hmem pa hp)
      (by rw [hmem₁]; exact htab)
      (inScope_same_regs_mem I₁ f₁.1 f₁.2.1) (inScope_same_regs_mem I₂ f₂.1 f₂.2.1)
      A M₁' M₂' size5 (by simp) (inQuantity16_of_aligned size5 haligned)
      (by rw [hmem₁, f₁.2.1, f₂.2.1]; exact backed)
  -- BigEndian on t₁ and t₂
  have hbe₁ := LdstKit.bigEndian_run t₁ ((hr₁.trans f₁.1) ▸ I₁.execEL0)
    ((hr₁.trans f₁.1) ▸ I₁.aarch64) ((hr₁.trans f₁.1) ▸ I₁.noA32) ((hr₁.trans f₁.1) ▸ I₁.aa64el0)
  have hbe₂ := LdstKit.bigEndian_run t₂ ((hr₂.trans f₂.1) ▸ I₂.execEL0)
    ((hr₂.trans f₂.1) ▸ I₂.aarch64) ((hr₂.trans f₂.1) ▸ I₂.noA32) ((hr₂.trans f₂.1) ▸ I₂.aa64el0)
  have hbf₁ := frame_bigEndState t₁
  have hbf₂ := frame_bigEndState t₂
  have hbeocc := bigEndState_choiceOcc_eq (t₁ := t₁) (t₂ := t₂)
    (by rw [hr₁,hr₂,f₁.1,f₂.1]; exact hwregs) hocc'
  have hmr2_run : ∀ (s u q t : State) (cVal : Constraint)
      (bVal : BitVec (Sail.Int.toNatChecked ((n : Int) * 8)))
      (val : BitVec (n * 8)) (f : Frame s q) (M : MemPremises s)
      (hl : (occLabel 1640 : SailM ChoiceLabel) s = .ok l₁ u)
      (hv : undefined_Constraint l₁ () u = .ok cVal u)
      (hw : (occLabel 1641 : SailM ChoiceLabel) u = .ok l₂ q)
      (hq : undefined_bitvector_at l₂ (Sail.Int.toNatChecked ((n : Int) * 8)) q = .ok bVal q)
      (hs : AArch64_MemSingle_read__1 va n acc true false q = .ok val t)
      (hbe : BigEndian AccessType.AccessType_GPR t = .ok (LdstKit.bigEnd t.regs)
        (LdstKit.bigEndState t)),
      ∃ v, Mem_read va n acc s = .ok v (LdstKit.bigEndState t) := by
    intro s u q t cVal bVal val f M hl hv hw hq hs hbe
    have h2 : ∃ v, Mem_read__2 va n acc false false s = .ok v (LdstKit.bigEndState t) := by
      unfold Mem_read__2
      dsimp only
      rw [bind_okS (show (do let l ← occLabel 1640; undefined_Constraint l ()) s = .ok cVal u by
        simp only [bind, EStateM.bind, hl, hv])]
      rw [bind_okS (show (do let l ← occLabel 1641; Sail.BitVec.castWidth (m := n * 8) <$>
          undefined_bitvector_at l (Sail.Int.toNatChecked ((n : Int) * 8))) u =
          .ok (Sail.BitVec.castWidth bVal) q by
        simp only [bind, EStateM.bind, hw, Functor.map, EStateM.map, hq])]
      simp only [Bool.false_eq_true, ↓reduceIte, al, Bool.not_true, Bool.false_and, Bool.and_false,
        not16, pure_bind]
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
      have hsingle : ((HaveLSE2Ext () >>= fun b =>
            if b then AllInAlignedQuantity va (↑n) 16 else pure false) >>= fun w =>
          if w then Sail.BitVec.castWidth (m := n * 8) <$>
            AArch64_MemSingle_read__1 va n acc true false
          else Sail.BitVec.castWidth (m := n * 8) <$>
            AArch64_MemSingle_read__1 va n acc true false) q =
          .ok (Sail.BitVec.castWidth (m := n * 8) val) t := by
        rw [bind_okS hlse]; simp only [↓reduceIte, Functor.map, EStateM.map, hs]
      rw [bind_okS hsingle, gpr, bind_okS hbe]
      exact ⟨_, rfl⟩
    obtain ⟨v, hv2⟩ := h2
    refine ⟨Sail.BitVec.castWidth v, ?_⟩
    unfold Mem_read
    rw [bind_okS (show ArmFull.assert _ _ s = .ok () s by
      rcases size with rfl | rfl | rfl | rfl <;> rfl)]
    simp only [Functor.map, EStateM.map, hv2]
  obtain ⟨out₁, hmr₁⟩ := hmr2_run s₁ u₁ q₁ t₁ _ _ val₁ f₁ M₁ hl₁ hv₁ hw₁ hq₁ hs₁ hbe₁
  obtain ⟨out₂, hmr₂⟩ := hmr2_run s₂ u₂ q₂ t₂ _ _ val₂ f₂ M₂ hl₂ hv₂ hw₂ hq₂ hs₂ hbe₂
  refine ⟨out₁, LdstKit.bigEndState t₁, out₂, LdstKit.bigEndState t₂, es₁, es₂, alt, hmr₁, hmr₂,
    ?_, ?_, heveq, hbf₁.1.trans (hr₁.trans f₁.1), hbf₂.1.trans (hr₂.trans f₂.1),
    hbf₁.2.2.2.1.trans (hcs₁.trans f₁.2.2.2.1), hbf₂.2.2.2.1.trans (hcs₂.trans f₂.2.2.2.1),
    hbeocc, by rw [← hmem₁]; exact halt,
    hbf₁.2.1.trans (htm₁.trans (by rw [f₁.2.1])),
    hbf₂.2.1.trans (htm₂.trans (by rw [f₂.2.1]))⟩
  · rw [hbf₁.2.2.1, hev₁, f₁.2.2.1]
  · rw [hbf₂.2.2.1, hev₂, f₂.2.2.1]


open IsaWitness.ModelIface.Step.TwoRun.MemWritePairWH

def Backed (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Prop :=
  ∃ c, InScope s va acc c ∧
    ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome

theorem scalar {pub : Nat → Prop} {s t : State} {acc : AccessDescriptor}
    {va : BitVec 64} {n : Nat} (r : Related pub s t)
    (tables : ∀ q c ac, cfgAt s q = some c →
      ∀ a ∈ (translate c (memOf s) ac q).reads, ∀ i < 8, pub (a + i))
    (bs : Backed s va n acc) (bt : Backed t va n acc)
    (A : DataLoadAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (align : isAligned va n = true) :
    ∃ a x b y, (Mem.Call.read va n acc).run s = .ok a x ∧
      (Mem.Call.read va n acc).run t = .ok b y ∧ x.regs = s.regs ∧ y.regs = t.regs ∧
      x.choiceState = y.choiceState ∧ x.choiceOcc = y.choiceOcc ∧
      (∀ pa, pub pa → x.mem.get? pa = y.mem.get? pa) ∧
      IsaWitness.Std.TwoRun.SameObs eraseValue s x t y := by
  obtain ⟨c,I,h⟩ := bs
  obtain ⟨d,J,k⟩ := bt
  have cfg := cfgAt_eq_of_walkRegsEqHDE (s₁ := s) (s₂ := t) r.regs va
  rw [I.cfg,J.cfg, Option.some.injEq] at cfg
  subst d
  have tab := tables va c (accessOf acc true) I.cfg
  have same : translate c (memOf t) (accessOf acc true) va =
      translate c (memOf s) (accessOf acc true) va := by
    apply readSetLocal
    intro e he i hi
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [r.mem _ (tab _ he i hi)]
  rw [same] at k
  have back : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) ∧
        (∀ i < n, ((applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome) := by
    intro alt ha
    obtain ⟨pa,a,g,p,ok,ram,bound,ls⟩ := h alt ha
    obtain ⟨pb,b,j,q,ok',_,_,lt⟩ := k alt ha
    rw [ok] at ok'
    cases ok'
    exact ⟨_,_,_,_,ok,ram,bound,ls,lt⟩
  obtain ⟨a,x,b,y,e,f,alt,hx,hy,ex,ey,ef,rx,ry,cx,cy,occ,_,mx,my⟩ :=
    memRead_aligned_pairWH r.left.regime r.left.mde r.left.hde r.left.tlb r.left.rme
      r.right.mde r.right.hde r.right.tlb r.right.rme r.regs r.choice r.counters r.mem
      tab I J A gpr r.left.mem r.right.mem size align back
  refine ⟨a,x,b,y,hx,hy,rx,ry,cx.trans (r.choice.trans cy.symm),occ,?_,e,f,ex,ey,ef⟩
  intro pa hp
  rw [mx,my]
  exact applyUpdate_get?_agree_step c.ee r.mem alt.update pa hp

end IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH
end
