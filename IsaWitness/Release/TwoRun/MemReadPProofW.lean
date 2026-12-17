/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemReadPProofY
public import IsaWitness.ModelIface.Step.Export.TwoRunMemReadPW

/-!
# `Release.TwoRun.MemReadPProofW`: the LDP memory-read discharge without `LoadTableInv` (CT0 O9b)

`memReadP_spairAtE_dischargedW` is `memReadP_spairAtE_dischargedY` for any state invariant
`sinv`, with `LoadTableInv r₀ pubMem` replaced by:
* `LoadReady pubMem s` at every `sinv` state (`hready`): the per-state facts the read pair uses
  (`TablesPublic`, the EL2&0 regime, `MDE`/`HDE` clear, no TLB, no RME, `MemPremises`,
  `DataAbortReady`), with no quantifier over other register files;
* `WalkRegsEq` of related pairs (`hwalk`) in place of `UserContentRegsEq`, through
  `MemReadPPairW` (O11-load). At the CT0 chain labels it is `O13b`'s `WalkRegsEq` from `WalkBase`;
  `UserContentRegsEq` is not derivable there (`_EDSCR` is outside `cyclePubE`).
`sinv` must survive a read walk's leaf update (`hYup`) and register- and memory-preserving steps
(`hYeq`), as `LoadTableInv ∧ Y` does. Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.Grades
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr IsaWitness.ModelIface.Step.TwoRun.MemReadPPairW
set_option autoImplicit false

/-- The per-state facts of a state where an EL0 GPR load's two-run pair applies (the per-state
fields of `LoadTableInv`, without its baseline and its quantifiers over register files). -/
structure LoadReady (pubMem : Nat → Prop) (s : State) : Prop where
  tables : TablesPublic pubMem s
  el20 : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20
  mde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1
  hde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1
  tlbOff : Register.__tlb_enabled.get s.regs = false
  rmeOff : featureAt s.regs .FEAT_RME = false
  memPrem : MemPremises s
  abortReady : DataAbortReady s

/-- `memReadP_spairAtE_dischargedY` at any state invariant `sinv` giving `LoadReady`, with
`WalkRegsEq` of related pairs in place of `LoadTableInv`'s shared baseline. -/
theorem memReadP_spairAtE_dischargedW {pub : List Loc} {pubMem : Nat → Prop}
    {inv : Regs → Prop} {sinv : State → Prop}
    (hready : ∀ s, sinv s → LoadReady pubMem s)
    (hwalk : ∀ s₁ s₂, SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv }, sinv⟩ s₁ s₂ →
      WalkRegsEq s₁.regs s₂.regs)
    (hYeq : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → sinv s → sinv t)
    (hYup : ∀ (s : State) (va : BitVec 64) (c : Cfg) (acc : Access) (alt : Alt),
      sinv s → cfgAt s va = some c → acc.write = false →
      alt ∈ (translate c (memOf s) acc va).alts →
      sinv { s with mem := applyUpdate c.ee s.mem alt.update })
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (va : BitVec 64) (n : Nat) (tag : Bool)
    (hn : n = 8 ∨ n = 16)
    (acc : AccessDescriptor)
    (hacc : ∃ D r, acc = Mem.accGPR0 .MemOp_LOAD false false tag D r ∧ AccRegsOk r)
    {s₁ s₂ : State}
    (hs : SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv }, sinv⟩ s₁ s₂)
    (hb₁ : PairAlignedInScopeAtP va n tag s₁) (hb₂ : PairAlignedInScopeAtP va n tag s₂) :
    SPairAtE gradeEraseValue (FaultPostRel pubMem)
      ⟨{ pub := pub, pubMem := pubMem, inv := inv }, sinv⟩
      (fun _ _ => True)
      (Call.mem (Mem.Call.readP va n acc true)).run
      (Call.mem (Mem.Call.readP va n acc true)).run s₁ s₂ := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨D, r, rfl, hr⟩ := hacc
  obtain ⟨hA, hgpr⟩ := accGPR0_load_dataLoadAcc tag D r
  have hwregs : WalkRegsEq s₁.regs s₂.regs := hwalk s₁ s₂ hs
  have hR₁ := hready s₁ hs.2.1
  have hR₂ := hready s₂ hs.2.2
  have her : eraseValue = gradeEraseValue := funext eraseValue_eq_gradeEraseValue
  by_cases hqty : inQuantity16 va n
  · -- Single 16B/8B aligned-quantity read
    obtain ⟨c₁, I₁, hback₁⟩ := (hb₁.2 D r hr).1 hqty
    obtain ⟨c₂, I₂, hback₂⟩ := (hb₂.2 D r hr).1 hqty
    have hcfgEq : c₂ = c₁ := by
      have htr : cfgAt s₂ va = cfgAt s₁ va :=
        IsaWitness.Export.C2.cfgAtControlLocal s₁ s₂ va (fun l hl => hs.1.regs l (hctl l hl))
      rw [I₁.cfg, I₂.cfg] at htr
      exact Option.some.inj htr
    rw [hcfgEq] at I₂ hback₂
    have htrMemEq : translate c₁ (memOf s₂)
        (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va =
        translate c₁ (memOf s₁)
          (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va := by
      have htab := hR₁.tables va c₁
        (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) I₁.cfg
      exact readSetLocal c₁ _ va (memOf s₁) (memOf s₂)
        (fun a ha i hi => memOf_low hs.1 (htab a ha i hi))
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
    rcases memReadP_qty_pair_bothW hR₁.el20 hR₁.mde hR₁.hde
        hR₁.tlbOff hR₁.rmeOff hwregs hs.1.choice hs.1.occ hs.1.mem
        (hR₁.tables va c₁ _ I₁.cfg) I₁ I₂ hA hgpr
        hR₁.memPrem hR₂.memPrem
        hR₁.abortReady hR₂.abortReady
        hn hb₁.1 hqty hbackedOk with
      ⟨v₁, t₁, v₂, t₂, es₁, es₂, alt, hmr₁, hmr₂, hev₁, hev₂, heveq, hr₁, hr₂,
        hcs₁, hcs₂, hocc', halt, htm₁, htm₂⟩ |
      ⟨fault, t₁, t₂, es₁, es₂, _, _, hmr₁, hmr₂, hev₁, hev₂, heveq, _, _, _, _, hmp⟩
    · show SResRelE gradeEraseValue (FaultPostRel pubMem) _ (fun _ _ => True) s₁ s₂
        (Mem_read__1 va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) true s₁)
        (Mem_read__1 va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) true s₂)
      rw [hmr₁, hmr₂]
      refine ⟨trivial, ⟨es₁, es₂, hev₁, hev₂, by rw [← her]; exact heveq⟩,
        ⟨⟨hr₁ ▸ hr₂ ▸ hs.1.regs, hcs₁.trans (hs.1.choice.trans hcs₂.symm), hocc',
          fun pa hp => by rw [htm₁, htm₂]; exact applyUpdate_get?_agree hs.1.mem alt.update pa hp,
          hr₁ ▸ hs.1.inv, hr₂ ▸ hs.1.inv'⟩, ?_, ?_⟩⟩
      · exact hYeq { s₁ with mem := applyUpdate c₁.ee s₁.mem alt.update } t₁ hr₁ htm₁
          (hYup _ _ _ _ _ hs.2.1 I₁.cfg hA.write halt)
      · have halt₂ : alt ∈ (translate c₁ (memOf s₂)
            (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va).alts := by
          rw [htrMemEq]; exact halt
        exact hYeq { s₂ with mem := applyUpdate c₁.ee s₂.mem alt.update } t₂ hr₂ htm₂
          (hYup _ _ _ _ _ hs.2.2 I₂.cfg hA.write halt₂)
    · show SResRelE gradeEraseValue (FaultPostRel pubMem) _ (fun _ _ => True) s₁ s₂
        (Mem_read__1 va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) true s₁)
        (Mem_read__1 va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) true s₂)
      rw [hmr₁, hmr₂]
      refine ⟨rfl, ⟨es₁ ++ [.takeException (some fault)], es₂ ++ [.takeException (some fault)],
        hev₁, hev₂, by simp only [List.map_append, List.map_cons, List.map_nil, ← her, heveq]⟩,
        fun pa hp => hmp pa (memOf_low hs.1 hp)⟩
  · -- 2x aligned half-width split (`¬inQuantity16 va n`)
    obtain ⟨c₁, c₂, I₁, hback₁, hsec₁⟩ := (hb₁.2 D r hr).2 hqty
    obtain ⟨c₁', c₂', I₂, hback₂, hsec₂⟩ := (hb₂.2 D r hr).2 hqty
    have hcfg₁ : c₁' = c₁ := by
      have htr : cfgAt s₂ va = cfgAt s₁ va :=
        IsaWitness.Export.C2.cfgAtControlLocal s₁ s₂ va (fun l hl => hs.1.regs l (hctl l hl))
      rw [I₁.cfg, I₂.cfg] at htr
      exact Option.some.inj htr
    rw [hcfg₁] at I₂ hback₂ hsec₂
    have htrMemEq₁ : translate c₁ (memOf s₂)
        (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va =
        translate c₁ (memOf s₁)
          (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va := by
      have htab := hR₁.tables va c₁
        (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) I₁.cfg
      exact readSetLocal c₁ _ va (memOf s₁) (memOf s₂)
        (fun a ha i hi => memOf_low hs.1 (htab a ha i hi))
    have hbackedOk₁ : ∀ alt ∈ (translate c₁ (memOf s₁)
        (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < n / 2, isMMIO (pa + i) = false) ∧ pa + n / 2 ≤ 2 ^ 56 ∧
          (∀ i < n / 2, ((applyUpdate c₁.ee s₁.mem alt.update).get? (pa + i)).isSome) ∧
          (∀ i < n / 2, ((applyUpdate c₁.ee s₂.mem alt.update).get? (pa + i)).isSome) := by
      intro alt halt pa a g p hok
      obtain ⟨hmmio, hwrap, hpres₁⟩ := hback₁ alt halt pa a g p hok
      obtain ⟨_, _, hpres₂⟩ := hback₂ alt (by rw [htrMemEq₁]; exact halt) pa a g p hok
      exact ⟨hmmio, hwrap, hpres₁, hpres₂⟩
    have hsecond : ∀ alt₁ ∈ (translate c₁ (memOf s₁)
        (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va).alts,
        let va₂ := Sail.BitVec.addInt va (n / 2 : Nat)
        let m₁' := applyUpdate c₁.ee s₁.mem alt₁.update
        let m₂' := applyUpdate c₁.ee s₂.mem alt₁.update
        (∀ a ∈ (translate c₂ (memOf { s₁ with mem := m₁' })
            (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va₂).reads,
          ∀ i < 8, pubMem (a + i)) ∧
        InScope { s₁ with mem := m₁' } va₂ (Mem.accGPR0 .MemOp_LOAD false false tag D r) c₂ ∧
        InScope { s₂ with mem := m₂' } va₂ (Mem.accGPR0 .MemOp_LOAD false false tag D r) c₂ ∧
        ∀ alt₂ ∈ (translate c₂ (memOf { s₁ with mem := m₁' })
            (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va₂).alts,
          ∀ pa a g p, alt₂.outcome = .ok pa a g p →
            (∀ i < n / 2, isMMIO (pa + i) = false) ∧ pa + n / 2 ≤ 2 ^ 56 ∧
            (∀ i < n / 2, ((applyUpdate c₂.ee m₁' alt₂.update).get? (pa + i)).isSome) ∧
            (∀ i < n / 2, ((applyUpdate c₂.ee m₂' alt₂.update).get? (pa + i)).isSome) := by
      intro alt₁ halt₁
      let va₂ := Sail.BitVec.addInt va (n / 2 : Nat)
      let s₁' : State := { s₁ with mem := applyUpdate c₁.ee s₁.mem alt₁.update }
      let s₂' : State := { s₂ with mem := applyUpdate c₁.ee s₂.mem alt₁.update }
      obtain ⟨J₁, hback₁₂⟩ := hsec₁ alt₁ halt₁
      obtain ⟨J₂', hback₂₂⟩ := hsec₂ alt₁ (by rw [htrMemEq₁]; exact halt₁)
      have hcfg₂ : c₂' = c₂ := by
        have htr : cfgAt s₂' va₂ = cfgAt s₁' va₂ :=
          IsaWitness.Export.C2.cfgAtControlLocal s₁' s₂' va₂ (fun l hl => hs.1.regs l (hctl l hl))
        rw [J₁.cfg, J₂'.cfg] at htr
        exact Option.some.inj htr
      have J₂ : InScope s₂' va₂ (Mem.accGPR0 .MemOp_LOAD false false tag D r) c₂ := hcfg₂ ▸ J₂'
      have htab₂ := (hready s₁' (hYup _ _ _ _ _ hs.2.1 I₁.cfg hA.write halt₁)).tables va₂ c₂
        (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) J₁.cfg
      have hmem' : ∀ pa, pubMem pa → s₁'.mem.get? pa = s₂'.mem.get? pa :=
        applyUpdate_get?_agree hs.1.mem alt₁.update
      have htrMemEq₂ : translate c₂ (memOf s₂')
          (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va₂ =
          translate c₂ (memOf s₁')
            (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va₂ :=
        readSetLocal c₂ _ va₂ (memOf s₁') (memOf s₂') fun a ha i hi => by
          unfold memOf; simp only [Std.ExtHashMap.getD_eq_getD_getElem?,
            ← Std.ExtHashMap.get?_eq_getElem?, hmem' (a + i) (htab₂ a ha i hi)]
      refine ⟨htab₂, J₁, J₂, fun alt₂ halt₂ pa a g p hok => ?_⟩
      obtain ⟨hmmio, hwrap, hpres₁⟩ := hback₁₂ alt₂ halt₂ pa a g p hok
      have hback₂₂' : ∀ alt₂ ∈ (translate c₂ (memOf s₂')
            (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va₂).alts,
          ∀ pa a g p, alt₂.outcome = .ok pa a g p →
            (∀ i < n / 2, isMMIO (pa + i) = false) ∧ pa + n / 2 ≤ 2 ^ 56 ∧
            (∀ i < n / 2, ((applyUpdate c₂.ee s₂'.mem alt₂.update).get? (pa + i)).isSome) :=
        hcfg₂ ▸ hback₂₂
      obtain ⟨_, _, hpres₂⟩ := hback₂₂' alt₂ (by rw [htrMemEq₂]; exact halt₂) pa a g p hok
      exact ⟨hmmio, hwrap, hpres₁, hpres₂⟩
    rcases memReadP_cross_pair_bothW hR₁.el20 hR₁.mde hR₁.hde
        hR₁.tlbOff hR₁.rmeOff hwregs hs.1.choice hs.1.occ hs.1.mem
        (hR₁.tables va c₁ _ I₁.cfg) I₁ I₂ hA hgpr
        hR₁.memPrem hR₂.memPrem
        hR₁.abortReady hR₂.abortReady
        hn hb₁.1 hqty hbackedOk₁ hsecond with
      ⟨v₁, t₁, v₂, t₂, es₁, es₂, alt₁, alt₂, hmr₁, hmr₂, hev₁, hev₂, heveq, hr₁, hr₂,
        hcs₁, hcs₂, hocc', halt₁, halt₂, htm₁, htm₂⟩ |
      ⟨fault, t₁, t₂, es₁, es₂, hmr₁, hmr₂, hev₁, hev₂, heveq, hmp⟩
    · show SResRelE gradeEraseValue (FaultPostRel pubMem) _ (fun _ _ => True) s₁ s₂
        (Mem_read__1 va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) true s₁)
        (Mem_read__1 va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) true s₂)
      rw [hmr₁, hmr₂]
      have hmem₁₂ : ∀ pa, pubMem pa →
          (applyUpdate c₂.ee (applyUpdate c₁.ee s₁.mem alt₁.update) alt₂.update).get? pa =
          (applyUpdate c₂.ee (applyUpdate c₁.ee s₂.mem alt₁.update) alt₂.update).get? pa :=
        applyUpdate_get?_agree (applyUpdate_get?_agree hs.1.mem alt₁.update) alt₂.update
      obtain ⟨htab₂, J₁, J₂, _⟩ := hsecond alt₁ halt₁
      have halt₁₂ : alt₁ ∈ (translate c₁ (memOf s₂)
          (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va).alts := by
        rw [htrMemEq₁]; exact halt₁
      have htrMemEq₂ : translate c₂ (memOf { s₂ with mem := applyUpdate c₁.ee s₂.mem alt₁.update })
          (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true)
          (Sail.BitVec.addInt va (n / 2 : Nat)) =
          translate c₂ (memOf { s₁ with mem := applyUpdate c₁.ee s₁.mem alt₁.update })
            (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true)
            (Sail.BitVec.addInt va (n / 2 : Nat)) :=
        readSetLocal c₂ _ _ _ _ fun a ha i hi => by
          unfold memOf; simp only [Std.ExtHashMap.getD_eq_getD_getElem?,
            ← Std.ExtHashMap.get?_eq_getElem?,
            applyUpdate_get?_agree hs.1.mem alt₁.update (a + i) (htab₂ a ha i hi)]
      have halt₂₂ : alt₂ ∈ (translate c₂
          (memOf { s₂ with mem := applyUpdate c₁.ee s₂.mem alt₁.update })
          (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true)
          (Sail.BitVec.addInt va (n / 2 : Nat))).alts := by
        rw [htrMemEq₂]; exact halt₂
      have hY₁'' := hYup _ _ _ _ _ (hYup _ _ _ _ _ hs.2.1 I₁.cfg hA.write halt₁)
        J₁.cfg hA.write halt₂
      have hY₂'' := hYup _ _ _ _ _ (hYup _ _ _ _ _ hs.2.2 I₂.cfg hA.write halt₁₂)
        J₂.cfg hA.write halt₂₂
      refine ⟨trivial, ⟨es₁, es₂, hev₁, hev₂, by rw [← her]; exact heveq⟩,
        ⟨⟨hr₁ ▸ hr₂ ▸ hs.1.regs, hcs₁.trans (hs.1.choice.trans hcs₂.symm), hocc',
          fun pa hp => by rw [htm₁, htm₂]; exact hmem₁₂ pa hp,
          hr₁ ▸ hs.1.inv, hr₂ ▸ hs.1.inv'⟩,
          hYeq { s₁ with mem := (applyUpdate c₂.ee (applyUpdate c₁.ee s₁.mem alt₁.update)
            alt₂.update) } t₁ hr₁ htm₁ hY₁'',
          hYeq { s₂ with mem := (applyUpdate c₂.ee (applyUpdate c₁.ee s₂.mem alt₁.update)
            alt₂.update) } t₂ hr₂ htm₂ hY₂''⟩⟩
    · show SResRelE gradeEraseValue (FaultPostRel pubMem) _ (fun _ _ => True) s₁ s₂
        (Mem_read__1 va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) true s₁)
        (Mem_read__1 va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) true s₂)
      rw [hmr₁, hmr₂]
      refine ⟨rfl, ⟨es₁ ++ [.takeException (some fault)], es₂ ++ [.takeException (some fault)],
        hev₁, hev₂, by simp only [List.map_append, List.map_cons, List.map_nil, ← her, heveq]⟩,
        fun pa hp => hmp pa (memOf_low hs.1 hp)⟩


end IsaWitness.Release.TwoRun
