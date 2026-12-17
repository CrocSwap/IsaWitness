/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.TwoRunMemReadP
public import IsaWitness.Release.TwoRun.MemReadProof

/-!
# `Release.TwoRun.MemReadPProof`: aligned EL0 `Mem_read__1 ... true` (`LDP`) discharge (D1712 WS7)

Discharges the call-scoped pair-load memory-read pairing (`Forms.TwoRun.sldpOffset_decode_pair_at`)
for 8-byte-aligned 64-bit (`n = 16`) and 4-byte-aligned 32-bit (`n = 8`) EL0 GPR load-pairs
(`Mem.Call.readP va n acc true` = `Mem_read__1 va n acc true`), covering BOTH:
* `inQuantity16 va n = true`: single 16-byte/8-byte aligned read (`memReadP_qty_pair_both`), and
* `inQuantity16 va n = false`: 2x aligned half-width reads at `va` and `va + n / 2`
  (`memReadP_cross_pair_both`, e.g. `LDP` at `x0 + 8` / `x0 + 24` in `Secp256k1.Words.lessThanBit`),
including both normal-return backed non-MMIO RAM and Data Abort on either half.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.Grades
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- Per-load-pair half-aligned in-scope domain predicate (covering both `inQuantity16 va n = true`
single-read and `inQuantity16 va n = false` 2x half-width split, normal-return backed non-MMIO RAM
and translation faults on either half). -/
-- DEPRECATED (vacuous: unconstrained `r`); use `PairAlignedInScopeAtP` (`TwoRunLoadDischargedP`).
def PairAlignedInScopeAt (va : BitVec 64) (n : Nat) (tag : Bool) (s : State) : Prop :=
  isAligned va (n / 2) = true ∧
  ∀ (D : AccessDescriptor) (r : Regs),
    let acc := Mem.accGPR0 .MemOp_LOAD false false tag D r
    (inQuantity16 va n →
      ∃ c, InScope s va acc c ∧
        ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p →
            (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
            (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)) ∧
    (¬inQuantity16 va n →
      ∃ c₁ c₂, InScope s va acc c₁ ∧
        (∀ alt ∈ (translate c₁ (memOf s) (accessOf acc true) va).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p →
            (∀ i < n / 2, isMMIO (pa + i) = false) ∧ pa + n / 2 ≤ 2 ^ 56 ∧
            (∀ i < n / 2, ((applyUpdate c₁.ee s.mem alt.update).get? (pa + i)).isSome)) ∧
        ∀ alt₁ ∈ (translate c₁ (memOf s) (accessOf acc true) va).alts,
          let va₂ := Sail.BitVec.addInt va (n / 2 : Nat)
          let s' : State := { s with mem := applyUpdate c₁.ee s.mem alt₁.update }
          InScope s' va₂ acc c₂ ∧
            ∀ alt₂ ∈ (translate c₂ (memOf s') (accessOf acc true) va₂).alts,
              ∀ pa a g p, alt₂.outcome = .ok pa a g p →
                (∀ i < n / 2, isMMIO (pa + i) = false) ∧ pa + n / 2 ≤ 2 ^ 56 ∧
                (∀ i < n / 2, ((applyUpdate c₂.ee s'.mem alt₂.update).get? (pa + i)).isSome))

/-- Discharges `SPairAtE gradeEraseValue (FaultPostRel pubMem) S (fun _ _ => True)` for
`(Call.mem (Mem.Call.readP va n acc true)).run` on any `SLow S` pair in `PairAlignedInScopeAt`
(`n = 8 ∨ n = 16`, both `inQuantity16` and 2x half-width split, normal + fault), with ZERO open
`MemReadPair` premise. -/
theorem memReadP_spairAtE_discharged {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {inv : Regs → Prop}
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub)
    (va : BitVec 64) (n : Nat) (tag : Bool)
    (hn : n = 8 ∨ n = 16)
    (acc : AccessDescriptor)
    (hacc : ∃ D r, acc = Mem.accGPR0 .MemOp_LOAD false false tag D r)
    {s₁ s₂ : State}
    (hs : SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv }, LoadTableInv r₀ pubMem⟩ s₁ s₂)
    (hb₁ : PairAlignedInScopeAt va n tag s₁) (hb₂ : PairAlignedInScopeAt va n tag s₂) :
    SPairAtE gradeEraseValue (FaultPostRel pubMem)
      ⟨{ pub := pub, pubMem := pubMem, inv := inv }, LoadTableInv r₀ pubMem⟩
      (fun _ _ => True)
      (Call.mem (Mem.Call.readP va n acc true)).run
      (Call.mem (Mem.Call.readP va n acc true)).run s₁ s₂ := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨D, r, rfl⟩ := hacc
  obtain ⟨hA, hgpr⟩ := accGPR0_load_dataLoadAcc tag D r
  have hseeEq : Register.SEE.get s₁.regs = Register.SEE.get s₂.regs := by
    have := congrArg (fun q : Regs => Register.SEE.get q) (hs.1.regs _ hsee)
    simpa [Loc.copy, Register.SEE] using this
  have huregs : UserContentRegsEq s₁.regs s₂.regs :=
    userContentRegsEq_of_sysBaseline hs.2.1.baseline hs.2.2.baseline hseeEq
  have her : eraseValue = gradeEraseValue := funext eraseValue_eq_gradeEraseValue
  by_cases hqty : inQuantity16 va n
  · -- Single 16B/8B aligned-quantity read
    obtain ⟨c₁, I₁, hback₁⟩ := (hb₁.2 D r).1 hqty
    obtain ⟨c₂, I₂, hback₂⟩ := (hb₂.2 D r).1 hqty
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
      have htab := hs.2.1.tables va c₁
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
    rcases memReadP_qty_pair_both (hs.2.1.el20 s₁ hs.2.1.baseline) hs.2.1.mde hs.2.1.hde
        hs.2.1.tlbOff hs.2.1.rmeOff huregs hs.1.choice hs.1.occ hs.1.mem
        (hs.2.1.tables va c₁ _ I₁.cfg) I₁ I₂ hA hgpr
        (hs.2.1.memPrem s₁ hs.2.1.baseline) (hs.2.2.memPrem s₂ hs.2.2.baseline)
        (hs.2.1.abortReady s₁ hs.2.1.baseline) (hs.2.2.abortReady s₂ hs.2.2.baseline)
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
        (Mem_read__1 va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) true s₁)
        (Mem_read__1 va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) true s₂)
      rw [hmr₁, hmr₂]
      refine ⟨rfl, ⟨es₁ ++ [.takeException (some fault)], es₂ ++ [.takeException (some fault)],
        hev₁, hev₂, by simp only [List.map_append, List.map_cons, List.map_nil, ← her, heveq]⟩,
        fun pa hp => hmp pa (memOf_low hs.1 hp)⟩
  · -- 2x aligned half-width split (`¬inQuantity16 va n`)
    obtain ⟨c₁, c₂, I₁, hback₁, hsec₁⟩ := (hb₁.2 D r).2 hqty
    obtain ⟨c₁', c₂', I₂, hback₂, hsec₂⟩ := (hb₂.2 D r).2 hqty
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
      have htab := hs.2.1.tables va c₁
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
      have hlt₁' : LoadTableInv r₀ pubMem s₁' := loadTableInv_applyUpdate I₁.cfg halt₁ hs.2.1
      have htab₂ := hlt₁'.tables va₂ c₂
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
    rcases memReadP_cross_pair_both (hs.2.1.el20 s₁ hs.2.1.baseline) hs.2.1.mde hs.2.1.hde
        hs.2.1.tlbOff hs.2.1.rmeOff huregs hs.1.choice hs.1.occ hs.1.mem
        (hs.2.1.tables va c₁ _ I₁.cfg) I₁ I₂ hA hgpr
        (hs.2.1.memPrem s₁ hs.2.1.baseline) (hs.2.2.memPrem s₂ hs.2.2.baseline)
        (hs.2.1.abortReady s₁ hs.2.1.baseline) (hs.2.2.abortReady s₂ hs.2.2.baseline)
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
      have hlt₁' := loadTableInv_applyUpdate I₁.cfg halt₁ hs.2.1
      obtain ⟨htab₂, J₁, J₂, _⟩ := hsecond alt₁ halt₁
      have hlt₁'' := loadTableInv_applyUpdate J₁.cfg halt₂ hlt₁'
      have halt₁₂ : alt₁ ∈ (translate c₁ (memOf s₂)
          (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va).alts := by
        rw [htrMemEq₁]; exact halt₁
      have hlt₂' := loadTableInv_applyUpdate I₂.cfg halt₁₂ hs.2.2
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
      have hlt₂'' := loadTableInv_applyUpdate J₂.cfg halt₂₂ hlt₂'
      refine ⟨trivial, ⟨es₁, es₂, hev₁, hev₂, by rw [← her]; exact heveq⟩,
        ⟨⟨hr₁ ▸ hr₂ ▸ hs.1.regs, hcs₁.trans (hs.1.choice.trans hcs₂.symm), hocc',
          fun pa hp => by rw [htm₁, htm₂]; exact hmem₁₂ pa hp,
          hr₁ ▸ hs.1.inv, hr₂ ▸ hs.1.inv'⟩,
          loadTableInv_of_regs_mem_eq
            (s := { s₁ with mem := (applyUpdate c₂.ee (applyUpdate c₁.ee s₁.mem alt₁.update)
              alt₂.update) }) hr₁ htm₁ hlt₁'',
          loadTableInv_of_regs_mem_eq
            (s := { s₂ with mem := (applyUpdate c₂.ee (applyUpdate c₁.ee s₂.mem alt₁.update)
              alt₂.update) }) hr₂ htm₂ hlt₂''⟩⟩
    · show SResRelE gradeEraseValue (FaultPostRel pubMem) _ (fun _ _ => True) s₁ s₂
        (Mem_read__1 va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) true s₁)
        (Mem_read__1 va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) true s₂)
      rw [hmr₁, hmr₂]
      refine ⟨rfl, ⟨es₁ ++ [.takeException (some fault)], es₂ ++ [.takeException (some fault)],
        hev₁, hev₂, by simp only [List.map_append, List.map_cons, List.map_nil, ← her, heveq]⟩,
        fun pa hp => hmp pa (memOf_low hs.1 hp)⟩

end IsaWitness.Release.TwoRun
