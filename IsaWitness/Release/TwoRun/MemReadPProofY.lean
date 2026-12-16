/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemReadPProof

/-!
# `Release.TwoRun.MemReadPProofY`: the LDP memory-read discharge at `LoadTableInv ∧ Y` (CT0 O9b)

`memReadP_spairAtE_dischargedY`: `MemReadPProof.memReadP_spairAtE_discharged` with the state
invariant `LoadTableInv r₀ pubMem ∧ Y`, for any `Y` kept by states with the same registers and
memory (`hYeq`) and by a translation walk's leaf update (`hYup`, the hardware access-flag write of
an alternative of a read walk at a configured VA). These are the two facts `LoadTableInv` has
(`loadTableInv_of_regs_mem_eq`, `loadTableInv_applyUpdate`). A normal read outcome keeps the
registers and applies the walk's update (one alternative, or two for the half-width split), so
`Y` holds after it. The proof is `memReadP_spairAtE_discharged`'s, with `Y` carried at each output
point. The alignment premise is `PairReadScope`, the same predicate as `PairAlignedInScopeAt`
with its body exposed here. With `CycleDecLdpR.ldp_decodeExecute_spairR` this gives the LDP
decode step at a scope `Y` that carries the card's alignment facts. Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.Grades
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- `MemReadPProof.PairAlignedInScopeAt`, restated with an exposed body (same text) so that this
module can take it apart: the pair read's half alignment and, for each access descriptor, the
in-scope translation of the one 16-byte quantity or of both halves, every normal alternative backed
non-MMIO RAM. -/
@[expose] def PairReadScope (va : BitVec 64) (n : Nat) (tag : Bool) (s : State) : Prop :=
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

/-- `memReadP_spairAtE_discharged` at the state invariant `LoadTableInv r₀ pubMem ∧ Y`. -/
theorem memReadP_spairAtE_dischargedY {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {inv : Regs → Prop} {Y : State → Prop}
    (hYeq : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → Y s → Y t)
    (hYup : ∀ (s : State) (va : BitVec 64) (c : Cfg) (acc : Access) (alt : Alt),
      LoadTableInv r₀ pubMem s → Y s → cfgAt s va = some c → acc.write = false →
      alt ∈ (translate c (memOf s) acc va).alts →
      Y { s with mem := applyUpdate c.ee s.mem alt.update })
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub)
    (va : BitVec 64) (n : Nat) (tag : Bool)
    (hn : n = 8 ∨ n = 16)
    (acc : AccessDescriptor)
    (hacc : ∃ D r, acc = Mem.accGPR0 .MemOp_LOAD false false tag D r)
    {s₁ s₂ : State}
    (hs : SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv },
      fun s => LoadTableInv r₀ pubMem s ∧ Y s⟩ s₁ s₂)
    (hb₁ : PairReadScope va n tag s₁) (hb₂ : PairReadScope va n tag s₂) :
    SPairAtE gradeEraseValue (FaultPostRel pubMem)
      ⟨{ pub := pub, pubMem := pubMem, inv := inv }, fun s => LoadTableInv r₀ pubMem s ∧ Y s⟩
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
    userContentRegsEq_of_sysBaseline hs.2.1.1.baseline hs.2.2.1.baseline hseeEq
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
      have htab := hs.2.1.1.tables va c₁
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
    rcases memReadP_qty_pair_both (hs.2.1.1.el20 s₁ hs.2.1.1.baseline) hs.2.1.1.mde hs.2.1.1.hde
        hs.2.1.1.tlbOff hs.2.1.1.rmeOff huregs hs.1.choice hs.1.occ hs.1.mem
        (hs.2.1.1.tables va c₁ _ I₁.cfg) I₁ I₂ hA hgpr
        (hs.2.1.1.memPrem s₁ hs.2.1.1.baseline) (hs.2.2.1.memPrem s₂ hs.2.2.1.baseline)
        (hs.2.1.1.abortReady s₁ hs.2.1.1.baseline) (hs.2.2.1.abortReady s₂ hs.2.2.1.baseline)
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
      · exact ⟨loadTableInv_of_regs_mem_eq
          (s := { s₁ with mem := applyUpdate c₁.ee s₁.mem alt.update }) hr₁ htm₁
          (loadTableInv_applyUpdate I₁.cfg halt hs.2.1.1),
          hYeq { s₁ with mem := applyUpdate c₁.ee s₁.mem alt.update } t₁ hr₁ htm₁
            (hYup _ _ _ _ _ hs.2.1.1 hs.2.1.2 I₁.cfg hA.write halt)⟩
      · have halt₂ : alt ∈ (translate c₁ (memOf s₂)
            (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va).alts := by
          rw [htrMemEq]; exact halt
        exact ⟨loadTableInv_of_regs_mem_eq
          (s := { s₂ with mem := applyUpdate c₁.ee s₂.mem alt.update }) hr₂ htm₂
          (loadTableInv_applyUpdate I₂.cfg halt₂ hs.2.2.1),
          hYeq { s₂ with mem := applyUpdate c₁.ee s₂.mem alt.update } t₂ hr₂ htm₂
            (hYup _ _ _ _ _ hs.2.2.1 hs.2.2.2 I₂.cfg hA.write halt₂)⟩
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
      have htab := hs.2.1.1.tables va c₁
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
      have hlt₁' : LoadTableInv r₀ pubMem s₁' := loadTableInv_applyUpdate I₁.cfg halt₁ hs.2.1.1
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
    rcases memReadP_cross_pair_both (hs.2.1.1.el20 s₁ hs.2.1.1.baseline) hs.2.1.1.mde hs.2.1.1.hde
        hs.2.1.1.tlbOff hs.2.1.1.rmeOff huregs hs.1.choice hs.1.occ hs.1.mem
        (hs.2.1.1.tables va c₁ _ I₁.cfg) I₁ I₂ hA hgpr
        (hs.2.1.1.memPrem s₁ hs.2.1.1.baseline) (hs.2.2.1.memPrem s₂ hs.2.2.1.baseline)
        (hs.2.1.1.abortReady s₁ hs.2.1.1.baseline) (hs.2.2.1.abortReady s₂ hs.2.2.1.baseline)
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
      have hlt₁' := loadTableInv_applyUpdate I₁.cfg halt₁ hs.2.1.1
      obtain ⟨htab₂, J₁, J₂, _⟩ := hsecond alt₁ halt₁
      have hlt₁'' := loadTableInv_applyUpdate J₁.cfg halt₂ hlt₁'
      have halt₁₂ : alt₁ ∈ (translate c₁ (memOf s₂)
          (accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true) va).alts := by
        rw [htrMemEq₁]; exact halt₁
      have hlt₂' := loadTableInv_applyUpdate I₂.cfg halt₁₂ hs.2.2.1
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
      have hY₁'' := hYup _ _ _ _ _ hlt₁' (hYup _ _ _ _ _ hs.2.1.1 hs.2.1.2 I₁.cfg hA.write halt₁)
        J₁.cfg hA.write halt₂
      have hY₂'' := hYup _ _ _ _ _ hlt₂' (hYup _ _ _ _ _ hs.2.2.1 hs.2.2.2 I₂.cfg hA.write halt₁₂)
        J₂.cfg hA.write halt₂₂
      refine ⟨trivial, ⟨es₁, es₂, hev₁, hev₂, by rw [← her]; exact heveq⟩,
        ⟨⟨hr₁ ▸ hr₂ ▸ hs.1.regs, hcs₁.trans (hs.1.choice.trans hcs₂.symm), hocc',
          fun pa hp => by rw [htm₁, htm₂]; exact hmem₁₂ pa hp,
          hr₁ ▸ hs.1.inv, hr₂ ▸ hs.1.inv'⟩,
          ⟨loadTableInv_of_regs_mem_eq
            (s := { s₁ with mem := (applyUpdate c₂.ee (applyUpdate c₁.ee s₁.mem alt₁.update)
              alt₂.update) }) hr₁ htm₁ hlt₁'',
            hYeq { s₁ with mem := (applyUpdate c₂.ee (applyUpdate c₁.ee s₁.mem alt₁.update)
              alt₂.update) } t₁ hr₁ htm₁ hY₁''⟩,
          ⟨loadTableInv_of_regs_mem_eq
            (s := { s₂ with mem := (applyUpdate c₂.ee (applyUpdate c₁.ee s₂.mem alt₁.update)
              alt₂.update) }) hr₂ htm₂ hlt₂'',
            hYeq { s₂ with mem := (applyUpdate c₂.ee (applyUpdate c₁.ee s₂.mem alt₁.update)
              alt₂.update) } t₂ hr₂ htm₂ hY₂''⟩⟩⟩
    · show SResRelE gradeEraseValue (FaultPostRel pubMem) _ (fun _ _ => True) s₁ s₂
        (Mem_read__1 va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) true s₁)
        (Mem_read__1 va n (Mem.accGPR0 .MemOp_LOAD false false tag D r) true s₂)
      rw [hmr₁, hmr₂]
      refine ⟨rfl, ⟨es₁ ++ [.takeException (some fault)], es₂ ++ [.takeException (some fault)],
        hev₁, hev₂, by simp only [List.map_append, List.map_cons, List.map_nil, ← her, heveq]⟩,
        fun pa hp => hmp pa (memOf_low hs.1 hp)⟩

/-- With hardware access-flag update off (`c.ha = false`), a read walk's alternatives write no
leaf: every `update` is `none` (`leafUpdate a d false false = none`). -/
theorem translate_read_update_none {c : Cfg} {m : PhysMem} {acc : Access} {va : BitVec 64}
    {alt : Alt} (hha : c.ha = false) (hw : acc.write = false)
    (h : alt ∈ (translate c m acc va).alts) : alt.update = none := by
  unfold translate at h
  repeat' split at h
  all_goals (try simp [hha, hw, leafUpdate] at h)
  all_goals (try (repeat' split at h))
  all_goals (try simp only [List.mem_cons, List.not_mem_nil, or_false] at h)
  all_goals (try (rcases h with h | h))
  all_goals (try subst h)
  all_goals simp_all

/-- HA off at every configured VA of `s` (a register-only fact). -/
@[expose] def HaOff (s : State) : Prop := ∀ va c, cfgAt s va = some c → c.ha = false

/-- `hYup` for `Y` with `HaOff`: a read walk with HA off leaves memory unchanged. -/
theorem hYup_of_haOff {r₀ : Regs} {pubMem : Nat → Prop} {Y : State → Prop}
    (hYeq : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → Y s → Y t)
    (hha : ∀ s, Y s → HaOff s) :
    ∀ (s : State) (va : BitVec 64) (c : Cfg) (acc : Access) (alt : Alt),
      LoadTableInv r₀ pubMem s → Y s → cfgAt s va = some c → acc.write = false →
      alt ∈ (translate c (memOf s) acc va).alts →
      Y { s with mem := applyUpdate c.ee s.mem alt.update } := by
  intro s va c acc alt _ hY hc hw halt
  rw [translate_read_update_none (hha s hY va c hc) hw halt]
  exact hYeq s _ rfl rfl hY

end IsaWitness.Release.TwoRun
