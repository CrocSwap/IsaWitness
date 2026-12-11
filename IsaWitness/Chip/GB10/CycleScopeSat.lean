/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CycleL2Sat
public import IsaWitness.Chip.GB10.CycleL2Cfg
public import IsaWitness.Std.Cycle.NonInventory
public import Sail.AbstractRealRat

/-!
# Satisfiability of the scope-amended S7c and S3 and of the S3 classified variant (GB10)

Doug signed on 2026-12-09: the NonInventory table and `OutsideInventoryEnabled`, S7c amended with `hscope`, S3
amended with `hwordInScope`, and `s3_topLevel_cycle_classified` (S3 with `hwordClassified`). Statements:
`docs/armcert/cycle-phase0-statements.lean.txt`. Each statement's full hypothesis set has a witness here.
For S3 and the classified variant there are two witnesses: a GB10 fetch-fault state, and a mapped GB10 state that
fetches a classified word (`ADD X0, X0, #0`), so the word conditions are exercised. Amended S3 has a
third, `s3_hyps_sat_mapped_unclassified`, which fetches an unclassified word outside every enabled root, so
`hwordInScope` is exercised too. The data half of the BFCVTN
negative control is also here: on GB10, BFCVTN is unclassified but in scope of an enabled non-inventory root.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.Translate IsaWitness.Std.UserView

public section

namespace IsaWitness.Chip.GB10.CycleScopeSat
set_option autoImplicit false

/-- An unallocated word: no inventory form and no non-inventory root. -/
theorem w0_none : classifyForm 0x02000000#32 = none := by decide +kernel
theorem w0_noRoot : nonInventoryRoots.all (fun x => !x.matches 0x02000000#32) = true := by decide +kernel
theorem w0_outside (r : Regs) : OutsideInventoryEnabled r 0x02000000#32 = false := by
  have h := List.all_eq_true.mp w0_noRoot
  unfold OutsideInventoryEnabled
  rw [List.any_eq_false]
  intro x hx
  have hx' := h x hx
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hx'
  simp [hx']

/-- **S7c amended, satisfiability of the full hypothesis set** (`real := Rat`, `instSailRealRat`). -/
theorem s7c_hyps_sat :
    ∃ (w : BitVec 32) (s : State), classifyForm w = none ∧ OutsideInventoryEnabled s.regs w = false ∧
      UserReadyCycle s ∧ Nonempty (SailReal Rat) := by
  obtain ⟨s, c, acc, m, k, tlb, emu, el0, a64, see, _⟩ := GB10.CycleL2Sat.gb10_cycle_hyps_sat
  exact ⟨_, s, w0_none, w0_outside _, GB10.CycleL2Cfg.gb10_userReadyCycle s m k emu el0 a64 see, ⟨inferInstance⟩⟩

/-- **S3 amended, satisfiability of the full hypothesis set** (every inventory; the fetch faults). -/
theorem s3_hyps_sat :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      UserReadyCycle s ∧ ifetchAcc s = some acc ∧ FetchTranslationOutcome s s.regs._PC c acc ∧
      (∀ inv : InventoryWitnesses,
        ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p →
            ∀ f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f →
              (inv f).isSome) ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = none →
            OutsideInventoryEnabled s.regs (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false) := by
  obtain ⟨s, c, acc, m, k, tlb, emu, el0, a64, see, hacc, htr, hw, hscope, _⟩ :=
    GB10.CycleL2Sat.gb10_cycle_hyps_sat_scope
  exact ⟨s, c, acc, GB10.CycleL2Cfg.gb10_userReadyCycle s m k emu el0 a64 see, hacc, htr, hw, hscope⟩

/-- BFCVTN `v0.4h, v0.4s`. -/
theorem bfcvtn_none : classifyForm 0x0EA16800#32 = none := by decide +kernel

/-- **Negative control, data half**: on every GB10 state BFCVTN is unclassified but in scope of an enabled
non-inventory root (its decode guard `FEAT_BF16` is implemented), so `hscope` excludes it. -/
theorem bfcvtn_outside (s : State) (m : MatchesChipCensus gb10 s.regs) :
    classifyForm 0x0EA16800#32 = none ∧ OutsideInventoryEnabled s.regs 0x0EA16800#32 = true := by
  have bf16 : featureAt s.regs .FEAT_BF16 = true :=
    featureAt_of_commonFeature (matchesChip_of_full m.full) (by decide)
  refine ⟨bfcvtn_none, ?_⟩
  have hdec : nonInventoryRoots.any (fun x => x.matches 0x0EA16800#32 &&
      (x.guard.getD []).any (fun f => num_of_Feature f == num_of_Feature .FEAT_BF16)) = true := by
    decide +kernel
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp hdec
  rw [Bool.and_eq_true] at hp
  obtain ⟨hm, hg⟩ := hp
  unfold OutsideInventoryEnabled
  refine List.any_eq_true.mpr ⟨x, hx, ?_⟩
  rw [hm, Bool.true_and]
  unfold NonInvRoot.enabled
  cases hgx : x.guard with
  | none => rfl
  | some fs =>
    rw [hgx] at hg
    obtain ⟨f, hf, hnum⟩ := List.any_eq_true.mp hg
    have hn : num_of_Feature f = num_of_Feature .FEAT_BF16 := beq_iff_eq.mp hnum
    refine List.any_eq_true.mpr ⟨f, hf, ?_⟩
    have : featureAt s.regs f = featureAt s.regs .FEAT_BF16 := by simp [featureAt, hn]
    rw [this, bf16]


/-- **S3 classified variant, satisfiability of the full hypothesis set** (every inventory; the fetch faults). -/
theorem s3Classified_hyps_sat :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      UserReadyCycle s ∧ ifetchAcc s = some acc ∧ FetchTranslationOutcome s s.regs._PC c acc ∧
      (∀ inv : InventoryWitnesses,
        ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p →
            ∀ f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f →
              (inv f).isSome) ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ≠ none) := by
  obtain ⟨s, c, acc, m, k, tlb, emu, el0, a64, see, hacc, htr, hw, _, hcls⟩ :=
    GB10.CycleL2Sat.gb10_cycle_hyps_sat_scope
  exact ⟨s, c, acc, GB10.CycleL2Cfg.gb10_userReadyCycle s m k emu el0 a64 see, hacc, htr, hw, hcls⟩


/-! ## Mapped witnesses (boss 2026-12-09): a successful fetch of a classified word, so the word conditions are
exercised. The GB10 state maps VA 0 to a code page holding `ADD X0, X0, #0`; `inv` witnesses ADD (immediate). -/

/-- **S3 amended, satisfiability with a mapped fetch.** -/
theorem s3_hyps_sat_mapped :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (inv : InventoryWitnesses),
      UserReadyCycle s ∧ ifetchAcc s = some acc ∧ FetchTranslationOutcome s s.regs._PC c acc ∧
      (∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ≠ none) ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f → (inv f).isSome) ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = none →
          OutsideInventoryEnabled s.regs (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false) := by
  obtain ⟨s, c, acc, inv, m, k, tlb, emu, el0, a64, see, hacc, htr, hnv, hw, hscope, _⟩ :=
    GB10.CycleL2Sat.gb10_cycle_hyps_sat_mapped
  exact ⟨s, c, acc, inv, GB10.CycleL2Cfg.gb10_userReadyCycle s m k emu el0 a64 see, hacc, htr, hnv, hw, hscope⟩

/-- **S3 classified variant, satisfiability with a mapped fetch.** -/
theorem s3Classified_hyps_sat_mapped :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (inv : InventoryWitnesses),
      UserReadyCycle s ∧ ifetchAcc s = some acc ∧ FetchTranslationOutcome s s.regs._PC c acc ∧
      (∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ≠ none) ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f → (inv f).isSome) ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ≠ none) := by
  obtain ⟨s, c, acc, inv, m, k, tlb, emu, el0, a64, see, hacc, htr, hnv, hw, _, hcls⟩ :=
    GB10.CycleL2Sat.gb10_cycle_hyps_sat_mapped
  exact ⟨s, c, acc, inv, GB10.CycleL2Cfg.gb10_userReadyCycle s m k emu el0 a64 see, hacc, htr, hnv, hw, hcls⟩

/-- **S3 amended, satisfiability with a mapped fetch of an unclassified word** (boss 2026-12-09): the fetched word
0x02000000 is classified by no inventory form and lies outside every enabled non-inventory root, so the premise of
`hwordInScope` holds and its conclusion is exercised. -/
theorem s3_hyps_sat_mapped_unclassified :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      UserReadyCycle s ∧ ifetchAcc s = some acc ∧ FetchTranslationOutcome s s.regs._PC c acc ∧
      (∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = none) ∧
      (∀ inv : InventoryWitnesses, ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f → (inv f).isSome) ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = none →
          OutsideInventoryEnabled s.regs (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false) := by
  obtain ⟨s, c, acc, m, k, tlb, emu, el0, a64, see, hacc, htr, hnv, hw, hscope⟩ :=
    GB10.CycleL2Sat.gb10_cycle_hyps_sat_mapped_unclassified
  exact ⟨s, c, acc, GB10.CycleL2Cfg.gb10_userReadyCycle s m k emu el0 a64 see, hacc, htr, hnv, hw, hscope⟩


/-! ## Combined S3 amendment 2026-12-10 (Doug): the full S3 hypothesis set at GB10 states -/

-- CORE: A GB10 state with a mapped fetch meets the whole bundled S3 hypothesis set, including data-memory backing.
/-- **S3 (classified variant), full satisfiability**: the mapped GB10 state meets `S3Hyp` (every hypothesis of
`s3_topLevel_cycle_classified` after the 2026-12-10 amendment, data-memory backing included), and its fetch has a
mapped alternative whose word classifies, so the word conditions are exercised. -/
theorem s3Hyp_sat_mapped :
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      Cycle.Proof.S3Hyp inv s c acc ∧
      ∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ≠ none := by
  obtain ⟨s, c, acc, inv, m, k, _, emu, el0, a64, see, ss, hacc, htr, hnv, hw, _, hcls, btt, res, ldx, il, sync,
    intc, ls, ns, mc, db, gcs, ls64d, canon, nimp, esb, mso, pmu, m4, e3⟩ := GB10.CycleL2Sat.gb10_cycle_hyps_sat_mapped_1210
  exact ⟨inv, s, c, acc,
    { ready := GB10.CycleL2Cfg.gb10_userReadyCycle s m k emu el0 a64 see, hacc := hacc, tr := htr, witnessed := hw,
       classified := hcls, noResidual := res, noLdxpDefect := ldx, noStep := ss, hnoReset := btt, hnoIllegal := il,
       syncCfg := sync, intCfg := intc, ls64Out := ls, nonSecure := ns,
       memCfg := mc, gcsEnRes0 := gcs, invCanon := canon, ls64Dep := ls64d, noImpDefSys := nimp, esbCfg := esb, noMteStoreOnly := mso, pmuUserOff := pmu, mte4PAuth2 := m4, el3SysTrapRes0 := e3, hdataBacked := db }, hnv⟩

-- CORE: The fault-path GB10 state meets the S3 hypothesis set except data backing, for every canonical inventory.
/-- **S3 (classified variant), fault path**: the fault-path GB10 state meets `S3HypBase` (every hypothesis except
data-memory backing, which `s3Hyp_sat_mapped` witnesses) for every inventory agreeing with `fullInventory`
(decision 14, signed 2026-12-10); the word conditions are vacuous. -/
theorem s3HypBase_sat_fault :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor), ∀ inv : InventoryWitnesses,
      (∀ (f : Form) (w : FormWitness f), inv f = some w → Cycle.Proof.fullInventory f = some w) →
      Cycle.Proof.S3HypBase inv s c acc := by
  obtain ⟨s, c, acc, m, k, _, emu, el0, a64, see, ss, hacc, htr, hw, _, hcls, btt, res, ldx, il, sync, intc, ls, ns, mc, gcs, ls64d, nimp, esb, mso, pmu, m4, e3⟩ :=
    GB10.CycleL2Sat.gb10_cycle_hyps_sat_1210
  exact ⟨s, c, acc, fun inv canon =>
    { ready := GB10.CycleL2Cfg.gb10_userReadyCycle s m k emu el0 a64 see, hacc := hacc, tr := htr,
       witnessed := hw inv, classified := hcls, noResidual := res, noLdxpDefect := ldx, noStep := ss,
       hnoReset := btt, hnoIllegal := il, syncCfg := sync, intCfg := intc, ls64Out := ls inv, nonSecure := ns,
       memCfg := mc, gcsEnRes0 := gcs, invCanon := canon, ls64Dep := ls64d, noImpDefSys := nimp, esbCfg := esb, noMteStoreOnly := mso, pmuUserOff := pmu, mte4PAuth2 := m4, el3SysTrapRes0 := e3 }⟩

-- CORE: A GB10 state with a mapped fetch meets every hypothesis of the general S3 (scope variant) after the amendment.
/-- **S3 (scope variant), full satisfiability**: the mapped GB10 state meets every hypothesis of `s3_topLevel_cycle`
after the 2026-12-10 amendment (`hwordInScope` in place of `hwordClassified`), data-memory backing included. -/
theorem s3_hyps_sat_mapped_1210 :
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      UserReadyCycle s ∧ s.regs.PSTATE.SS = 0#1 ∧ UserView.BttNotReset s.regs ∧ ifetchAcc s = some acc ∧
      FetchTranslationOutcome s s.regs._PC c acc ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts, ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f → (inv f).isSome) ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts, ∀ pa a g p, alt.outcome = .ok pa a g p → classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = none →
        OutsideInventoryEnabled s.regs (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false) ∧
      (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).residuals = [] ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts, ∀ pa a g p, alt.outcome = .ok pa a g p → Cycle.Proof.LdxpOverlap128Word (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false) ∧
      s.regs.PSTATE.IL = 0#1 ∧ UserView.CycleSynchronousEntryConfig s.regs ∧ UserView.CycleInterruptEntryConfig s.regs ∧
      (featureAt s.regs .FEAT_LS64 = true → ∀ f ∈ Cycle.Proof.ls64Forms, inv f = none) ∧
      UserView.NonSecureCycle s.regs ∧ Mem.Store.MemPremises s ∧ Cycle.DataMemoryBacked s := by
  obtain ⟨s, c, acc, inv, m, k, _, emu, el0, a64, see, ss, hacc, htr, _, hw, hscope, _, btt, res, ldx, il, sync,
    intc, ls, ns, mc, db, gcs, ls64d, canon, nimp, esb, mso, pmu, _, _⟩ := GB10.CycleL2Sat.gb10_cycle_hyps_sat_mapped_1210
  exact ⟨inv, s, c, acc, GB10.CycleL2Cfg.gb10_userReadyCycle s m k emu el0 a64 see, ss, btt, hacc, htr, hw, hscope,
    res, ldx, il, sync, intc, ls, ns, mc, db⟩


end IsaWitness.Chip.GB10.CycleScopeSat

end
