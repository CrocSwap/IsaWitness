module
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import IsaWitness.Std.Cycle.Proof.S4Fetch

/-! A reachable, writable GB10 page for cache-operation witnesses. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.DcMappedSat
set_option autoImplicit false
set_option maxRecDepth 20000

private def mappedOk : List Translate.Alt → Bool
  | [⟨.ok pa ats _ _, none⟩] => pa == 0x20000 && !ats.device
  | _ => false

private theorem mappedOk_spec {xs : List Translate.Alt} (h : mappedOk xs = true) :
    ∃ ats ng gp, xs = [⟨.ok 0x20000 ats ng gp, none⟩] ∧ ats.device = false := by
  unfold mappedOk at h
  split at h
  · rename_i pa ats ng gp
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    exact ⟨ats, ng, gp, by rw [h.1], h.2⟩
  · contradiction

private noncomputable abbrev ram : PhysMem := fun a => (lookupList (descs false) a).getD 0
private noncomputable abbrev fetchR := translate wCfg ram (accessOf wAcc true) 0#64

set_option maxHeartbeats 4000000 in
private theorem fixture :
    mappedOk fetchR.alts = true ∧ fetchR.residuals.isEmpty = true ∧
    S3StoreOkSat.readsOk fetchR.reads = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem inScopeRW : InScope (st false) 0#64 wAcc wCfg where
  cfg := cfg_eq
  el0 := rfl
  nonsecure := accNS
  kind := Or.inr (Or.inl rfl)
  plain := S3StoreOkSat.scope.plain
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := S3StoreOkSat.scope.aa64el0
  noA32 := S3StoreOkSat.scope.noA32
  curSS := curSS
  noSPE := S3StoreOkSat.scope.noSPE
  debugQuiet := S3StoreOkSat.scope.debugQuiet
  descMem := by
    intro a ha i hi
    rw [memOf_st] at ha
    have h := List.all_eq_true.mp fixture.2.2 a ha
    have h2 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
    exact ⟨by rw [get?_st]; exact h2.1.1, h2.1.2, h2.2⟩

private theorem fetch_ok :
    ∃ ats ng gp, (translate wCfg (memOf (st false)) (accessOf wAcc true) 0#64).alts =
      [⟨.ok 0x20000 ats ng gp, none⟩] := by
  rw [memOf_st]
  obtain ⟨ats, ng, gp, h, _⟩ := mappedOk_spec fixture.1
  exact ⟨ats, ng, gp, h⟩

private theorem read_add : Cycle.readWordLE (st false).mem 0x20000 = CycleL2Sat.Mapped.wordAt false := by
  simp only [Cycle.readWordLE, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, get?_st]
  decide +kernel

private theorem fetch_word {alt : Translate.Alt}
    (halt : alt ∈ (translate wCfg (memOf (st false)) (accessOf wAcc true) (st false).regs._PC).alts)
    {pa a g p} (hok : alt.outcome = .ok pa a g p) :
    Cycle.readWordLE (applyUpdate wCfg.ee (st false).mem alt.update) pa = CycleL2Sat.Mapped.wordAt false := by
  obtain ⟨ats, ng, gp, heq⟩ := fetch_ok
  rw [pc0, heq, List.mem_singleton] at halt
  subst alt
  cases hok
  exact read_add

private theorem fetch_outcome :
    FetchTranslationOutcome (st false) (st false).regs._PC wCfg wAcc := by
  refine .mapped inScopeRW memPremises ?_
  intro alt halt
  obtain ⟨ats, ng, gp, heq⟩ := fetch_ok
  rw [pc0, heq, List.mem_singleton] at halt
  subst alt
  refine ⟨0x20000, ats, ng, gp, rfl, ?_, by decide, ?_⟩
  · intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  · change ∀ i < 4, ((st false).mem.get? (0x20000 + i)).isSome
    intro i hi
    rw [get?_st]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide +kernel

set_option maxHeartbeats 1200000 in
private theorem startRW : S3Hyp fullInventory (st false) wCfg wAcc := by
  have B := CycleEventsSat.mapped_base
  obtain ⟨m, k, _, emu, el0, a64, see⟩ := CycleL2Sat.Mapped.st_cfg (u := false)
  exact {
    ready := CycleL2Cfg.gb10_userReadyCycle (st false) m k emu el0 a64 see, hacc := acc_eq, tr := fetch_outcome,
    witnessed := by
      intro alt halt pa a g p hok f hf
      rw [fetch_word halt hok] at hf
      exact CycleL2Sat.Mapped.classified_some_full f hf
    classified := by
      intro alt halt pa a g p hok
      rw [fetch_word halt hok]
      exact CycleL2Sat.Mapped.classified_ne
    noResidual := by
      rw [pc0, memOf_st]
      exact List.isEmpty_iff.mp fixture.2.1
    noLdxpDefect := by intro alt halt pa a g p hok; rw [fetch_word halt hok]; decide +kernel
    noStep := B.noStep, hnoReset := B.hnoReset, hnoIllegal := B.hnoIllegal, syncCfg := B.syncCfg,
    intCfg := B.intCfg, ls64Out := B.ls64Out, nonSecure := B.nonSecure, memCfg := memPremises,
    gcsEnRes0 := B.gcsEnRes0, invCanon := B.invCanon, ls64Dep := B.ls64Dep,
    noImpDefSys := by intro alt halt pa a g p hok; rw [fetch_word halt hok]; decide +kernel
    esbCfg := by
      intro alt halt pa a g p hok hesb
      rw [fetch_word halt hok] at hesb
      exact absurd hesb (by decide +kernel)
    noMteStoreOnly := B.noMteStoreOnly, pmuUserOff := B.pmuUserOff,
    mte4PAuth2 := B.mte4PAuth2, el3SysTrapRes0 := B.el3SysTrapRes0,
    hdataBacked := dataBacked }

private theorem no_pending :
    ∃ req s0 s1, UserView.cycleDraws (st false) = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1 := by
  have h : CycleEventsSat.pendCheck (st false) = true := by decide +kernel
  unfold CycleEventsSat.pendCheck at h
  split at h
  · rename_i req s0 h0
    split at h
    · rename_i s1 h1
      exact ⟨req, s0, s1, h0, h1⟩
    · cases h
  · cases h

end IsaWitness.Chip.GB10.DcMappedSat
