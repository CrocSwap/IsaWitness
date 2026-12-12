/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3CycleEvents
public import IsaWitness.Std.Cycle.Proof.S3Prefix
public import IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.CycleL2Sat

/-!
# A49 on GB10: the cycle-trace premises hold at a VHE (EL2&0) state

`S3CycleEvents` states the A49 cycle-trace theorems under `S3HypBase` and the EL2&0 translation regime (decision 277).
The ADD pilot states run in EL1&0, so the witnesses use the GB10 VHE fault-path state of `CycleL2Sat`
(`gb10FaultState`, the state of `gb10_cycle_hyps_sat_1210`): `S3HypBase` for every canonical inventory, the regime
EL2&0, a not-taken interrupt decision (checked by kernel), hence `ReachFetch` (`partPrefix_of_btt`), and a fetch that
raises at the real pre-fetch state (`fetch_cases` on the uniform `.fault .translation 0` outcome).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Chip.GB10.CycleL2Sat

namespace IsaWitness.Chip.GB10.CycleEventsSat
set_option autoImplicit false
set_option maxRecDepth 20000

private def isEL20 : Option Regime → Bool
  | some .Regime_EL20 => true
  | _ => false

private theorem eq_of_isEL20 {o : Option Regime} (h : isEL20 o = true) : o = some .Regime_EL20 := by
  unfold isEL20 at h; split at h <;> first | rfl | cases h

private noncomputable def pendCheck (s : State) : Bool :=
  match UserView.cycleDraws s with
  | .ok req s0 =>
    match TakePendingInterrupts req s0 with
    | .ok false _ => true
    | _ => false
  | _ => false

private theorem fault_regime : runVal (TranslationRegime EL0) gb10FaultState = some .Regime_EL20 :=
  eq_of_isEL20 (by decide +kernel)

private theorem fault_noPending :
    ∃ req s0 s1, UserView.cycleDraws gb10FaultState = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1 := by
  have h : pendCheck gb10FaultState = true := by decide +kernel
  unfold pendCheck at h
  split at h
  · rename_i req s0 h0
    split at h
    · rename_i s1 h1
      exact ⟨req, s0, s1, h0, h1⟩
    · cases h
  · cases h

/-- `S3HypBase` at the named GB10 fault-path state (the state of `s3HypBase_sat_fault`), every canonical inventory. -/
private theorem fault_base (inv : InventoryWitnesses)
    (canon : ∀ (f : Form) (w : FormWitness f), inv f = some w → fullInventory f = some w) :
    S3HypBase inv gb10FaultState wCfg wAcc := by
  obtain ⟨m, k, _, emu, el0, a64, see⟩ := gb10FaultState_cfg
  obtain ⟨btt, il, ss, ls64, ns⟩ := vhe_regs_new
  obtain ⟨sync, intc⟩ := gb10_entryConfigs gb10FaultState m (CycleL2Cfg.gb10_userReadyCycle _ m k emu el0 a64 see)
  exact
    { ready := CycleL2Cfg.gb10_userReadyCycle _ m k emu el0 a64 see, hacc := acc_eq, tr := htr,
      witnessed := by intro alt halt pa a g p hok; rw [allFault alt halt] at hok; cases hok
      classified := by intro alt halt pa a g p hok; rw [allFault alt halt] at hok; cases hok
      noResidual := fault_residuals
      noLdxpDefect := by intro alt halt pa a g p hok; rw [allFault alt halt] at hok; cases hok
      noStep := ss, hnoReset := btt, hnoIllegal := il, syncCfg := sync, intCfg := intc
      ls64Out := fun h => by
        change featureAt (vheWitness (-1)).regs .FEAT_LS64 = true at h; rw [ls64] at h; cases h
      nonSecure := ns, memCfg := memPremises
      gcsEnRes0 := fun _ => by
        change _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get (vheWitness (-1)).regs) = 0#1
        exact (gb10ScrGcsEnRes0_iff _).1 (gb10ScrGcsEnRes0_vheWitness (-1))
      invCanon := canon
      ls64Dep := fun h => by
        have hv : featureAt (vheWitness (-1)).regs .FEAT_LS64_V = false := vLs64V
        have ha : featureAt (vheWitness (-1)).regs .FEAT_LS64_ACCDATA = false := vLs64Acc
        change featureAt (vheWitness (-1)).regs .FEAT_LS64_V = true ∨
          featureAt (vheWitness (-1)).regs .FEAT_LS64_ACCDATA = true at h
        rw [hv, ha] at h; simp at h
      noImpDefSys := by intro alt halt pa a g p hok; rw [allFault alt halt] at hok; cases hok
      esbCfg := by intro alt halt pa a g p hok; rw [allFault alt halt] at hok; cases hok
      noMteStoreOnly := vMteSO
      pmuUserOff := vPmu
      mte4PAuth2 := fun h => by
        change featureAt (vheWitness (-1)).regs .FEAT_MTE4 = true at h; rw [vMte4] at h; cases h
      el3SysTrapRes0 :=
        ⟨fun _ => by
          change _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get (vheWitness (-1)).regs) = 0#1
          exact (gb10CptrEl3EsmRes0_iff _).1 (gb10CptrEl3EsmRes0_vheWitness (-1)),
         fun _ _ => by
          change _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get (vheWitness (-1)).regs) = 0#1
          exact (gb10ScrPienRes0_iff _).1 (gb10ScrPienRes0_vheWitness (-1))⟩ }

/-- `S3HypBase` at the named GB10 mapped state (`ADD X0, X0, #0` fetched; the state of `s3_hyps_sat_mapped_1210`),
canonical inventory. -/
private theorem mapped_base :
    S3HypBase fullInventory (Mapped.st false) (Mapped.wCfg false) (Mapped.wAcc false) := by
  obtain ⟨m, k, _, emu, el0, a64, see⟩ := Mapped.st_cfg (u := false)
  obtain ⟨btt, il, ss, ls64, ns⟩ := vhe_regs_new
  obtain ⟨sync, intc⟩ := gb10_entryConfigs (Mapped.st false) m (CycleL2Cfg.gb10_userReadyCycle _ m k emu el0 a64 see)
  have hldx : Cycle.Proof.LdxpOverlap128Word (Mapped.wordAt false) = false := by decide +kernel
  exact
    { ready := CycleL2Cfg.gb10_userReadyCycle _ m k emu el0 a64 see, hacc := Mapped.acc_eq, tr := Mapped.htr,
      witnessed := by
        intro alt halt pa a g p hok f hf; rw [Mapped.wordOf halt hok] at hf; exact Mapped.classified_some_full f hf
      classified := by
        intro alt halt pa a g p hok; rw [Mapped.wordOf halt hok]; exact Mapped.classified_ne
      noResidual := mapped_residuals (u := false)
      noLdxpDefect := by intro alt halt pa a g p hok; rw [Mapped.wordOf halt hok]; exact hldx
      noStep := ss, hnoReset := btt, hnoIllegal := il, syncCfg := sync, intCfg := intc
      ls64Out := fun h => by
        change featureAt (vheWitness (-1)).regs .FEAT_LS64 = true at h; rw [ls64] at h; cases h
      nonSecure := ns, memCfg := Mapped.memPremises
      gcsEnRes0 := fun _ => by
        change _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get (vheWitness (-1)).regs) = 0#1
        exact (gb10ScrGcsEnRes0_iff _).1 (gb10ScrGcsEnRes0_vheWitness (-1))
      invCanon := fun _ _ h => h
      ls64Dep := fun h => by
        have hv : featureAt (vheWitness (-1)).regs .FEAT_LS64_V = false := vLs64V
        have ha : featureAt (vheWitness (-1)).regs .FEAT_LS64_ACCDATA = false := vLs64Acc
        change featureAt (vheWitness (-1)).regs .FEAT_LS64_V = true ∨
          featureAt (vheWitness (-1)).regs .FEAT_LS64_ACCDATA = true at h
        rw [hv, ha] at h; simp at h
      noImpDefSys := by intro alt halt pa a g p hok; rw [Mapped.wordOf halt hok]; decide +kernel
      esbCfg := by
        intro alt halt pa a g p hok hesb; rw [Mapped.wordOf halt hok] at hesb; exact absurd hesb (by decide +kernel)
      noMteStoreOnly := vMteSO
      pmuUserOff := vPmu
      mte4PAuth2 := fun h => by
        change featureAt (vheWitness (-1)).regs .FEAT_MTE4 = true at h; rw [vMte4] at h; cases h
      el3SysTrapRes0 :=
        ⟨fun _ => by
          change _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get (vheWitness (-1)).regs) = 0#1
          exact (gb10CptrEl3EsmRes0_iff _).1 (gb10CptrEl3EsmRes0_vheWitness (-1)),
         fun _ _ => by
          change _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get (vheWitness (-1)).regs) = 0#1
          exact (gb10ScrPienRes0_iff _).1 (gb10ScrPienRes0_vheWitness (-1))⟩ }

private theorem mapped_regime : runVal (TranslationRegime EL0) (Mapped.st false) = some .Regime_EL20 :=
  eq_of_isEL20 (by decide +kernel)

private theorem mapped_noPending :
    ∃ req s0 s1, UserView.cycleDraws (Mapped.st false) = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1 := by
  have h : pendCheck (Mapped.st false) = true := by decide +kernel
  unfold pendCheck at h
  split at h
  · rename_i req s0 h0
    split at h
    · rename_i s1 h1
      exact ⟨req, s0, s1, h0, h1⟩
    · cases h
  · cases h

/-- The real cycle at the GB10 mapped state reaches the fetch, fetches the ADD word and runs `userMid`. -/
private theorem mapped_run :
    ∃ (s4 sF sX : State) (drawn : __InstrEnc × BitVec 32), ReachFetch (Mapped.st false) s4 drawn ∧
      (__FetchInstr (Mapped.st false).regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, Mapped.wordAt false) sF ∧
      userMid .__A64 (Mapped.wordAt false) sF = .ok () sX := by
  have H := mapped_base
  obtain ⟨req, s0, s1, hd, hp⟩ := mapped_noPending
  obtain ⟨s2, drawn, s3, s4, hrc, hpre, hfa⟩ :=
    partPrefix_of_btt fullInventory (Mapped.st false) (Mapped.wCfg false) (Mapped.wAcc false) H H.hnoReset req s0 s1 hd hp
  have hreach : ReachFetch (Mapped.st false) s4 drawn := ⟨req, s0, s1, s2, s3, hd, hp, hrc, hpre, hfa⟩
  obtain ⟨-, hStep4, hPC, -, -, -, -, hFW, hScopeT, -, -⟩ :=
    s4_chain fullInventory (Mapped.st false) (Mapped.wCfg false) (Mapped.wAcc false) H H.hnoReset s4 drawn hreach
  have hal : (Mapped.st false).regs._PC.toNat % 4 = 0 := by rw [Mapped.pc0]; rfl
  have hIn : InScope (Mapped.st false) (Mapped.st false).regs._PC (Mapped.wAcc false) (Mapped.wCfg false) := by
    cases H.tr <;> assumption
  have scope0 : FetchScope (Mapped.st false) :=
    ⟨⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.noStep⟩, H.ready.cfg.debugOff.mdscr.1,
      ⟨Mapped.wAcc false, Mapped.wCfg false, H.hacc, hIn⟩⟩
  -- the word view answers at the cycle start (the mapped branch of `fetch_cases`)
  obtain ⟨a', st', -, ha', -, hfa', -, -⟩ := ifetchAcc_run H.hacc
  rw [ha'] at hfa'
  have hlen := Translate.singleAlt (Mapped.wCfg false) (memOf (Mapped.st false)) (accessOf (Mapped.wAcc false) true)
    (Mapped.st false).regs._PC H.noResidual
  obtain ⟨alt, halt⟩ : ∃ alt, (translate (Mapped.wCfg false) (memOf (Mapped.st false)) (accessOf (Mapped.wAcc false) true)
      (Mapped.st false).regs._PC).alts = [alt] := by
    cases hx : (translate (Mapped.wCfg false) (memOf (Mapped.st false)) (accessOf (Mapped.wAcc false) true)
        (Mapped.st false).regs._PC).alts with
    | nil => rw [hx] at hlen; cases hlen
    | cons x l =>
      cases l with
      | nil => exact ⟨x, rfl⟩
      | cons y l => rw [hx] at hlen; simp at hlen
  have hmem' : alt ∈ (translate (Mapped.wCfg false) (memOf (Mapped.st false)) (accessOf (Mapped.wAcc false) true)
      (Mapped.st false).regs._PC).alts := by rw [halt]; simp
  have hw : fetchWord? (Mapped.st false) (Mapped.st false).regs._PC = some (Mapped.wordAt false) := by
    cases H.tr with
    | mapped _ _ allOk =>
      obtain ⟨pa, a, g, p, hok, hmmio, -, hbacked⟩ := allOk alt hmem'
      have hokRes : okResult (translate (Mapped.wCfg false) (memOf (Mapped.st false)) fetchAccess
          (Mapped.st false).regs._PC) = some (pa, alt.update) := by
        rw [← hfa']; unfold okResult; rw [halt]
        rcases alt with ⟨o, u⟩
        simp only at hok
        subst hok
        rfl
      have h0 := fetchWord_readWordLE _ _ _ pa alt.update hIn.cfg hal hokRes hmmio hbacked
      rw [Mapped.wordOf hmem' hok] at h0
      exact h0
    | fault k l _ _ hall =>
      have hf := hall alt hmem'
      obtain ⟨-, a, g, p, ho⟩ := Mapped.good (u := false) (by rw [Mapped.pc0] at hmem'; exact hmem')
      rw [hf] at ho; cases ho
  have hw4 : fetchWord? s4 s4.regs._PC = some (Mapped.wordAt false) := by rw [hFW, hPC]; exact hw
  obtain ⟨sF, hF, hStepF⟩ := fetchOk_of_word s4 hStep4 (hScopeT scope0) _ hw4
  rw [hPC] at hF
  obtain ⟨sX, hmid⟩ := userMid_ok sF .__A64 _ hStepF
  exact ⟨s4, sF, sX, drawn, hreach, hF, hmid⟩

public section

/-- **Non-vacuity of `cycle_dataTrace_fetchEntry`** (all premises other than `FetchNoDataEvents`): at the GB10 VHE
fault-path state, `S3HypBase` (canonical inventory) and the EL2&0 regime hold, the real cycle reaches the fetch, and
the fetch raises; the end segment is the empty one. -/
theorem cycle_dataTrace_fetchEntry_premises_sat :
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (s4 tE : State)
      (drawn : __InstrEnc × BitVec 32) (e : Sail.Error ArmFull.exception),
      S3HypBase inv s c acc ∧ runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧ ReachFetch s s4 drawn ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .error e tE ∧
      (Leak.EventsPrefix tE tE ∧ Leak.dataVATraceV2 (Leak.eventDelta tE tE) = []) := by
  have H := fault_base fullInventory (fun _ _ h => h)
  obtain ⟨req, s0, s1, hd, hp⟩ := fault_noPending
  obtain ⟨s2, drawn, s3, s4, hrc, hpre, hfa⟩ :=
    partPrefix_of_btt fullInventory gb10FaultState wCfg wAcc H H.hnoReset req s0 s1 hd hp
  have hreach : ReachFetch gb10FaultState s4 drawn := ⟨req, s0, s1, s2, s3, hd, hp, hrc, hpre, hfa⟩
  have hnot := (fetch_cases fullInventory gb10FaultState wCfg wAcc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg
    H.nonSecure s4 drawn hreach).2 ⟨.translation, 0, allFault⟩
  cases hres : (__FetchInstr gb10FaultState.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 with
  | ok r sF => exact absurd hres (hnot r sF)
  | error e tE =>
    exact ⟨fullInventory, gb10FaultState, wCfg, wAcc, s4, tE, drawn, e, H, fault_regime, hreach, hres,
      endNoData_of_events rfl⟩

/-- **Non-vacuity of `cycle_dataTrace_instr`** (all premises other than `FetchNoDataEvents`; the decode-execute and end
segments taken empty): at the GB10 VHE mapped state, `S3HypBase` (canonical inventory) and the EL2&0 regime hold,
the real cycle reaches the fetch, the fetch returns the word, and `userMid` runs. -/
theorem cycle_dataTrace_instr_premises_sat :
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (s4 sF sX : State)
      (drawn : __InstrEnc × BitVec 32) (w : BitVec 32),
      S3HypBase inv s c acc ∧ runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧ ReachFetch s s4 drawn ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF ∧
      userMid .__A64 w sF = .ok () sX ∧ Leak.EventsPrefix sX sX ∧
      (Leak.EventsPrefix sX sX ∧ Leak.dataVATraceV2 (Leak.eventDelta sX sX) = []) := by
  obtain ⟨s4, sF, sX, drawn, hreach, hF, hmid⟩ := mapped_run
  have hP : Leak.EventsPrefix sX sX := Leak.EventsPrefix.refl sX
  have hE : Leak.EventsPrefix sX sX ∧ Leak.dataVATraceV2 (Leak.eventDelta sX sX) = [] :=
    endNoData_of_events (sD := sX) (t := sX) rfl
  exact ⟨fullInventory, Mapped.st false, Mapped.wCfg false, Mapped.wAcc false, s4, sF, sX, drawn, Mapped.wordAt false,
    ⟨mapped_base, mapped_regime, hreach, hF, hmid, hP, hE⟩⟩

/-- **Joint satisfiability of the full `S3Hyp` with the run premises** (decision 278; parts PartPrefix, PartFetch,
PartMid, PartReadyExec): at the GB10 mapped state the full `S3Hyp` (data-memory backing included) holds together with
`ReachExec` to the pre-decode state and a classified fetched word (ADD). -/
theorem s3Hyp_reachExec_sat :
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF sX : State)
      (drawn : __InstrEnc × BitVec 32) (w : BitVec 32) (d : DecodedForm inv),
      S3Hyp inv s c acc ∧ ReachExec s sF sX drawn w ∧ classify inv w = some d := by
  obtain ⟨s4, sF, sX, drawn, hreach, hF, hmid⟩ := mapped_run
  have hcl : (classify fullInventory (Mapped.wordAt false)).isSome = true := by decide +kernel
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hcl
  have H : S3Hyp fullInventory (Mapped.st false) (Mapped.wCfg false) (Mapped.wAcc false) :=
    { toS3HypBase := mapped_base, hdataBacked := Mapped.dataBacked }
  exact ⟨fullInventory, Mapped.st false, Mapped.wCfg false, Mapped.wAcc false, sF, sX, drawn, Mapped.wordAt false, d,
    ⟨H, ⟨s4, hreach, hF, hmid⟩, hd⟩⟩

end

end IsaWitness.Chip.GB10.CycleEventsSat
