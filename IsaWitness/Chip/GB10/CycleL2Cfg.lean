/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Arch.Debug.Internal.BrbeOff
public import IsaWitness.Std.Arch.Debug.Internal.SpeBufferOff
public import IsaWitness.Chip.GB10.Readiness
public import IsaWitness.Chip.GB10.Discharge

/-! GB10 L2: the chip-determined part of `UserReadyCycle`, `UserReadyCycle` itself and the cycle configuration `Cfg` from the census, the kernel-maintained configuration and the
model's emulator-off setting, at AArch64 EL0. -/

namespace IsaWitness.Chip.GB10.CycleL2Cfg
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Chip IsaWitness.Std.Regime IsaWitness.Std.Debug
set_option autoImplicit false

private theorem atom_of_kmc {r : Regs} (h : KernelMaintainedCfg r) (a : Atom) (ha : a ∈ kernelMaintainedCfgAtoms) :
    a.holds r = true := h.atoms a ha

private theorem sys64_eq {r : Regs} {k : Bank_BitVec_64} {lo w : Nat} {v : BitVec w}
    (h : (Atom.sys64 k lo w v).holds r = true) : (r.bank_BitVec_64 k).extractLsb' lo w = v := by
  simpa [Atom.holds] using h
private theorem sys32_eq {r : Regs} {k : Bank_BitVec_32} {lo w : Nat} {v : BitVec w}
    (h : (Atom.sys32 k lo w v).holds r = true) : (r.bank_BitVec_32 k).extractLsb' lo w = v := by
  simpa [Atom.holds] using h

public section

/-- Every `UserReadyCycle` condition that GB10's chip facts close (rows 3–7g, 7i, 7j and 9 of the table). -/
structure GB10ChipPart (s : State) : Prop where
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noAArch32Above :
    featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  implementationParameters : ImplementationParametersWellFormed s.regs
  securityEncoding : SecurityEncodingValid s.regs
  debugResources : DebugResourcesWellFormed s.regs
  pmuCounters : PmuCountersWellFormed s.regs
  paMax : PAMaxWellFormed s.regs
  zeroBlock : ZeroBlockWellFormed s.regs
  brbeRecords : BrbeRecordsWellFormed s.regs
  rmeDependencies : RmeDependencies s.regs
  res0Walk : Res0WalkWellFormed s.regs
  gptConfig : GptConfigWellFormed s.regs
  realmEL2 : RealmEL2 s.regs
  noTme : featureAt s.regs .FEAT_TME = false

/-- (2, Full part) `MatchesChipFull gb10` alone closes every chip row except the four census parameters (7a–7d). -/
theorem gb10_chipPart_full (s : State) (m : MatchesChipFull gb10 s.regs) :
    featureAt s.regs .FEAT_AA64EL0 = true ∧
    (featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
      featureAt s.regs .FEAT_AA32EL3 = false) ∧
    ImplementationParametersWellFormed s.regs ∧ SecurityEncodingValid s.regs ∧
    BrbeRecordsWellFormed s.regs ∧ RmeDependencies s.regs ∧ Res0WalkWellFormed s.regs ∧
    GptConfigWellFormed s.regs ∧ RealmEL2 s.regs ∧ featureAt s.regs .FEAT_TME = false := by
  have rows := matchesChip_of_full m
  have noRme : featureAt s.regs .FEAT_RME = false := featureAt_of_commonFeature rows (by decide)
  have noBrbe : featureAt s.regs .FEAT_BRBE = false := featureAt_of_commonFeature rows (by decide)
  have noD128 : featureAt s.regs .FEAT_D128 = false := featureAt_of_commonFeature rows (by decide)
  have noMte4 : featureAt s.regs .FEAT_MTE4 = false := featureAt_of_commonFeature rows (by decide)
  refine ⟨featureAt_of_commonFeature rows (by decide),
    ⟨featureAt_of_commonFeature rows (by decide), featureAt_of_commonFeature rows (by decide),
      featureAt_of_commonFeature rows (by decide)⟩,
    gb10_implementationParameters m, securityEncoding_of_matchesChip_noRme rows gb10_no_rme,
    by simp [BrbeRecordsWellFormed, noBrbe], by simp [RmeDependencies, noRme],
    by simp [Res0WalkWellFormed, noD128, noMte4], by simp [GptConfigWellFormed, noRme],
    by simp [RealmEL2, noRme], featureAt_of_commonFeature rows (by decide)⟩

/-- (2) `MatchesChipCensus gb10` closes the whole chip-determined part. -/
theorem gb10_chipPart (s : State) (m : MatchesChipCensus gb10 s.regs) : GB10ChipPart s := by
  obtain ⟨aa64, noA32, impl, sec, brbe, rme, walk, gpt, realm, tme⟩ := gb10_chipPart_full s m.full
  have rows := matchesChip_of_full m.full
  have noDebug89 : featureAt s.regs .FEAT_Debugv8p9 = false := featureAt_of_commonFeature rows (by decide)
  obtain ⟨i, _, _, model⟩ := m
  have hp : (gb10.core i).microarchitecture.physicalAddressBits = some 40 :=
    (by decide : ∀ j, (gb10.core j).microarchitecture.physicalAddressBits = some 40) i
  have hd : (gb10.core i).microarchitecture.debugResources = some ⟨6, 4, 2⟩ := by
    show (core i).microarchitecture.debugResources = _
    unfold core
    split <;> rfl
  have hz : (gb10.core i).zeroBlockLogWords = some 4#4 := by
    show (core i).zeroBlockLogWords = _
    unfold CoreProfile.zeroBlockLogWords core
    split <;> rfl
  have hc := model.debugResources _ hd
  have hLimit : debugCountLimit s.regs = 16 := by simp [debugCountLimit, noDebug89]
  refine ⟨aa64, noA32, impl, sec,
    hc.wellFormed (by decide) (by simp [hLimit]) (by decide) (by simp [hLimit]) (by decide) (by decide) (fun _ => ?_),
    ?_, model.paMax hp (by decide), model.zeroBlockWellFormed hz (by decide) (fun _ => by decide),
    brbe, rme, walk, gpt, realm, tme⟩
  · change Register.__num_ctx_breakpoints.get s.regs ≤ 2
    rcases hc.2.2 with e | e <;> rw [e] <;> decide
  · have known : ∀ j : Fin gb10.peCount, (gb10.core j).microarchitecture.pmuEventCounterCounts =
        some (if x925ByPe[j] then [6, 31] else [6, 20]) := by decide
    apply model.pmuWellFormed (known i)
    split <;> decide

/-- On a GB10 state at AArch64 EL0, the kernel-maintained configuration and the model's emulator-off
setting give the cycle configuration `Cfg`. -/
theorem gb10_cfg (s : State) (m : MatchesChipCensus gb10 s.regs)
    (software : KernelMaintainedCfg s.regs) (emu : ModelEmulatorOff s)
    (el0 : s.regs.PSTATE.EL = 0#2) (aarch64 : s.regs.PSTATE.nRW = 0#1) :
    Cfg s := by
  have rows := matchesChip_of_full m.full
  have A := atom_of_kmc software
  have hHDE := sys32_eq (A (.sys32 ._EDSCR 14 1 0#1) (by simp [kernelMaintainedCfgAtoms]))
  have hTDA := sys32_eq (A (.sys32 ._EDSCR 21 1 0#1) (by simp [kernelMaintainedCfgAtoms]))
  have hEDESR := sys32_eq (A (.sys32 .EDESR 0 32 0#32) (by simp [kernelMaintainedCfgAtoms]))
  have hOSECCR := sys64_eq (A (.sys64 .OSECCR_EL1 0 32 0#32) (by simp [kernelMaintainedCfgAtoms]))
  have hE0 := sys32_eq (A (.sys32 .EDECR 0 1 0#1) (by simp [kernelMaintainedCfgAtoms]))
  have hE1 := sys32_eq (A (.sys32 .EDECR 1 1 0#1) (by simp [kernelMaintainedCfgAtoms]))
  have hE2 := sys32_eq (A (.sys32 .EDECR 2 1 0#1) (by simp [kernelMaintainedCfgAtoms]))
  have hE4 := sys32_eq (A (.sys32 .EDECR 4 1 0#1) (by simp [kernelMaintainedCfgAtoms]))
  have hSS := sys64_eq (A (.sys64 .MDSCR_EL1 0 1 0#1) (by simp [kernelMaintainedCfgAtoms]))
  have hMDE := sys64_eq (A (.sys64 .MDSCR_EL1 15 1 0#1) (by simp [kernelMaintainedCfgAtoms]))
  have hPMB := sys64_eq (A (.sys64 .PMBLIMITR_EL1 0 1 0#1) (by simp [kernelMaintainedCfgAtoms]))
  have hIdle : s.regs.bank_Bool .SPESampleInFlight = false := by
    simpa [Atom.holds] using A (.sysBool .SPESampleInFlight false) (by simp [kernelMaintainedCfgAtoms])
  have hB1 := sys64_eq (A (.sys64 .BRBCR_EL1 0 1 0#1) (by simp [kernelMaintainedCfgAtoms]))
  have hB2 := sys64_eq (A (.sys64 .BRBCR_EL2 0 1 0#1) (by simp [kernelMaintainedCfgAtoms]))
  have aa64 : featureAt s.regs .FEAT_AA64EL0 = true := featureAt_of_commonFeature rows (by decide)
  have noA32 : noAArch32Above s.regs :=
    ⟨featureAt_of_commonFeature rows (by decide), featureAt_of_commonFeature rows (by decide),
      featureAt_of_commonFeature rows (by decide)⟩
  have noRme : featureAt s.regs .FEAT_RME = false := featureAt_of_commonFeature rows (by decide)
  have a32el0 : featureAt s.regs .FEAT_AA32EL0 = false := featureAt_of_commonFeature rows (by decide)
  have e2 : featureAt s.regs .FEAT_AA64EL2 = true := featureAt_of_commonFeature rows (by decide)
  have e3 : featureAt s.regs .FEAT_AA64EL3 = true := featureAt_of_commonFeature rows (by decide)
  have el2 : haveEL s.regs EL2 = true := by simp [haveEL, e2]
  have el3 : haveEL s.regs EL3 = true := by simp (config := {decide := true}) [haveEL, e3]
  have sec : SecurityEncodingValid s.regs := securityEncoding_of_matchesChip_noRme rows gb10_no_rme
  have hRaw := Debug.edscrHaltFields (Register._EDSCR.get s.regs) (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)
  have hStatus : _get_EDSCR_Type_STATUS (Register._EDSCR.get s.regs) = 1#6 ∨
      _get_EDSCR_Type_STATUS (Register._EDSCR.get s.regs) = 2#6 := by
    rcases software.edscrNonDebug with h | h
    · exact Or.inl (sys32_eq h)
    · exact Or.inr (sys32_eq h)
  have hSlice : BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32 = 0#32 := hOSECCR
  have hEdesr : Register.EDESR.get s.regs = 0#32 := by
    have h := hEDESR
    rw [BitVec.extractLsb'_eq_self] at h
    exact h
  refine ⟨software, ⟨⟨hSS, hMDE⟩, ⟨⟨Exception.edscrB s.regs, edscr_answers s, ?_, ?_, ?_⟩, hSlice ▸ edeccr_answers s,
      ⟨hE1, hE0, hE2, hE4⟩⟩,
    statisticalProfilingEnabled_bufferOff s el0 aarch64 aa64 noA32 noRme el3 el2 hPMB, hIdle,
    Debug.branchRecordAllowed_el0_brbcr s el0 a32el0 noA32 sec hB1 hB2⟩, hOSECCR, ⟨emu, hEdesr⟩⟩
  · exact hRaw.1.trans hHDE
  · exact hRaw.2.1.trans hTDA
  · rcases hStatus with h | h
    · exact Or.inl (hRaw.2.2.trans h)
    · exact Or.inr (hRaw.2.2.trans h)

/-- On a GB10 state at AArch64 EL0 with SEE clean, the census, the kernel-maintained configuration (which
includes MAIR well-formedness) and the model's emulator-off setting give `UserReadyCycle`. -/
theorem gb10_userReadyCycle (s : State) (m : MatchesChipCensus gb10 s.regs)
    (software : KernelMaintainedCfg s.regs)
    (emu : ModelEmulatorOff s)
    (el0 : s.regs.PSTATE.EL = 0#2) (aarch64 : s.regs.PSTATE.nRW = 0#1)
    (seeClean : Register.SEE.get s.regs < 0) :
    UserReadyCycle s := by
  have rows := matchesChip_of_full m.full
  exact {
    el0 := el0
    aarch64 := aarch64
    aa64el0 := featureAt_of_commonFeature rows (by decide)
    noAArch32Above := ⟨featureAt_of_commonFeature rows (by decide), featureAt_of_commonFeature rows (by decide),
      featureAt_of_commonFeature rows (by decide)⟩
    implementationParameters := gb10_implementationParameters m.full
    securityEncoding := securityEncoding_of_matchesChip_noRme rows gb10_no_rme
    census := gb10_discharges_census m software.mair
    seeClean := seeClean
    noTx := Or.inl (featureAt_of_commonFeature rows (by decide))
    cfg := gb10_cfg s m software emu el0 aarch64 }

end

end IsaWitness.Chip.GB10.CycleL2Cfg
