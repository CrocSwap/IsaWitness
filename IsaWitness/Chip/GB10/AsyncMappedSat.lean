/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.AsyncWord
public import IsaWitness.Std.Release.Premises.WalkFold
public import IsaWitness.Std.Release.Premises.FetchFlat
import all IsaWitness.Chip.GB10.ReadableStartSat
public import IsaWitness.Chip.GB10.ReadableLeafSat
public import IsaWitness.Std.Release.Premises.ApiV2357S
public import IsaWitness.Chip.GB10.W11CfgScopeSatT
import all IsaWitness.Chip.GB10.ReadableLeafSat
import all IsaWitness.Chip.GB10.W11CfgScopeSatT
import all IsaWitness.Chip.GB10.W11TdccRegs
import all IsaWitness.Chip.GB10.W11TdccMapped
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Proof.S3Word357Defs
import all IsaWitness.Std.Cycle.Proof.S3Word357FetchDefs
import all IsaWitness.Std.Cycle.Proof.S3LandScopeWords
import all IsaWitness.Std.Cycle.Proof.S3PmxevReadScope
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3W11CfgAtoms
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Chip.GB10.W11TdccL2Sat
namespace IsaWitness.Chip.GB10.SplitStore
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

open IsaWitness.Std.Translate

/-- The byte immediately following the instruction changes, while the
fetch and structural classification remain valid. -/
public theorem mapped_change_sat :
    ∃ (s t : State) (c : Cfg) (acc acc' : AccessDescriptor),
      L1CycleStartPremises357S fullInventory s c acc ∧
      t.regs = s.regs ∧ s.mem.get? 0x20004 = some 0#8 ∧ t.mem.get? 0x20004 = some 1#8 ∧
      WalkBytesKept s t s.regs._PC acc c ∧ CodeBytesKept s t c acc ∧
      RunPremises t c acc' ∧ WordPremises357S fullInventory t c acc' ∧
      ∃ alt ∈ (translate c (memOf t) (accessOf acc' true) t.regs._PC).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          readWordLE (applyUpdate c.ee t.mem alt.update) pa = 0x91000000#32 := by
  have h : S3Hyp fullInventory (Mapped.st false) (Mapped.wCfg false) (Mapped.wAcc false) :=
    { toS3HypBase := mapped_baseT, hdataBacked := Mapped.dataBacked }
  have start := L1CycleStartPremises357S.ofS3Hyp h (by
    intro alt halt pa a g p hok
    rw [Mapped.wordOf halt hok]
    unfold WordOK357S regFields357S read357S write357S NotImpDefEnc SysImpOut NotPmxevCntrEnc
      NotDbgTempxtEnc NotGicTempxtEnc NotPmuTempxtEnc
    decide +kernel)
  let s := Mapped.st false
  let t : State := { s with mem := s.mem.insert 0x20004 1#8 }
  have walk : WalkBytesKept s t s.regs._PC (Mapped.wAcc false) (Mapped.wCfg false) := by
    refine WalkBytesKept.of_insert (x := 0x20004) (b := 1#8) rfl ?_
    have chk : (translate (Mapped.wCfg false) (memOf s) (accessOf (Mapped.wAcc false) true)
        s.regs._PC).reads.all (fun a => decide (a < 0x10000)) = true := by
      unfold s
      rw [Mapped.memOf_st, Mapped.pc0]
      decide +kernel
    intro a ha i hi
    have lt := of_decide_eq_true (List.all_eq_true.mp chk a ha)
    omega
  have code : CodeBytesKept s t (Mapped.wCfg false) (Mapped.wAcc false) := by
    refine CodeBytesKept.of_fold (ws := [(0x20004, 1#8)]) rfl ?_
    intro w hw alt ha pa a g p ok i hi
    obtain ⟨_, _, _, _, ho⟩ := Mapped.good ha
    rw [ho] at ok
    cases ok
    rcases List.mem_singleton.mp hw with rfl
    change 0x20004 ≠ 0x20000 + i
    omega
  obtain ⟨acc', eq, runT⟩ := start.runState.of_local_change (t := t) rfl walk code
  refine ⟨s, t, _, _, acc', start, rfl, ?_, ?_, walk, code, runT,
    start.word.of_local_change (t := t) rfl walk code eq, ?_⟩
  · rw [Mapped.get?_st]; decide +kernel
  · simp [t, Std.ExtHashMap.get?_eq_getElem?]
  · rw [eq, show t.regs = s.regs from rfl, walk.walk]
    have ne : (translate (Mapped.wCfg false) (memOf s) (accessOf (Mapped.wAcc false) true) 0#64).alts ≠ [] := by
      rw [Mapped.memOf_st]
      exact Mapped.altsNe
    obtain ⟨alt, ha⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨_, a, g, p, hok⟩ := Mapped.good ha
    exact ⟨alt, ha, _, a, g, p, hok, (code.word ha hok).trans (Mapped.wordOf ha hok)⟩

end IsaWitness.Chip.GB10.SplitStore

