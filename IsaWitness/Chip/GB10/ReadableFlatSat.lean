/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

public theorem readable_flat_sat :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      L1CycleStartPremises357S fullInventory s c acc ∧ CfgScope s ∧
      (∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val)) ∧
      ∀ f : BitVec 64 → BitVec 8,
        (∀ i : Fin 4, ∀ b, el0ReadByte? s (s.regs._PC + BitVec.ofNat 64 i.val) = some b →
          f (s.regs._PC + BitVec.ofNat 64 i.val) = b) →
        flatWordAt f s.regs._PC = 0x91000000#32 := by
  have h : S3Hyp fullInventory (Mapped.st false) (Mapped.wCfg false) (Mapped.wAcc false) :=
    { toS3HypBase := mapped_baseT, hdataBacked := Mapped.dataBacked }
  have start := L1CycleStartPremises357S.ofS3Hyp h (by
    intro alt halt pa a g p hok
    rw [Mapped.wordOf halt hok]
    unfold WordOK357S regFields357S read357S write357S NotImpDefEnc SysImpOut NotPmxevCntrEnc
      NotDbgTempxtEnc NotGicTempxtEnc NotPmuTempxtEnc
    decide +kernel)
  refine ⟨_, _, _, start, by unfold CfgScope; decide +kernel, readable_code, ?_⟩
  intro f hf
  have ne : (translate (Mapped.wCfg false) (memOf (Mapped.st false))
      (accessOf (Mapped.wAcc false) true) 0#64).alts ≠ [] := by
    rw [Mapped.memOf_st]
    exact Mapped.altsNe
  obtain ⟨alt, ha⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨_, a, g, p, hok⟩ := Mapped.good ha
  have eq := start.runState.altWord_eq_flat f rfl readable_code hf alt ha _ a g p hok
  exact eq.symm.trans (Mapped.wordOf ha hok)

end IsaWitness.Chip.GB10.SplitStore

