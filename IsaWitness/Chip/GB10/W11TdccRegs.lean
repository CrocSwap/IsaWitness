/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GcsEnRes0
public import IsaWitness.Chip.GB10.El3TrapRes0
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Arch.Fetch.FetchStmt
public import IsaWitness.Std.Arch.Memory.Defs.StoreStmt
public import IsaWitness.Chip.GB10.OffWitness
public import IsaWitness.Std.Cycle.NonInventory
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Chip.GB10.CycleL2Cfg
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S7Complete
import IsaWitness.Std.Arch.Translate.ArchFactsProof.Basic
import IsaWitness.Std.Forms.AddSubImm.Bundle
import IsaWitness.Std.Cycle.RangeMem
import IsaWitness.Std.Cycle.ChainWalk
import IsaWitness.Std.Cycle.DataMemory

/-! # DISPRES W11 (decision 334), part 1: the TDCC variant `vheWitnessT` of the GB10 VHE witness and its register facts
(generated from `VheWitness` / `CycleL2Sat` with `vheWitness (-1)` replaced). New file only. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Chip IsaWitness.Chip.GB10

namespace IsaWitness.Chip.GB10.W11TdccL2Sat
set_option autoImplicit false
set_option maxRecDepth 20000

/-- **The GB10 VHE witness with `MDSCR_EL1 = TDCC` (decision 334)**: `vheWitnessT` with `MDSCR_EL1 = 0x1000`
(bit 12, `TDCC`, set; every other bit zero), the value Linux initialises `MDSCR_EL1` to. -/
public noncomputable def vheWitnessT : State :=
  { vheWitness (-1) with regs := { (vheWitness (-1)).regs with
      bank_BitVec_64 := (vheWitness (-1)).regs.bank_BitVec_64.set .MDSCR_EL1 0x1000#64 } }

theorem witnessFeatureT (f : Feature) :
    featureAt vheWitnessT.regs f = (witnessCore.implemented f).getD vheWitnessChoices.unmeasuredFeature.value := by
  have hBound : Sail.Int.toNatChecked (num_of_Feature f) < 259 := by cases f <;> decide
  have hDecode : Feature_of_num (Sail.Int.toNatChecked (num_of_Feature f)) = f := by cases f <;> rfl
  change witnessFeatures[Sail.Int.toNatChecked (num_of_Feature f)]! = _
  rw [getElem!_pos witnessFeatures _ hBound]
  simp only [witnessFeatures, Vector.getElem_ofFn, hDecode]

theorem vheWitnessT_matches : MatchesChipCensus gb10 vheWitnessT.regs := by
  refine ⟨witnessPe, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro bits h
    have eq : some ⟨0xffffffffffffffff#64, 0x410fd871#64⟩ = some bits := h
    cases eq
    change (⟨0xffffffffffffffff#64, 0x410fd871#64⟩ : RegisterBits 64).holds 0x410fd871#64
    decide
  · intro bits h
    have eq : some ⟨0xffffffffffffffff#64, 1#64⟩ = some bits := h
    cases eq
    change (⟨0xffffffffffffffff#64, 1#64⟩ : RegisterBits 64).holds 1#64
    decide
  · intro f v h
    change witnessCore.implemented f = some v at h
    rw [witnessFeatureT, h]
    rfl
  · intro n h
    have eq : some 128 = some n := h
    cases eq
    rfl
  · intro n h
    have : (none : Option Nat) = some n := h
    cases this
  · intro n h
    have eq : some 40 = some n := h
    cases eq
    rfl
  · intro counts h
    have eq : some [6, 20] = some counts := h
    cases eq
    exact ⟨6, by simp, rfl⟩
  · intro counts h
    have eq : some ⟨6, 4, 2⟩ = some counts := h
    cases eq
    exact ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
  · intro bs h
    have eq : some 4#4 = some bs := h
    cases eq
    rfl

theorem vheWitnessT_mairReady : MairEncodingsWellFormed vheWitnessT.regs := by
  intro i hi
  have el1 : Register.MAIR_EL1.get vheWitnessT.regs = 0#64 := rfl
  have el2 : Register.MAIR_EL2.get vheWitnessT.regs = vheMair := rfl
  have el3 : Register.MAIR_EL3.get vheWitnessT.regs = 0#64 := rfl
  rw [el1, el2, el3]
  iterate 8 (rcases i with _ | i; · simp (config := {decide := true}) [MairByteOk])
  omega


theorem gb10CptrEl3EsmRes0_T : Gb10CptrEl3EsmRes0 vheWitnessT := by
  rw [gb10CptrEl3EsmRes0_iff]
  change _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get (default : State).regs) = _
  decide

theorem gb10ScrPienRes0_T : Gb10ScrPienRes0 vheWitnessT := by
  rw [gb10ScrPienRes0_iff]
  change _get_SCR_EL3_Type_PIEn (completeWord scrMask vheWitnessChoices.scrUnmeasured.value) = _
  decide

theorem gb10ScrGcsEnRes0_T : Gb10ScrGcsEnRes0 vheWitnessT := by
  rw [gb10ScrGcsEnRes0_iff]
  change _get_SCR_EL3_Type_GCSEn (completeWord scrMask vheWitnessChoices.scrUnmeasured.value) = _
  decide


set_option autoImplicit false
set_option maxRecDepth 20000


private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false

private theorem eq_of_isSomeNS {o : Option SecurityState} (h : isSomeNS o = true) :
    o = some .SS_NonSecure := by
  rcases o with _ | ss
  · cases h
  · cases ss <;> first | rfl | cases h

private def isTransFault0 (alt : Translate.Alt) : Bool :=
  match alt.outcome with
  | .fault .translation 0 => true
  | _ => false

private def isIFetch : AccessType → Bool
  | .AccessType_IFETCH => true
  | _ => false

-- The register facts of the GB10 VHE witness used here, in one kernel check.
set_option maxHeartbeats 4000000 in
private theorem vheRegs :
    (∀ a ∈ Cycle.kernelMaintainedCfgAtoms, a.holds vheWitnessT.regs = true) ∧
    ((Atom.sys32 ._EDSCR 0 6 2#6).holds vheWitnessT.regs = true) ∧
    (Register.__tlb_enabled.get vheWitnessT.regs = false) ∧
    (Register.__emulator_termination_opcode.get vheWitnessT.regs = none) ∧
    (Register.SEE.get vheWitnessT.regs < 0) ∧
    (vheWitnessT.regs.PSTATE.IL = 0#1) ∧
    (vheWitnessT.regs.PSTATE.SS = 0#1) ∧
    (featureAt vheWitnessT.regs .FEAT_LS64 = false) ∧
    ((match vheWitnessT.regs.Branchtypetaken with | .BranchType_RESET => false | _ => true) = true) ∧
    (featureAt vheWitnessT.regs .FEAT_MTE_STORE_ONLY = false) ∧
    (Register.PMUSERENR_EL0.get vheWitnessT.regs &&& 0x3D#64 = 0#64) ∧
    (featureAt vheWitnessT.regs .FEAT_LS64_V = false) ∧
    (featureAt vheWitnessT.regs .FEAT_LS64_ACCDATA = false) := by
  decide +kernel
private theorem vKmc : ∀ a ∈ Cycle.kernelMaintainedCfgAtoms, a.holds vheWitnessT.regs = true := vheRegs.1
/-- The VHE witness's host TCR_EL2 has `E0PD1` set (bit 56 of the unmeasured fill, decision 178a). -/
private theorem vE0pd : Cycle.EL0E0pd1 vheWitnessT.regs := by
  unfold Cycle.EL0E0pd1 Cycle.EL0E0pd1Of; decide +kernel
private theorem vEdscr : (Atom.sys32 ._EDSCR 0 6 2#6).holds vheWitnessT.regs = true := vheRegs.2.1
private theorem vTlb : Register.__tlb_enabled.get vheWitnessT.regs = false := vheRegs.2.2.1
private theorem vEmu : Register.__emulator_termination_opcode.get vheWitnessT.regs = none := vheRegs.2.2.2.1
private theorem vSee : Register.SEE.get vheWitnessT.regs < 0 := vheRegs.2.2.2.2.1
private theorem vIL : vheWitnessT.regs.PSTATE.IL = 0#1 := vheRegs.2.2.2.2.2.1
private theorem vSS : vheWitnessT.regs.PSTATE.SS = 0#1 := vheRegs.2.2.2.2.2.2.1
private theorem vLs64 : featureAt vheWitnessT.regs .FEAT_LS64 = false := vheRegs.2.2.2.2.2.2.2.1
private theorem vBtt : (match vheWitnessT.regs.Branchtypetaken with | .BranchType_RESET => false | _ => true) = true := vheRegs.2.2.2.2.2.2.2.2.1
private theorem vMteSO : featureAt vheWitnessT.regs .FEAT_MTE_STORE_ONLY = false := vheRegs.2.2.2.2.2.2.2.2.2.1
private theorem vMte4 : featureAt vheWitnessT.regs .FEAT_MTE4 = false := by decide +kernel
private theorem vPmu : Register.PMUSERENR_EL0.get vheWitnessT.regs &&& 0x3D#64 = 0#64 := vheRegs.2.2.2.2.2.2.2.2.2.2.1
private theorem vLs64V : featureAt vheWitnessT.regs .FEAT_LS64_V = false := vheRegs.2.2.2.2.2.2.2.2.2.2.2.1
private theorem vLs64Acc : featureAt vheWitnessT.regs .FEAT_LS64_ACCDATA = false := vheRegs.2.2.2.2.2.2.2.2.2.2.2.2

end IsaWitness.Chip.GB10.W11TdccL2Sat
