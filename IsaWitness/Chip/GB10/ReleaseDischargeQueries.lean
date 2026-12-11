/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Chip.GB10.ReleaseDischargeState
public import IsaWitness.Std.Kit.LoadStore.BigEndian
public import IsaWitness.Std.UserView.UserView.El0ReleaseQueries
public import IsaWitness.Std.Arch.Fetch.FetchTransport
public import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
import all IsaWitness.Chip.GB10.ReleaseDischargeState
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Kit.LoadStore.Align
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Base.Readiness

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 12000

theorem gb10_vhe_mmu_controls {s : State} (vhe : VheWitnessShape s) :
    _get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get s.regs) = 1#1 ∧
    _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get s.regs) = 0#1 := by
  have m := congrArg (fun w : BitVec 64 => w.extractLsb' 0 1) vhe.sctlr
  have a := congrArg (fun w : BitVec 64 => w.extractLsb' 1 1) vhe.sctlr
  simp only [BitVec.extractLsb'_and] at m a
  change (Register.SCTLR_EL2.get s.regs).extractLsb' 0 1 &&& 1#1 = 1#1 at m
  change (Register.SCTLR_EL2.get s.regs).extractLsb' 1 1 &&& 1#1 = 0#1 at a
  have one : (1#1) = BitVec.allOnes 1 := rfl
  rw [one, BitVec.and_allOnes] at m a
  exact ⟨m, a⟩

theorem gb10_vhe_s1_enabled {s : State} (vhe : VheWitnessShape s) (kind : AccessType) :
    runVal (AArch64_S1Enabled .Regime_EL20 kind) s = some true :=
  s1Enabled_host kind (gb10_vhe_mmu_controls vhe).1

/-- Evaluate the alignment query at its actual VHE regime and its reached control bank. -/
theorem gb10_vhe_alignment {s : State} (d : ReleaseStateDischarge s) :
    runVal (AlignmentEnforced ()) s = some false := by
  obtain ⟨t, regime, regs⟩ := gb10_translationRegime_vhe s d.step.user
    ((cycleExecReady_iff s).1 d.execution).2 (vheHostAt d.vhe)
  have ctrl := (gb10_vhe_mmu_controls d.vhe).2
  have moved : _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get t.regs) = 0#1 := regs.symm ▸ ctrl
  exact alignment_at_host d.step.user.el0 regime moved

theorem ReleasePeCensus.paWidth {s : State} (sample : ReleasePeCensus s) :
    Register.__supported_pa_size.get s.regs = (40 : Int) := by
  obtain ⟨i, _, observed⟩ := sample
  have widths : ∀ pe : Fin gb10.peCount, (gb10.core pe).microarchitecture.physicalAddressBits = some 40 := by decide
  exact observed.paBits 40 (widths i)

theorem gb10_pamax40 {s : State} (sample : ReleasePeCensus s) :
    runVal (AArch64_PAMax ()) s = some (40 : Int) := by
  have raw := sample.paWidth
  have wf : PAMaxWellFormed s.regs := by
    unfold PAMaxWellFormed
    rw [raw]
    decide
  rw [paMax_from_slot wf, raw]

/-- The VHE data-endian control applies to ordinary scalar and SIMD data accesses. -/
theorem gb10_vhe_littleEndian {s : State} (d : ReleaseStateDischarge s) (kind : AccessType)
    (ordinary : (kind == .AccessType_NV2) = false) : runVal (BigEndian kind) s = some false := by
  have bit := congrArg (fun w : BitVec 64 => w.extractLsb' 24 1) d.vhe.sctlr
  simp only [BitVec.extractLsb'_and] at bit
  change (Register.SCTLR_EL2.get s.regs).extractLsb' 24 1 &&& 1#1 = 0#1 at bit
  have allBits (x : BitVec 1) : x &&& 1#1 = x := BitVec.and_allOnes
  rw [allBits] at bit
  have little : _get_SCTLRType_E0E (Register.SCTLR_EL2.get s.regs) = 0#1 := bit
  have user := d.step.user
  have query := LdstKit.BigEnd.bigEndian_run' kind ordinary s
    ⟨user.el0, user.aarch64, user.noAArch32Above, user.aa64el0⟩
  simp only [runVal, query, LdstKit.BigEnd.bigEnd0, LdstKit.sctlr0, vheHostAt d.vhe,
    ite_true, little]
  rfl

theorem gb10_vhe_memPremises {s : State} (matched : MatchesChipFull gb10 s.regs)
    (d : ReleaseStateDischarge s) : Mem.Store.MemPremises s :=
  ⟨featureAt_of_commonFeature (matchesChip_of_full matched) (by decide),
   gb10_no_mte2 matched, gb10_vhe_alignment d⟩

end IsaWitness.Chip.GB10
end
