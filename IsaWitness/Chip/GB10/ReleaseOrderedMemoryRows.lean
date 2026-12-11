/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseOutcomeSelection
public import IsaWitness.Chip.GB10.OrderedMemoryOutcome
import all IsaWitness.Chip.GB10.OrderedMemoryOutcome
public import IsaWitness.Chip.GB10.AtomicMemoryOutcome
import all IsaWitness.Chip.GB10.AtomicMemoryOutcome
public import IsaWitness.Chip.GB10.ExclusiveMemoryOutcome
import all IsaWitness.Chip.GB10.ExclusiveMemoryOutcome

public section
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Exception
open IsaWitness.Std.Forms.LoadStore.Ordered

private noncomputable def ldarRow : ReleaseOutcomeForm where
  form := LDAR.form
  fields := LDAR.Fields
  encode := LDAR.encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState LDAR.form [] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprReadReleaseBacking before va (dbytes (LDAR.dsz x))
          (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (LDAR.encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldar_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


private noncomputable def ldarbRow : ReleaseOutcomeForm where
  form := LDARB.form
  fields := LDARB.Fields
  encode := LDARB.encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState LDARB.form [] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprReadReleaseBacking before va (dbytes 8)
          (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (LDARB.encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldarb_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


private noncomputable def stlrRow : ReleaseOutcomeForm where
  form := STLR.form
  fields := STLR.Fields
  encode := STLR.encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState STLR.form [] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprStoreReleaseScope before (BitVec.addInt va 0) (dbytes (STLR.dsz x))
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (STLR.encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_stlr_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


private noncomputable def stlrbRow : ReleaseOutcomeForm where
  form := STLRB.form
  fields := STLRB.Fields
  encode := STLRB.encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState STLRB.form [] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprStoreReleaseScope before (BitVec.addInt va 0) (dbytes 8)
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (STLRB.encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_stlrb_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.LdstKit.MemFeatureGate IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Forms.LoadStore.Atomic

private noncomputable def casRow : ReleaseOutcomeForm where
  form := CAS.form
  fields := CAS.Fields
  encode := CAS.encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState CAS.form [] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4027 cut) va before →
        AtomicReleaseBacking before va (dbytes (CAS.dsz x))
          (atomicAccess .MemAtomicOp_CAS (x.L == 1#1)
            (x.o0 == 1#1) (x.Rn.toNat != 31) 4027 cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (CAS.encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_cas_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


private noncomputable def ldaddRow : ReleaseOutcomeForm where
  form := LDADD.form
  fields := LDADD.Fields
  encode := LDADD.encode
  side := fun real _ Extra x s =>
    (let cut := bumpState 4368 (loadDecodeState LDADD.form [] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDADD.dsz x))
          (atomicAccess AtomicOp.add.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (LDADD.encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldadd_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


private noncomputable def ldclrRow : ReleaseOutcomeForm where
  form := LDCLR.form
  fields := LDCLR.Fields
  encode := LDCLR.encode
  side := fun real _ Extra x s =>
    (let cut := bumpState 4371 (loadDecodeState LDCLR.form [] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDCLR.dsz x))
          (atomicAccess AtomicOp.clr.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (LDCLR.encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldclr_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


private noncomputable def ldeorRow : ReleaseOutcomeForm where
  form := LDEOR.form
  fields := LDEOR.Fields
  encode := LDEOR.encode
  side := fun real _ Extra x s =>
    (let cut := bumpState 4374 (loadDecodeState LDEOR.form [] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDEOR.dsz x))
          (atomicAccess AtomicOp.eor.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (LDEOR.encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldeor_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


private noncomputable def ldsetRow : ReleaseOutcomeForm where
  form := LDSET.form
  fields := LDSET.Fields
  encode := LDSET.encode
  side := fun real _ Extra x s =>
    (let cut := bumpState 4377 (loadDecodeState LDSET.form [] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDSET.dsz x))
          (atomicAccess AtomicOp.set.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (LDSET.encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldset_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


private noncomputable def swpRow : ReleaseOutcomeForm where
  form := SWP.form
  fields := SWP.Fields
  encode := SWP.encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState SWP.form [] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 5017 cut) va before →
        AtomicReleaseBacking before va (dbytes (SWP.dsz x))
          (atomicAccess .MemAtomicOp_SWP ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 5017 cut)) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (SWP.encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_swp_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra

end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.ExclStoreCU IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Forms.LoadStore.Exclusive

private noncomputable def ldaxrRow : ReleaseOutcomeForm where
  form := LDAXR.form
  fields := LDAXR.Fields
  encode := LDAXR.encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState LDAXR.form [] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveLoadRelease x.Rn (dbytes (LDAXR.dsz x)) true cut) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (LDAXR.encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldaxr_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


private noncomputable def ldxrRow : ReleaseOutcomeForm where
  form := LDXR.form
  fields := LDXR.Fields
  encode := LDXR.encode
  side := fun real _ Extra x s =>
    (let cut := loadDecodeState LDXR.form [] s;
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveLoadRelease x.Rn (dbytes (LDXR.dsz x)) false cut) ∧
      (∀ t, (__DecodeExecute (real := real) .__A64 (LDXR.encode x) : SailM Unit) s = .ok () t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_ldxr_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


private noncomputable def stlxrRow : ReleaseOutcomeForm where
  form := STLXR.form
  fields := STLXR.Fields
  encode := STLXR.encode
  side := fun real _ Extra x s =>
    (let cut := exclusiveStoreEodState x.Rn x.Rs x.Rt (loadDecodeState STLXR.form [] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveStoreRelease x.Rn (dbytes (STLXR.dsz x)) true
        ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)) cut) ∧
      (∀ t, let result := (__DecodeExecute (real := real) .__A64 (STLXR.encode x) : SailM Unit) s;
      result = .ok () t ∨ result = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_stlxr_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra


private noncomputable def stxrRow : ReleaseOutcomeForm where
  form := STXR.form
  fields := STXR.Fields
  encode := STXR.encode
  side := fun real _ Extra x s =>
    (let cut := exclusiveStoreEodState x.Rn x.Rs x.Rt (loadDecodeState STXR.form [] s);
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveStoreRelease x.Rn (dbytes (STXR.dsz x)) false
        ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)) cut) ∧
      (∀ t, let result := (__DecodeExecute (real := real) .__A64 (STXR.encode x) : SailM Unit) s;
      result = .ok () t ∨ result = .error (.User (.Error_Undefined ())) t → Extra t)
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    obtain ⟨backing, extra⟩ := side
    dsimp only
    rw [← word]
    exact gb10_stxr_selected (real := real) (Extra := Extra) x s ready phase latch chip backing extra

end

noncomputable def releaseOrderedMemoryRows : List ReleaseOutcomeForm := [
  ldarRow, ldarbRow, stlrRow, stlrbRow, casRow, ldaddRow, ldclrRow, ldeorRow, ldsetRow, swpRow, ldaxrRow, ldxrRow, stlxrRow, stxrRow
]

end IsaWitness.Chip.GB10
end
