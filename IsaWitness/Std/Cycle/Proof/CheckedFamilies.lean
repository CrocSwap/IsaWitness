/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.CheckedLiteral
public import IsaWitness.Std.Cycle.Proof.PacOrder
public import IsaWitness.Std.Cycle.Proof.PairFaultOrder
public import IsaWitness.Std.Cycle.Proof.SimdPairFaultOrder
public import IsaWitness.Std.Cycle.Proof.SimdSingleFault
public import IsaWitness.Std.Cycle.Proof.SingleFaultOrder
public import IsaWitness.Std.Cycle.Proof.StructureLaneFault
public import IsaWitness.Std.Cycle.Proof.StructureStoreFault
public import IsaWitness.Std.Cycle.Proof.WideOrder
public import IsaWitness.Std.Cycle.Proof.CheckedAtomic
public import IsaWitness.Std.Cycle.Proof.ExclusiveFaultOrder
public import IsaWitness.Std.Cycle.Proof.OrderedFamilies
public import IsaWitness.Std.Cycle.Proof.CheckedVectorArith
public import IsaWitness.Std.Cycle.Proof.CheckedVectorEod
public import IsaWitness.Std.Cycle.Proof.CheckedVectorIndexed
public import IsaWitness.Std.Cycle.Proof.CheckedVectorLogic
public import IsaWitness.Std.Cycle.Proof.CheckedVectorLoops
public import IsaWitness.Std.Cycle.Proof.CheckedVectorPairs
public import IsaWitness.Std.Cycle.Proof.CheckedVectorShiftCompare
public import IsaWitness.Std.Cycle.Proof.CryptoFaultOrder
public import IsaWitness.Std.Cycle.Proof.TransferFaultOrder
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table

/-! # CheckedFamilies: the census, profile and static fault lists, each combined into one list

`checkedCensusFamilies` (129 forms), `checkedProfileFamilies` (73 forms), `checkedFaultFamilies` (205 forms),
built with `.append` from the family lists, with their lengths, no duplicates, and every form in the
inventory table. -/

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

@[expose] noncomputable def formsCensusFamilies : List Form :=
  formsLiteral ++
  formsPacOrder ++
  formsGprPairs ++
  formsSimdPairs ++
  formsSimdSingles ++
  formsGprSingles ++
  formsStructureLane ++
  formsStructureStores ++
  formsWide

theorem checkedCensusFamilies : CheckedCensus formsCensusFamilies :=
  (CheckedCensus.append (CheckedCensus.append (CheckedCensus.append (CheckedCensus.append (CheckedCensus.append (CheckedCensus.append (CheckedCensus.append (CheckedCensus.append checkedLiteral checkedPacOrder) checkedGprPairs) checkedSimdPairs) checkedSimdSingles) checkedGprSingles) checkedStructureLane) checkedStructureStores) checkedWide)

theorem formsCensusFamilies_length : formsCensusFamilies.length = 129 := by
  simp only [formsCensusFamilies, formsLiteral, formsPacOrder, formsGprPairs, formsSimdPairs, formsSimdSingles, formsGprSingles, formsStructureLane, formsStructureStores, formsWide,
    List.length_append, List.length_cons, List.length_nil]
  <;> rfl

@[expose] noncomputable def formsProfileFamilies : List Form :=
  formsAtomic ++
  formsExclusive ++
  formsOrdered

theorem checkedProfileFamilies : CheckedProfile formsProfileFamilies :=
  (CheckedProfile.append (CheckedProfile.append checkedAtomic checkedExclusive) checkedOrdered)

theorem formsProfileFamilies_length : formsProfileFamilies.length = 73 := by
  simp only [formsProfileFamilies, formsAtomic, formsExclusive, formsOrdered,
    List.length_append, List.length_cons, List.length_nil]
  <;> rfl

@[expose] noncomputable def formsFaultFamilies : List Form :=
  formsVectorArith ++
  formsVectorEod ++
  formsVectorIndexed ++
  formsVectorLogic ++
  formsVectorLoops ++
  formsVectorPairs ++
  formsVectorShiftCompare ++
  formsCryptoFaults ++
  formsTransfer

theorem checkedFaultFamilies : CheckedFaults formsFaultFamilies :=
  (CheckedFaults.append (CheckedFaults.append (CheckedFaults.append (CheckedFaults.append (CheckedFaults.append (CheckedFaults.append (CheckedFaults.append (CheckedFaults.append checkedVectorArith checkedVectorEod) checkedVectorIndexed) checkedVectorLogic) checkedVectorLoops) checkedVectorPairs) checkedVectorShiftCompare) checkedCryptoFaults) checkedTransferFaults)

theorem formsFaultFamilies_length : formsFaultFamilies.length = 205 := by
  simp only [formsFaultFamilies, formsVectorArith, formsVectorEod, formsVectorIndexed, formsVectorLogic, formsVectorLoops, formsVectorPairs, formsVectorShiftCompare, formsCryptoFaults, formsTransfer,
    List.length_append, List.length_cons, List.length_nil]
  <;> rfl

theorem formsCensusFamilies_nodup : formsCensusFamilies.Nodup := by decide +kernel

theorem formsCensusFamilies_inventory : ∀ f ∈ formsCensusFamilies, (fullInventory f).isSome := by
  decide +kernel

theorem formsProfileFamilies_nodup : formsProfileFamilies.Nodup := by decide +kernel

theorem formsProfileFamilies_inventory : ∀ f ∈ formsProfileFamilies, (fullInventory f).isSome := by
  decide +kernel

theorem formsFaultFamilies_nodup : formsFaultFamilies.Nodup := by decide +kernel

theorem formsFaultFamilies_inventory : ∀ f ∈ formsFaultFamilies, (fullInventory f).isSome := by
  decide +kernel

end
end IsaWitness.Std.Cycle.Proof
