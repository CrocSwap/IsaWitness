/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.WriteErrorCalls
public import IsaWitness.Std.Cycle.Proof.AtomicErrorCalls
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3GapCtx
import all IsaWitness.Std.Cycle.Proof.S3El3Traps.Defs
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Cycle.Proof.EntryExecCases
public import IsaWitness.Std.Cycle.Proof.RetryTailProjection
public import IsaWitness.Std.Release.Premises.SvcHost
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
import all IsaWitness.Std.Cycle.Proof.S3HypDefs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section


variable {inv : InventoryWitnesses} {s r : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- The canonical inventory supplies both the write bound and the separation
of the actual decoded form's footprint. -/
theorem censusWriteFp (d : DecodedForm inv) (H : S3HypBase inv s c acc) :
    WriteFpOK (censusWritesFp d.witness) ∧ (censusWritesFp d.witness).Pairwise Exception.Disj := by
  have canon := H.invCanon _ _ d.inInv
  have cen := S3PartTakenCensusV2.inventory_census2_v2 S3CensusSlowV2.censusSlowV2_proved _ _ canon
  exact ⟨cen.1.2.2, cen.1.2.2.2.1⟩

theorem censusStoreAtomicErrorCalls (d : DecodedForm inv) (H : S3HypBase inv s c acc)
    (ctx : GapCtx (censusWritesFp d.witness) r) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls (censusWritesFp d.witness) [.write, .writeP, .writePO, .atomic] r @term := by
  have hw := (censusWriteFp d H).1
  intro α a u hk hi hq
  exact ErrorCalls.append (ks := [.write, .writeP, .writePO]) (ls := [.atomic])
    (storeErrorCalls_of_gapCtx hw ctx @term) (atomicErrorCalls @term ctx hw) a u hk hi hq

end
end IsaWitness.Std.Cycle.Proof
