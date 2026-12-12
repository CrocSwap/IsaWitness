/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.OtherCycleRegs
public import IsaWitness.Std.Release.Boundary.Defs
public import IsaWitness.Std.Cycle.Proof.EntryExecCases
public import IsaWitness.Std.Cycle.Proof.RetryTailProjection
public import IsaWitness.Std.Release.Premises.SvcHost
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- Only an SVC receipt can require a four-byte correction. -/
@[expose] def EntryOffset (s t : State) : Prop :=
  ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧
    {projRegs t with pc := (projRegs t).pc - k} = projRegs s ∧
    (k = 4#64 → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧ Boundary.cycleSvcWord s ≠ none)

/-- The converse uses the host configuration because SVC can itself trap. -/
@[expose] def EntryHostPC (s t : State) : Prop :=
  SvcHost s → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 →
    Boundary.cycleSvcWord s ≠ none → (projRegs t).pc - 4#64 = (projRegs s).pc

theorem entryCycle357S (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S inv s c acc) (cfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    (other : Boundary.cycleSvcWord s = none → OtherFormRegs real inv s)
    (svc : Boundary.cycleSvcWord s ≠ none → ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧
      {projRegs t with pc := (projRegs t).pc - k} = projRegs s ∧
      (k = 4#64 → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21)) : EntryOffset s t := by
  by_cases h : Boundary.cycleSvcWord s = none
  · refine ⟨0#64, Or.inl rfl, ?_, ?_⟩
    · simp [otherCycle_regs real start cfg wr hc nz (other h)]
    · intro he
      contradiction
  · obtain ⟨k, hk, eq, syn⟩ := svc h
    exact ⟨k, hk, eq, fun he => ⟨syn he, h⟩⟩

theorem EntryOffset.host_exact (off : EntryOffset s t) (pc : EntryHostPC s t) (host : SvcHost s) :
    ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧
      {projRegs t with pc := (projRegs t).pc - k} = projRegs s ∧
      (k = 4#64 ↔ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧ Boundary.cycleSvcWord s ≠ none) := by
  obtain ⟨k, hk, eq, syn⟩ := off
  refine ⟨k, hk, eq, syn, ?_⟩
  rintro ⟨ec, word⟩
  have h : (projRegs t).pc - k = (projRegs s).pc := congrArg (fun r => r.pc) eq
  have he := h.trans (pc host ec word).symm
  have ha := congrArg (fun b => (projRegs t).pc - b) he
  simpa [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc, BitVec.add_comm] using ha

end
end IsaWitness.Std.Cycle.Proof

