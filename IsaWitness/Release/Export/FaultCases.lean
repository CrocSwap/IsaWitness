/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Release.Export.FaultCase
public import IsaWitness.Release.Export.Proof.Effects.FaultRun

/-! # User L2 (M9) Register projection for exact and fault-ordered error cases. -/

@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Release.Export.FormInventory

namespace IsaWitness.Release.Export.Faults
set_option autoImplicit false

def ErrorCallQ {α : Type} (u : State) (a : Call α) : Prop :=
  LandScopeQ357S u a ∧ CensusEncQV2 u a

/-- Primitive entry fact needed only for direct exception calls. The return address and
offset are fixed by the fault-order check, including on a retry. -/
def DirectEntryProjection : Prop :=
  ∀ (u : State) (el : BitVec 2) (rec : ExceptionRecord), CycleExecReady u →
    ExecFrame u.regs →
    PartTakenQ u (.exc (.takeException el rec u.regs._PC 0)) →
    ∃ t, (Call.exc (.takeException el rec u.regs._PC 0)).run u =
      .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs u

variable {inv : InventoryWitnesses}

def FaultCase (real : Type) [SailReal real] (x r : State) (d : DecodedForm inv)
    (cs : Case d.witness.spec.Fields) : Prop :=
  ExecInvP (censusWritesFp d.witness) x r ∧
  (cs.prog real d.fields).CallArgs @FaultArg (fun _ => True) ∧
  Prog.ErrorQuiet (Exception.Iesb.entryReadLocs ++ errorOrderUserLocs) @PartTakenTerm
    (cs.prog real d.fields) ∧
  ErrorCalls @ErrorCallQ (censusWritesFp d.witness) (nonDirect d.witness.effects.calls) x
    @PartTakenTerm

variable {real : Type} [SailReal real] [SailReal.Laws real]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
    [IsaWitness.ModelIface.ModelFacts.ForArch] [RestoreAlg.Facts] [RestoreCompose.Facts]

theorem CheckedFaults.faultCase {fs : List Form} (checked : CheckedFaults fs)
    {f x r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (H : S3HypFullG fullInventory inv s c acc) (reach : ReachExec s f x drawn w)
    (form : ExecForm real inv w x r d cs) (mem : d.form ∈ fs)
    (simple : ErrorCalls @ErrorCallQ (censusWritesFp d.witness) simpleKinds x @PartTakenTerm) :
    FaultCase real x r d cs := by
  obtain ⟨init, fa, hq, sub⟩ := checked.at_case H reach form mem
  exact ⟨init, fa, hq, fun a u hk => simple a u (sub _ hk)⟩

end IsaWitness.Release.Export.Faults
