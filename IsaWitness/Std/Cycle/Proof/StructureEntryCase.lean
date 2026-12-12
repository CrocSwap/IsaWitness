/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.StructureEntryDefs
public import IsaWitness.Std.Cycle.Proof.StructureOtherExitEC
import all IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Proof.EntryExecCases
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.TakenRegsFPDefs
import all IsaWitness.Std.Cycle.Proof.LaneRunDefs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem StructureEntry.prefix {real : Type} [SailReal real] (h : StructureEntry real inv s t) :
    ∃ f x dr w, ReachExec s f x dr w ∧ ∃ prior i rest, structureTargets w = prior ++ i :: rest ∧
      LaneAgree prior (projRegs s) (projRegs t) := by
  obtain ⟨_, _, f, x, dr, w, _, _, _, _, reach, _, _, _, _, _, same, pre, i, rest, eq, agree, _⟩ := h
  exact ⟨f, x, dr, w, reach, pre, i, rest, eq, same.symm ▸ agree⟩

theorem entryStructure_of_form (H : S3Hyp inv s c acc)
    {f x r u : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (hw : Boundary.cycleSvcWord s = none)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (sys : d.form ∉ residualOther)
    (err : (∃ e, (cs.prog real d.fields).run r = .error (.User e) u ∧
      (IsUNDEFINED e || IsUNPREDICTABLE e) = true ∧ ExecW x u ∧
      execHandler dr.1 dr.2 e u = .error (.User (.Error_ExceptionTaken ())) t ∧
      projRegs t = projRegs u) ∨
    ((cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u ∧
      u.regs.PSTATE.EL ≠ 0#2 ∧ SyncEnd u t)) :
    ProjEndFP s t ∨ StructureEntry real inv s t := by
  have before := projRegs_of_execForm H.toS3HypBase reach form
  have finish (good : FormExitFP (cs.prog real d.fields) x r) :
      ProjEndFP s t ∨ StructureEntry real inv s t := by
    obtain ⟨undef, taken⟩ := good u
    rcases err with ⟨e, he, hk, ready, _, eq⟩ | ⟨he, hel, hend⟩
    · exact Or.inl (.inl (eq.trans ((undef e he hk ready).trans before)))
    · obtain ⟨ready, post⟩ := taken he hel
      exact Or.inl ((projEndFP_congr before).mp (projEndFP_syncEnd post hend ready hel))
  rcases structureOtherExitEC H reach form args sys with good | ⟨mem, v, runV, lane, ec⟩
  · exact finish good
  rcases err with ⟨e, he, hk, _⟩ | ⟨he, hel, hend⟩
  · cases he.symm.trans runV
    contradiction
  cases he.symm.trans runV
  have ready := lane
  obtain ⟨_, _, _, _, _, ep, _⟩ := ready
  have same := Release.projRegs_of_syncEnd hend ep hel
  rw [before] at lane
  exact .inr ⟨hw, by rw [Release.syncEnd_keeps_entryEsr hend ep]; exact ec,
    f, x, dr, w, r, u, d, cs, reach, form, mem, he, hel, hend, same, lane⟩

end
end IsaWitness.Std.Cycle.Proof
