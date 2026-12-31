/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelConformance
public section
open IsaWitness.Release
namespace IsaWitness.Std.MemModel.Conformance
open Bridge WriteBack CatEmbed
set_option autoImplicit false

variable {v : Variant} {T : RunTrace} {thr : Nat → Nat} {bars : Nat → List BarrierKind}
  {wb : RunEvB T.toIface bars → Prop} {ex : CandidateExec (Ev wb)}

/-- Dropping barrier events preserves all selected write-backs. -/
theorem memEmbedding
    (hr : WriteBack.Realizes v (bar T.toIface thr bars) (barFacts (marks T)) wb ex) :
    Embedding (memW wb) ex := memW_embedding hr

/-- Restriction preserves consistency and joint boundary acyclicity on memory events. -/
theorem restrict
    (hr : WriteBack.Realizes v (bar T.toIface thr bars) (barFacts (marks T)) wb ex)
    (hc : Cat.Consistent v ex) (hb : BlocksAtAtomicMTBW v T.toIface bars ex) :
    WriteBack.Realizes v (mt T.toIface thr) (marks T) (fun e => wb (.mem e)) (pull ex (memW wb)) ∧
      Cat.Consistent v (pull ex (memW wb)) ∧ BlocksAtAtomicMTW v T.toIface (pull ex (memW wb)) :=
  restrictW hr hc hb

/-- A barrier proof on each run supplies the full memory-only atomic-boundary premise. -/
theorem conforms_of_bar {C : ChipMemConfig} {runs : Computed.Runs}
    (h : ∀ T t, runs T t → ∃ bs, Conformance.BarRun C.variant T t bs) :
    ConformsRunMTA C runs := by
  intro T t p
  obtain ⟨bs,hb⟩ := h T t p
  exact bar_mt (R := T.toIface) (thr := t) (bars := bs) (facts := marks T) hb

end IsaWitness.Std.MemModel.Conformance
