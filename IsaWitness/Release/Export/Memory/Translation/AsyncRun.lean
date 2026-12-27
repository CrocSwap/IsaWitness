/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.ModelIface.Arch.Export.UserAsync
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.AsyncDescWrites
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.AsyncReadOutside
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FlatStoreRanges
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.WalkDisjoint
public import IsaWitness.Cycle.Export.UserTranslationFacts
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Defs.CodeBytesKept
public import IsaWitness.Release.Export.Defs.WalkBytesKept
public import IsaWitness.Release.Export.Proof.Translation.AsyncCode
public import IsaWitness.Release.Export.Proof.Translation.FlatCodeFrame

open IsaWitness.Release.Export.Assumptions (RunPremises)
open IsaWitness.Release.Export.Proof.Translation (CodeBytesKept WalkBytesKept)
@[expose] public noncomputable section
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Std
open IsaWitness.Std.Release
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Translation IsaWitness.Release.Export.Proof.Translation

namespace IsaWitness.Std.Release
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
variable {s t : State} {acc : AccessDescriptor} {c : Cfg}
variable {canon inv : InventoryWitnesses}

theorem RunPremises.exists_of_walk_kept (h : RunPremises s c acc) (regs : t.regs = s.regs)
    (kept : WalkBytesKept s t s.regs._PC acc c)
    (code : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4,
        ((applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome) :
    ∃ a, accessOf a true = accessOf acc true ∧ RunPremises t c a := by
  have sc : InScope s s.regs._PC acc c := by cases h.tr <;> assumption
  obtain ⟨a, ha, eq, scopeT⟩ :=
    IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs.fetchAcc_of_scope h.hacc (IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope.scope_of_walk sc regs kept.walk kept)
  refine ⟨a, eq, ?_⟩
  refine ⟨by rw [regs]; exact h.el0, by rw [regs]; exact h.aarch64,
    by rw [regs]; exact h.seeClean, by rw [regs]; exact h.noTx, ha, ?_, ?_,
    by rw [regs]; exact h.hnoReset, by rw [regs]; exact h.hnoIllegal⟩
  · rw [regs]
    cases h.tr with
    | mapped scope mem ok =>
      refine .mapped scopeT (IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope.memPremises_of_regs mem h.el0 regs) ?_
      rw [eq, kept.walk]
      intro alt halt
      obtain ⟨pa, a, g, p, e, mm, fit, _⟩ := ok alt halt
      exact ⟨pa, a, g, p, e, mm, fit, code alt halt pa a g p e⟩
    | fault k l scope mem fault =>
      refine .fault k l scopeT (IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope.memPremises_of_regs mem h.el0 regs) ?_
      rw [eq, kept.walk]
      exact fault
  · rw [regs, eq, kept.walk]
    exact h.noResidual

theorem RunPremises.of_local_change (h : RunPremises s c acc) (regs : t.regs = s.regs)
    (kept : WalkBytesKept s t s.regs._PC acc c) (code : CodeBytesKept s t c acc) :
    ∃ a, accessOf a true = accessOf acc true ∧ RunPremises t c a := by
  apply IsaWitness.Std.Release.RunPremises.exists_of_walk_kept h regs kept
  intro alt ha pa a g p ok i hi
  rw [code.updated ha ok i hi]
  cases h.tr with
  | mapped _ _ allOk =>
    obtain ⟨_, _, _, _, out, _, _, bytes⟩ := allOk alt ha
    rw [ok] at out
    cases out
    exact bytes i hi
  | fault _ _ _ _ allFault => rw [allFault alt ha] at ok; cases ok

end IsaWitness.Std.Release
