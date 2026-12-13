/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

set_option maxRecDepth 8192 in
private theorem contigPolicy (s : State) :
    __IMPDEF_boolean "Translation fault on misprogrammed contiguous bit" s = .ok false s := rfl

-- CORE: in the admitted granule/level cases ContiguousSize succeeds. The frozen
-- implementation policy returns false even if the contiguous run exceeds IASize.
private theorem contiguousSize_ok (c : Cfg) (L : Nat)
    (valid : L = 3 ∨ c.blockOK L = true) (present : ∃ d, c.contiguous L d = true) :
    ContiguousSize 0#1 c.tgx (L : Int) = pure (contiguousLog c.tgx L : Int) := by
  obtain ⟨d, hd⟩ := present
  cases tg : c.tgx
  · have levels : L = 1 ∨ L = 2 ∨ L = 3 := by
      simpa [Cfg.blockOK, tg, or_comm, or_left_comm, or_assoc] using valid
    rcases levels with rfl | rfl | rfl <;> rfl
  · have levels : L = 2 ∨ L = 3 := by simpa [Cfg.blockOK, tg, or_comm] using valid
    rcases levels with rfl | rfl <;> rfl
  · have levels : L = 2 ∨ L = 3 := by
      by_cases levelOne : L = 1
      · subst L
        simp [Cfg.contiguous, tg, isG4, isG16, isG64] at hd
      · simpa [Cfg.blockOK, tg, levelOne, or_comm] using valid
    rcases levels with rfl | rfl <;> rfl

theorem contigFault_ok : StContigFault := by
  intro s s0 va c wp0 w hyp L valid present t ht
  have granule : w.tgx = c.tgx := (congrArg Prod.fst hyp.proj).trans hyp.facts.tgx.symm
  have policy := hyp.facts.contig
  unfold runVal at policy
  rw [contigPolicy] at policy
  change some false = some c.contigFault at policy
  have disabled := (Option.some.inj policy).symm
  refine ⟨false, t, ?_, Frame.refl t, ?_⟩
  · rw [granule]
    unfold AArch64_ContiguousBitFaults
    rw [contiguousSize_ok c L valid present]
    simp only [bind, EStateM.bind, pure, EStateM.pure]
    split
    · rw [contigPolicy]
    · rfl
  · simp [disabled]


end IsaWitness.Std.Translate.Proof
