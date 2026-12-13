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

private theorem pamax_det (s : State) :
    DetH (AArch64_PAMax ()) (AArch64_PAMax ()) s Eq := by
  unfold AArch64_PAMax
  det_tac

-- CORE: only the 64 KiB level-one case reads PAMax; cfgAt records its value.
theorem block_ok : StBlock := by
  intro s s0 va c wp0 w hyp L hL
  have granule : w.tgx = c.tgx := (congrArg Prod.fst hyp.proj).trans hyp.facts.tgx.symm
  rw [granule]
  intro t ht
  by_cases gated : c.tgx = .TGx_64KB ∧ L = 1
  · obtain ⟨hg, rfl⟩ := gated
    obtain ⟨m, hm, hc⟩ := hyp.facts.pamax
    have runs :=
      (pamax_det s0).runVal (p := id) hm hyp.regs
    obtain ⟨v, u, run, frame, same⟩ := runs t ht
    change v = m at same
    subst v
    refine ⟨decide (m ≥ 52), u, ?_, frame, ?_⟩
    · have one : ((((1 : Nat) : Int) == 1)) = true := rfl
      have two : ((((1 : Nat) : Int) == 2)) = false := rfl
      simp only [AArch64_BlockDescSupported, hg, SailME.run, PreSail.PreSailME.run,
        ExceptT.lift, ExceptT.mk, ExceptT.run, ExceptT.bind, ExceptT.bindCont, bind,
        EStateM.bind, EStateM.map, Pure.pure, EStateM.pure, liftM, monadLift,
        MonadLift.monadLift, ExceptT.pure, Functor.map,
        BitVec.reduceBEq, Bool.false_eq_true, Bool.or_false, ↓reduceIte, one, two, run]
      rfl
    · simp only [Cfg.blockOK, hg, Nat.reduceBEq, Bool.true_and, Bool.or_false, hc]
  · have levels : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 := by omega
    rcases levels with rfl | rfl | rfl | rfl <;> cases hg : c.tgx
    all_goals
      first | exact False.elim (gated ⟨hg, rfl⟩) |
        exact ⟨c.blockOK _, t, by simp only [Cfg.blockOK, hg]; rfl, Frame.refl t, rfl⟩


end IsaWitness.Std.Translate.Proof
