module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Arith

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-- The model's next-level descriptor address (64-bit descriptors) is the table base ORed with the
VA index of the
level, shifted by the descriptor size: the spec's `descAddr` below the start level. -/
theorem ttEntryAddress_runs (tgx : TGx) (level : Nat) (hl1 : 1 ≤ level) (hl : level ≤ 3) (skl :
    BitVec 2)
    (txsz : BitVec 6) (va : BitVec 64) (tb : FullAddress) (s : State) {P : FullAddress → State →
        Prop}
    (hP : ∀ a t, Frame s t → a.paspace = tb.paspace →
      a.address.toNat = tb.address.toNat ||| field va.toNat ((3 - level) * stride tgx + granuleBits
          tgx +
        stride tgx - 1) ((3 - level) * stride tgx + granuleBits tgx) <<< 3 → P a t) :
    Runs (AArch64_TTEntryAddress (level : Int) 0#1 skl tgx txsz va tb) s P := by
  have e01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
  unfold AArch64_TTEntryAddress
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l t ht =>
      Runs.quiet (Quiet.intAt _) fun _ => ?_))
  rcases (by omega : level = 1 ∨ level = 2 ∨ level = 3) with rfl | rfl | rfl <;> cases tgx
  all_goals simp only [TGxGranuleBits, FINAL_LEVEL, stride, granuleBits, Nat.reduceSub,
              Nat.reduceMul,
    Nat.reduceAdd, e01, Bool.false_eq_true, ite_false, Int.reduceSub, Int.reduceMul, Int.reduceAdd,
        Int.reduceLE,
    Int.reduceLT, Int.reduceGE]
  all_goals refine Runs.bind (Runs.assert (by decide) (Runs.bind (Runs.assert (by decide) ?_)))
  all_goals refine Runs.bind (Runs.bind (Runs.occLabel _ fun l2 t2 ht2 =>
    Runs.quiet (Quiet.fullAddress _) fun _ => Runs.pure (hP _ _ (ht.trans ht2) rfl ?_)))
  all_goals refine (or_index_toNat tb.address va _ _ (by
              simp only [e01, Bool.false_eq_true, ite_false]; decide)
    (by simp only [e01, Bool.false_eq_true, ite_false]; decide)).trans ?_
  all_goals simp only [e01, Bool.false_eq_true, ite_false]
  all_goals rfl
end IsaWitness.Std.Translate.Proof
