/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WalkState
import IsaWitness.ModelIface.Arch.Interface.Defs.Census.C27bSelect
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-!
# Walk Congruence (b) W3 — Leaf Attributes & Bounded Selection Loops

Replays `Leak/Walk/LeafAttributes.lean` under `WalkCongr`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Census IsaWitness.Std.Kit.Closure
set_option linter.unusedSectionVars false

private theorem congrIntLoop {β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hb : ∀ i h v, WalkCongr (body i h v))
    (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    WalkCongr (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
    exact congrBind (hb idx mem v) fun
      | .done a => congrPure a
      | .yield a => ih a
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out]
    exact congrPure v

private theorem congrIntLoopE {ε β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailME ε (ForInStep β))
    (hb : ∀ i h v, WalkCongrE (body i h v))
    (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    WalkCongrE (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
    exact congrBindE (hb idx mem v) fun
      | .done a => congrPureE a
      | .yield a => ih a
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out]
    exact congrPureE v

theorem congrIntForIn {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β)) (hb : ∀ i v, WalkCongr (body i v)) :
    WalkCongr (forIn range init body) :=
  congrIntLoop range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)

theorem congrIntForInE {ε β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailME ε (ForInStep β)) (hb : ∀ i v, WalkCongrE (body i v)) :
    WalkCongrE (forIn range init body) :=
  congrIntLoopE range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)

theorem WalkCongrLeaf.ArmFull.Functions.C27bSelect (allowed : BitVec 256) :
    WalkCongr (C27bSelect allowed) := by
  rw [modelSelector_eq]
  apply congrRunE
  unfold modelSelector
  simp only [pure_bind]
  refine congrBindE (congrIntForInE _ _ _ (fun _ _ => congrPureE _)) fun size => ?_
  refine congrBindE (congrLiftE (congrAssert _ _)) fun _ => ?_
  refine congrBindE (congrLiftE (congrOccLabel _)) fun label => ?_
  refine congrBindE (congrMapE _ (congrLiftE (congrRange label _ _))) fun rank => ?_
  refine congrBindE (congrIntForInE _ _ _ ?_) fun _ => ?_
  · intro idx rest
    rw [modelSelectStep_eq]
    unfold selectStep
    split
    · split
      · exact congrEarly _
      · exact congrPureE _
    · exact congrPureE _
  · exact congrBindE (congrLiftE
      (by unfold _root_.ArmFull.Functions.Unreachable; walk_congr_step))
      (fun _ => congrPureE _)

#scoped_call_slice ArmFull.Functions.S1ConstrainUnpredictableRESMAIR
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 8 by walk_congr_step

theorem WalkCongrLeaf.ArmFull.Functions.C27bMAIR (s1aarch64 : Bool) :
    WalkCongr (_root_.ArmFull.Functions.C27bMAIR s1aarch64) := by
  unfold _root_.ArmFull.Functions.C27bMAIR
  simp only [bind_pure, pure_bind]
  refine congrBind (congrIntForIn _ _ _ ?_) fun allowed => ?_
  · intro idx allowed
    refine congrBind (WalkCongrLeaf.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)
      (fun _ => ?_)
    walk_congr_step
  · exact congrBind (WalkCongrLeaf.ArmFull.Functions.C27bSelect allowed) (fun _ => congrPure _)

#scoped_call_slice ArmFull.Functions.AArch64_S1NextWalkStateLeaf
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 10 by walk_congr_step
