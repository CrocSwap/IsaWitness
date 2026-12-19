/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.WalkState
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Oracle
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Census.C27bSelect
public import IsaWitness.ModelIface.Arch.Interface.Defs.Census.C27bSelect
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-! Paired leaf attributes with the model's bounded selection loops. -/


variable [IsaWitness.ModelIface.Step.StepFacts]
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Census IsaWitness.Std.Kit.Closure
set_option autoImplicit false

private theorem checkedIntLoop {β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hb : ∀ i h v, Checked (body i h v))
    (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    Checked (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
    exact checkedBind (hb idx mem v) fun
      | .done a => pairedPure a
      | .yield a => ih a
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out]
    exact pairedPure v

private theorem checkedIntLoopE {ε β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailME ε (ForInStep β))
    (hb : ∀ i h v, CheckedE (body i h v))
    (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    CheckedE (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
    exact checkedBindE (hb idx mem v) fun
      | .done a => checkedPureE a
      | .yield a => ih a
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out]
    exact checkedPureE v

theorem checkedIntForIn {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β)) (hb : ∀ i v, Checked (body i v)) :
    Checked (forIn range init body) :=
  checkedIntLoop range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)

theorem checkedIntForInE {ε β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailME ε (ForInStep β)) (hb : ∀ i v, CheckedE (body i v)) :
    CheckedE (forIn range init body) :=
  checkedIntLoopE range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)

public theorem C6WalkQueryLeaf.ArmFull.Functions.C27bSelect (allowed : BitVec 256) :
    Checked (C27bSelect allowed) := by
  rw [modelSelector_eq]
  apply checkedRunE
  unfold modelSelector
  simp only [pure_bind]
  refine checkedBindE (checkedIntForInE _ _ _ (fun _ _ => checkedPureE _)) fun size => ?_
  refine checkedBindE (checkedLiftE (checkedAssert _ _)) fun _ => ?_
  refine checkedBindE (checkedLiftE (pairedOccLabel _)) fun label => ?_
  refine checkedBindE (checkedMapE _ (checkedLiftE (checkedRange label _ _))) fun rank => ?_
  refine checkedBindE (checkedIntForInE _ _ _ ?_) fun _ => ?_
  · intro idx rest
    rw [modelSelectStep_eq]
    unfold selectStep
    split
    · split
      · exact checkedEarly _
      · exact checkedPureE _
    · exact checkedPureE _
  · exact checkedBindE (checkedLiftE
                        (by unfold _root_.ArmFull.Functions.Unreachable; walk_query_step))
                        (fun _ => checkedPureE _)
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure

@[expose] public section

#scoped_call_slice ArmFull.Functions.S1ConstrainUnpredictableRESMAIR
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 8 by walk_query_step

theorem C6WalkQueryLeaf.ArmFull.Functions.C27bMAIR (s1aarch64 : Bool) :
    Checked (_root_.ArmFull.Functions.C27bMAIR s1aarch64) := by
  unfold _root_.ArmFull.Functions.C27bMAIR
  simp only [bind_pure, pure_bind]
  refine checkedBind (checkedIntForIn _ _ _ ?_) fun allowed => ?_
  · intro idx allowed
    refine checkedBind (C6WalkQueryLeaf.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)
        (fun _ => ?_)
    walk_query_step
  · exact checkedBind (C6WalkQueryLeaf.ArmFull.Functions.C27bSelect allowed) (fun _ => pairedPure _)

end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure

@[expose] public section

#scoped_call_slice ArmFull.Functions.AArch64_S1NextWalkStateLeaf
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 10 by walk_query_step
end
end
