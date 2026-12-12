/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.PairFaultOrder
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Literal.Defs
import all IsaWitness.Std.Kit.LoadStore.Prefetch.Defs
import all IsaWitness.Std.Kit.LoadStore.Ldra.Defs
import all IsaWitness.Std.Kit.LoadStore.Writeback.Defs
import all IsaWitness.Std.Kit.Memory.Defs.AccDescEL0
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.DirectErrorCall
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Base.Schema.Defs

open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace FaultOrder

theorem literalRead (n : Nat) (sg : Bool) (rt : BitVec 5) (off : BitVec 64) :
    FaultOrder (litProg n sg rt off) :=
  peek fun _ => closed.bump (accGpr _ _ _ _ fun _ =>
    call (fun _ h => h) (fun _ => trivial) fun _ => afterWrite speQuiet)

theorem preBase (rn : BitVec 5) {k : BitVec 64 → Prog} (h : ∀ a, FaultOrder (k a)) :
    FaultOrder (pbaseProg rn k) := by
  unfold pbaseProg
  split <;> exact peek h

theorem prefetch (a b : Nat) (rn : BitVec 5) (tc : Bool) :
    FaultOrder (prefetchProg a b rn tc) :=
  closed.bump (closed.bump (accGpr _ _ _ _ fun _ => preBase rn fun _ => closed.bump spe))

-- CORE: both address authentication and the optional SP check precede the read.
theorem authCheck (rn : BitVec 5) {p : Prog} (h : FaultOrder p) :
    FaultOrder (spCheckIf rn p) := by
  unfold spCheckIf
  split
  · exact closed.bump (skip (closed.test (call (fun _ h => h) (fun _ => trivial) (fun _ => h)) h))
  · exact h

theorem authLoad (rn rt : BitVec 5) (off : BitVec 64) (key wb tc : Bool) :
    FaultOrder (ldraProg rn rt off key wb tc) := by
  unfold ldraProg
  apply closed.bump
  apply accGpr
  intro acc
  have tail : ∀ w u, FaultOrder (ldraTail rn rt off key w u acc) := by
    intro w u
    unfold ldraTail
    apply preBase
    intro _
    exact call (fun _ h => h) (fun _ => trivial) fun _ => authCheck rn
      (call (fun _ h => h) (fun _ => trivial) fun _ => afterWrite (wbQuiet rn w u _))
  unfold ldraOverlap
  split
  · apply choice
    intro _
    split
    · exact fail
    · exact fail
    · apply tail
    · apply tail
  · apply tail

end FaultOrder

open FaultOrder
@[expose] def indexOfLiteral {f : Form} (_ : FormWitness f) : Form := f

private theorem okLiteral0 : CensusFaultForm Forms.LoadStore.LdrLit.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases; intro x
    apply literalRead⟩

private theorem okLiteral1 : CensusFaultForm Forms.LoadStore.LdrswLit.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases; intro x
    apply literalRead⟩

private theorem okLiteral2 : CensusFaultForm Forms.LoadStore.PrfmLit.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases; intro x
    exact peek fun _ => closed.bump (accGpr _ _ _ _ fun _ => closed.bump spe)⟩

private theorem okLiteral3 : CensusFaultForm Forms.LoadStore.Rprfm.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases; intro x
    exact preBase _ fun _ => peek fun _ => closed.bump done⟩

private theorem okLiteral4 : CensusFaultForm Forms.LoadStore.PrfmReg.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.eodCases; intro b x
    apply eod; exact peek fun _ => closed.bumps _ (prefetch _ _ _ _)⟩

private theorem okLiteral5 : CensusFaultForm Forms.LoadStore.Prfum.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.eodCases; intro b x
    apply eod; apply prefetch⟩

private theorem okLiteral6 : CensusFaultForm Forms.LoadStore.PrfmImm.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.eodCases; intro b x
    apply eod; apply prefetch⟩

private theorem okLiteral7 : CensusFaultForm Forms.LoadStore.Ldra.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.eodCases; intro b x
    apply closed.test; (· apply eod; apply authLoad); exact eod b fail⟩

@[expose] noncomputable def formsLiteral : List Form :=
  [indexOfLiteral Forms.LoadStore.LdrLit.witness,
   indexOfLiteral Forms.LoadStore.LdrswLit.witness,
   indexOfLiteral Forms.LoadStore.PrfmLit.witness,
   indexOfLiteral Forms.LoadStore.Rprfm.witness,
   indexOfLiteral Forms.LoadStore.PrfmReg.witness,
   indexOfLiteral Forms.LoadStore.Prfum.witness,
   indexOfLiteral Forms.LoadStore.PrfmImm.witness,
   indexOfLiteral Forms.LoadStore.Ldra.witness]

theorem checkedLiteral : CheckedCensus formsLiteral := by
  refine CheckedCensus.cons Forms.LoadStore.LdrLit.witness rfl okLiteral0 ?_
  refine CheckedCensus.cons Forms.LoadStore.LdrswLit.witness rfl okLiteral1 ?_
  refine CheckedCensus.cons Forms.LoadStore.PrfmLit.witness rfl okLiteral2 ?_
  refine CheckedCensus.cons Forms.LoadStore.Rprfm.witness rfl okLiteral3 ?_
  refine CheckedCensus.cons Forms.LoadStore.PrfmReg.witness rfl okLiteral4 ?_
  refine CheckedCensus.cons Forms.LoadStore.Prfum.witness rfl okLiteral5 ?_
  refine CheckedCensus.cons Forms.LoadStore.PrfmImm.witness rfl okLiteral6 ?_
  refine CheckedCensus.cons Forms.LoadStore.Ldra.witness rfl okLiteral7 ?_
  exact CheckedCensus.nil

end
end IsaWitness.Std.Cycle.Proof

