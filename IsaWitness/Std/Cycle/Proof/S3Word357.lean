/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Word357System
public import IsaWitness.Std.Cycle.Proof.S3LandScope
public import IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedEnc
import all IsaWitness.Std.Cycle.Proof.S3LandScope
import all IsaWitness.Std.Cycle.Proof.S3LandScopeKinds
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDXP
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXP
import all IsaWitness.Std.Forms.System.KeyedWitness
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Forms.System.Sysl
import all IsaWitness.Std.Forms.System.Sysp

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem regCases357S_of_inventory (f : Form) (W : FormWitness f) (hW : fullInventory f = some W) :
    RegCases357S W := by
  have h := List.all_eq_true.mp landKindsCheck_eq f (allForms_mem f)
  rw [hW] at h
  rcases Bool.or_eq_true_iff.mp h with hs | hk
  · rcases landSpecial_cases f hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : W = Forms.LoadStore.Exclusive.LDAXP.witness := Option.some.inj (hW.symm.trans rfl)
      exact regCases357S_of_calls (by decide +kernel)
    · obtain rfl : W = Forms.LoadStore.Exclusive.LDXP.witness := Option.some.inj (hW.symm.trans rfl)
      exact regCases357S_of_calls (by decide +kernel)
    · obtain rfl : W = Forms.System.Mrs.keyedWitness := Option.some.inj (hW.symm.trans rfl)
      exact regCases357S_Mrs
    · obtain rfl : W = Forms.System.Msr.keyedWitness := Option.some.inj (hW.symm.trans rfl)
      exact regCases357S_Msr
    · obtain rfl : W = Forms.System.MsrImmediate.fullWitness := Option.some.inj (hW.symm.trans rfl)
      exact regCases357S_MsrImmediate
    · obtain rfl : W = Forms.System.Sys.fullWitness := Option.some.inj (hW.symm.trans rfl)
      exact regCases357S_Sys
    · obtain rfl : W = Forms.System.Sysl.fullWitness := Option.some.inj (hW.symm.trans rfl)
      exact regCases357S_Sysl
    · obtain rfl : W = Forms.System.Sysp.fullWitness := Option.some.inj (hW.symm.trans rfl)
      exact regCases357S_Sysp
  · apply regCases357S_of_calls
    intro hm
    exact Bool.false_ne_true (List.all_eq_true.mp hk .sys hm)

private theorem join357S {α : Type} (u : State) (c : Call α)
    (h : LandScopeQ u c ∧ RegQ357S u c) : LandScopeQ357S u c := by
  refine ⟨⟨h.1, ?_⟩, ?_⟩
  · cases c <;> try exact trivial
    case sys op => cases op <;> first | exact trivial | exact h.2 | exact h.2.1
  · cases c <;> try exact trivial
    case sys op => cases op <;> first | exact trivial | exact h.2.2

/-- Structural restrictions on the executed word suffice. The configuration belongs at cycle start. -/
theorem runScope_of_word357S (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State)
    (hcanon : ∀ f w, inv f = some w → fullInventory f = some w)
    (hword : ∀ sF sX drawn w, ReachExec s sF sX drawn w → WordOK357S w) :
    S3RunScope real @LandScopeQ357S inv s := by
  have old := runScope_of_word real inv s hcanon (fun a b d w hr => (hword a b d w hr).1)
  intro sF sX sExec drawn w d cs hR hE
  have henc : d.witness.spec.encode d.fields = w := by
    rcases hE.2.2 with ⟨h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩
    · exact s7_classify_sound inv w d h
    · exact classifyAbove_sound inv _ w d h
  have hw := hword sF sX drawn w hR
  rw [← henc] at hw
  refine Prog.CallArgs.monoQD (Q := fun u c => LandScopeQ u c ∧ RegQ357S u c) (@join357S)
    (callArgs_and (old sF sX sExec drawn w d cs hR hE) ?_)
  obtain ⟨f, W, hi, x⟩ := d
  exact regCases357S_of_inventory f W (hcanon f W hi) cs hE.1 real x hw

end
end IsaWitness.Std.Cycle.Proof
