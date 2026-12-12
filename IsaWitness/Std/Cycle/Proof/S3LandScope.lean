/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3LandScopeSys
public import IsaWitness.Std.Cycle.Proof.S3LandScopeLdxp
public import IsaWitness.Std.Cycle.Proof.S3LandScopeWords
public import IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Forms.System.Immediate.Defs
import all IsaWitness.Std.Forms.System.Sysl
import all IsaWitness.Std.Forms.System.Sysl.Defs
import all IsaWitness.Std.Forms.System.Sysp
import all IsaWitness.Std.Forms.System.Sysp.Defs
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDXP
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDXP.Defs
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXP
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXP.Defs

/-!
# A30: the land run scope from the executed word (census A30, decision 283)

`runScope_of_word`: if the inventory is canonical (`S3Hyp.invCanon`) and no word the run executes is an
IMPLEMENTATION DEFINED system word, a 128-bit LDXP / LDAXP overlap word or a DC GVA / GZVA word, then every executed
case program meets `LandScopeQ` at every call (`S3RunScope real @LandScopeQ inv s`).

The executed form `d` decodes `w` (`classify` / `classifyAbove` soundness), so `d.witness.spec.encode d.fields = w`;
canonicity makes `d.witness` the table witness; the Bool checker (`land_of_inventory`) settles all but eight forms,
and the per-form lemmas settle those from the word facts.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof.S3LandScope

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false
set_option maxRecDepth 100000

/-- The eight special forms, by name. -/
private theorem landSpecial_cases (f : Form) (h : landSpecial f = true) :
    f = .«ldaxp_aarch64_instrs_memory_exclusive_pair» ∨ f = .«ldxp_aarch64_instrs_memory_exclusive_pair» ∨
    f = .«mrs_aarch64_instrs_system_register_system» ∨ f = .«msr_reg_aarch64_instrs_system_register_system» ∨
    f = .«msr_imm_aarch64_instrs_system_register_cpsr» ∨ f = .«sys_aarch64_instrs_system_sysops» ∨
    f = .«sysl_aarch64_instrs_system_sysops» ∨ f = .«sysp_aarch64_instrs_system_sysops_128» := by
  revert h; cases f <;> intro h <;> first | exact absurd h Bool.false_ne_true | simp

/-- The word facts the per-form lemmas use. -/
private abbrev WordOK (w : BitVec 32) : Prop :=
  ImpDefSysWord w = false ∧ LdxpOverlap128Word w = false ∧ SysTagZeroWord w = false

private theorem land_special (real : Type) [SailReal real] (f : Form) (hs : landSpecial f = true) (W : FormWitness f)
    (hW : fullInventory f = some W) (c : Case W.spec.Fields) (hc : c ∈ W.spec.cases) (x : W.spec.Fields)
    (hw : WordOK (W.spec.encode x)) : (c.prog real x).CallArgs @LandScopeQ (fun _ => True) := by
  obtain ⟨hImp, hLd, hTag⟩ := hw
  rcases landSpecial_cases f hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- LDAXP
    obtain rfl : W = Forms.LoadStore.Exclusive.LDAXP.witness := (Option.some.inj (hW.symm.trans rfl))
    refine land_Ldaxp c hc real x ?_
    cases h : (x.sz == 1#1 && x.Rt == x.Rt2)
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have e : Forms.LoadStore.Exclusive.LDAXP.witness.spec.encode x =
          1#1 +++ 1#1 +++ 4351#15 +++ x.Rt +++ x.Rn +++ x.Rt := by
        show Forms.LoadStore.Exclusive.LDAXP.encode x = _
        unfold Forms.LoadStore.Exclusive.LDAXP.encode; rw [h.1, h.2]
      rw [e, ldxpOverlap128Word_pair _ (Or.inr rfl)] at hLd; cases hLd
  · -- LDXP
    obtain rfl : W = Forms.LoadStore.Exclusive.LDXP.witness := (Option.some.inj (hW.symm.trans rfl))
    refine land_Ldxp c hc real x ?_
    cases h : (x.sz == 1#1 && x.Rt == x.Rt2)
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have e : Forms.LoadStore.Exclusive.LDXP.witness.spec.encode x =
          1#1 +++ 1#1 +++ 4350#15 +++ x.Rt +++ x.Rn +++ x.Rt := by
        show Forms.LoadStore.Exclusive.LDXP.encode x = _
        unfold Forms.LoadStore.Exclusive.LDXP.encode; rw [h.1, h.2]
      rw [e, ldxpOverlap128Word_pair _ (Or.inl rfl)] at hLd; cases hLd
  · obtain rfl : W = Forms.System.Mrs.keyedWitness := (Option.some.inj (hW.symm.trans rfl))
    exact land_Mrs c hc real x
  · obtain rfl : W = Forms.System.Msr.keyedWitness := (Option.some.inj (hW.symm.trans rfl))
    exact land_Msr c hc real x
  · obtain rfl : W = Forms.System.MsrImmediate.fullWitness := (Option.some.inj (hW.symm.trans rfl))
    exact land_MsrImmediate c hc real x
  · -- SYS
    obtain rfl : W = Forms.System.Sys.fullWitness := (Option.some.inj (hW.symm.trans rfl))
    have e : Forms.System.Sys.fullWitness.spec.encode x =
        6817#13 +++ x.op1 +++ x.crn +++ x.crm +++ x.op2 +++ x.rt := rfl
    rw [e] at hImp hTag
    rw [impDefSysWord_sys _ (Or.inl rfl)] at hImp
    refine land_Sys c hc real x hImp ?_
    cases h : (x.op1 == 3#3 && x.crn == 7#4 && x.crm == 4#4 && (x.op2 == 3#3 || x.op2 == 4#3))
    · rfl
    · rw [sysTagZeroWord_sys _ _ _ _ _ h] at hTag; cases hTag
  · -- SYSL
    obtain rfl : W = Forms.System.Sysl.fullWitness := (Option.some.inj (hW.symm.trans rfl))
    have e : Forms.System.Sysl.fullWitness.spec.encode x =
        6821#13 +++ x.op1 +++ x.crn +++ x.crm +++ x.op2 +++ x.rt := rfl
    rw [e, impDefSysWord_sys _ (Or.inr (Or.inl rfl))] at hImp
    exact land_Sysl c hc real x hImp
  · -- SYSP
    obtain rfl : W = Forms.System.Sysp.fullWitness := (Option.some.inj (hW.symm.trans rfl))
    have e : Forms.System.Sysp.fullWitness.spec.encode x =
        6825#13 +++ x.op1 +++ x.crn +++ x.crm +++ x.op2 +++ x.rt := rfl
    rw [e, impDefSysWord_sys _ (Or.inr (Or.inr rfl))] at hImp
    exact land_Sysp c hc real x hImp

public section

/-- **A30 (`RunScopeOfWord` at L1)**: a canonical inventory and executed words outside the IMPLEMENTATION DEFINED
system space, the 128-bit LDXP / LDAXP overlap and DC GVA / GZVA give the land run scope. -/
theorem runScope_of_word (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State)
    (hcanon : ∀ f w, inv f = some w → fullInventory f = some w)
    (hword : ∀ sF sX drawn w, ReachExec s sF sX drawn w →
      ImpDefSysWord w = false ∧ LdxpOverlap128Word w = false ∧ SysTagZeroWord w = false) :
    S3RunScope real @LandScopeQ inv s := by
  intro sF sX sExec drawn w d cs hR hE
  have henc : d.witness.spec.encode d.fields = w := by
    rcases hE.2.2 with ⟨h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩
    · exact s7_classify_sound inv w d h
    · exact classifyAbove_sound inv _ w d h
  have hw := hword sF sX drawn w hR
  have hcs := hE.1
  clear hE
  obtain ⟨f, W, hInv, x⟩ := d
  have hW := hcanon f W hInv
  simp only at henc hcs ⊢
  subst henc
  rcases land_of_inventory f W hW with hs | hg
  · exact land_special real f hs W hW cs hcs x hw
  · exact hg cs hcs real x _

end

end IsaWitness.Std.Cycle.Proof
