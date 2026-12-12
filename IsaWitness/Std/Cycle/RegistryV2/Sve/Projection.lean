/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.ProjStep
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Kit.EodCases.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Cycle.RegistryV2.Sve.WhileloProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.CntbProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.DupProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.PtrueProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBrProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBiProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBrProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBiProgram

namespace IsaWitness.Std.RegistryV2.Sve
open Sail ArmFull ArmFull.Functions UserView UserView.LocAlg BtiStep
set_option autoImplicit false
set_option maxRecDepth 14000

private theorem shape {p : Pattern model} (hp : p ∈ patterns) :
    ∃ e : Entry p.key, lookup inventory p.key = some e ∧ e.descriptor = p.descriptor ∧
      e.program.lawful = false ∧ ∃ D : Bool → e.program.Fields → Prog,
        e.program.cases = EodCases.cases D e.descriptor.seeIndex [] := by
  simp only [patterns, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,lookup_whilelo (base := fun _ => none) (R := Empty) bundle,rfl,rfl,Forms.Sve.Whilelo.body,rfl⟩
  · exact ⟨_,lookup_cntb (base := fun _ => none) (R := Empty) bundle,rfl,rfl,Forms.Sve.Cntb.body,rfl⟩
  · exact ⟨_,lookup_dup (base := fun _ => none) (R := Empty) bundle,rfl,rfl,Forms.Sve.Dup.body,rfl⟩
  · exact ⟨_,lookup_ptrue (base := fun _ => none) (R := Empty) bundle,rfl,rfl,Forms.Sve.Ptrue.body,rfl⟩
  · exact ⟨_,lookup_ld1bBr (base := fun _ => none) (R := Empty) bundle,rfl,rfl,Forms.Sve.Ld1bBr.body,rfl⟩
  · exact ⟨_,lookup_ld1bBi (base := fun _ => none) (R := Empty) bundle,rfl,rfl,Forms.Sve.Ld1bBi.body,rfl⟩
  · exact ⟨_,lookup_st1bBr (base := fun _ => none) (R := Empty) bundle,rfl,rfl,Forms.Sve.St1bBr.body,rfl⟩
  · exact ⟨_,lookup_st1bBi (base := fun _ => none) (R := Empty) bundle,rfl,rfl,Forms.Sve.St1bBi.body,rfl⟩

/-- Two ready states with the same BTI setting follow a common case. For
Sail's handler, agreement therefore transfers across the actual decoder,
including failing runs. The selected entry determines the view obligations. -/
public theorem decode_projection (q : Query) :
    ∃ k, (decoder Empty).select q = some k ∧ ∃ e, lookup inventory k = some e ∧
      ∀ {V : List Loc} (I : Interp V e.program.calls),
      @I.H = (fun {_} c => c.run) →
      (∀ l ∈ e.program.reads, l ∈ V) → OverlapOK V e.program.writes →
      ∀ (s t : State), Ready e.descriptor s → Ready e.descriptor t →
      featureAt s.regs .FEAT_BTI = featureAt t.regs .FEAT_BTI →
      Agree V s.regs t.regs → I.M s t →
      ∀ (real : Type) [SailReal real] (pc pc' : Int),
        ResRel V I.M ((__DecodeA64 (real := real) pc q.word : SailM Unit) s)
          ((__DecodeA64 (real := real) pc' q.word : SailM Unit) t) := by
  obtain ⟨p,hp,ha⟩ := q.admitted
  obtain ⟨e,hit,hd,law,D,casesEq⟩ := shape hp
  refine ⟨p.key,pattern_first masks_separated hp ha,e,hit,?_⟩
  intro V I hI reads hov s t rs rt bti agree related real _ pc pc'
  have facts := inventory_facts _ _ hit
  have fx : Effects e.program := facts.footprint
  have step : Step e.program := facts.outcomes
  unfold Step at step
  simp only [law, Bool.false_eq_true, ite_false] at step
  obtain ⟨other,hit',_,empty⟩ := pattern_entry (base := fun _ => none) (R := Empty) bundle hp
  rw [← Option.some.inj (hit.symm.trans hit')] at empty
  have reg : Region e.program := facts.region
  obtain ⟨x,hx⟩ := reg.onto q.word (by rw [hd]; exact ha.2) (by rw [empty]; simp)
  let b := featureAt s.regs .FEAT_BTI
  let c := EodCases.caseB D e.descriptor.seeIndex [] b
  have hc : c ∈ e.program.cases := by
    rw [casesEq]; unfold c; cases b <;> simp [EodCases.cases]
  have ctx (u : State) (h : featureAt u.regs .FEAT_BTI = b) : c.ctx.Holds u.regs := by
    intro a ma
    simp only [c,EodCases.caseB,List.mem_singleton] at ma
    subst a
    simp [Atom.holds,h]
  have proj := projStep I reads hov _ (fx.reads c hc real x) (fx.writes c hc real x)
    (fx.calls c hc real x) s t agree related
  rw [← hx,step c hc real x pc s rs (ctx s rfl),step c hc real x pc' t rt (ctx t bti.symm),
    UserView.Prog.run_eq_runWith,UserView.Prog.run_eq_runWith]
  rw [hI] at proj
  exact proj

end IsaWitness.Std.RegistryV2.Sve
