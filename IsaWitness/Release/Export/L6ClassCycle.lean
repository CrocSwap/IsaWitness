/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6OtherActual
public import IsaWitness.Release.Export.L6StaticCycle
public import IsaWitness.Release.Export.L6ActualHostPC
public import IsaWitness.Cycle.Export.L6SimdStructL5A
public import IsaWitness.Cycle.Export.L6SimdStructL5CP4
import IsaWitness.Release.Export.L6WordScope357
import IsaWitness.ModelIface.Step.Export.L6Svc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Step.Export.L6Bti
import IsaWitness.ModelIface.Step.Export.L6SyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.L6Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.L6.L5A
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

omit [SailReal.Laws real] in
theorem scope357 (start : L1CycleStartPremises357S fullInventory inv s c acc) :
    S3RunScope real @LandScopeQ357S inv s := by
  have H := l1CycleStart357S_toS3HypFullG start
  apply IsaWitness.Release.L6.L3A.Scope357.runScope_of_word357S real inv s H.invCanon
  rintro f x dr w ⟨b, reach, fetch, mid⟩
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  obtain ⟨alts, _⟩ := facts.s3_partFetch inv s c acc H b dr reach
  rcases alts with ⟨alt, mem, pa, a, g, p, f', _, ok, eq, _⟩ | ⟨_, _, _, eq, _⟩
  · rw [eq] at fetch
    cases fetch
    exact start.word.word357 alt mem pa a g p ok
  · rw [eq] at fetch
    contradiction

/-- The census at row 356 supplies the local outcome of the executed case, before SyncEnd. -/
def CaseExit (s : State) (w : BitVec 32) (f : Form) (p : Prog) (x r : State) : Prop :=
  ∀ u, (∀ e, p.run r = .error (.User e) u →
      (IsUNDEFINED e || IsUNPREDICTABLE e) = true → ExecW x u → projRegs u = projRegs r) ∧
    (p.run r = .error (.User (.Error_ExceptionTaken ())) u →
      u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧
      (projRegs u = projRegs r ∨
       (Boundary.cycleSvcWord s ≠ none ∧ ((Boundary.entryEsr u).toNat >>> 26) % 64 = 21 ∧
        {projRegs u with pc := (projRegs u).pc - 4#64} = projRegs r) ∨
       (Boundary.cycleSvcWord s = none ∧ fpTrapExit u ∧ ProjRegsFP (projRegs r) (projRegs u)) ∨
       (Boundary.cycleSvcWord s = none ∧ f ∈ formsStructureLoads ∧
        ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24 ∧ LaneFault (structureTargets w)
          (projRegs r) u)))

def CaseCensus (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State) : Prop :=
  ∀ f x dr w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s f x dr w → ExecForm real inv w x r d cs →
    (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) →
    CaseExit s w d.form (cs.prog real d.fields) x r

theorem classCycle (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) (casesAt : CaseCensus real inv s) :
    (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t := by
  have scope : S3RunScope real @LandScopeQ357S inv s := scope357 start
  have ctl := IsaWitness.Export.C2.cfgAtControlLocal
  have fetch := IsaWitness.Export.S4.s4_fetchInstr
  refine ⟨?_, L6Host.entryHostPC_actual ctl fetch start cfg scope hc⟩
  have exactEnd (eq : projRegs t = projRegs s) : EntryOffsetFP s t ∨ StructureEntry real inv s t :=
    .inl (.inl ⟨0, .inl rfl, by simp [eq], by intro h; contradiction⟩)
  rcases cycleCases ctl fetch start cfg wr scope hc nz with eq |
    ⟨f, x, dr, w, r, d, cs, u, reach, form, args, pre, err⟩
  · exact exactEnd eq
  have localExit := casesAt f x dr w r d cs reach form args u
  rcases err with ⟨e, run, kind, hw, eq⟩ | ⟨run, hel, finish⟩
  · exact exactEnd (eq.trans ((localExit.1 e run kind hw).trans pre))
  obtain ⟨ready, outcome⟩ := localExit.2 run hel
  obtain ⟨post, _, _, esr⟩ := entryEnd_regs finish ready hel
  rcases outcome with eq | ⟨svc, ec, eq⟩ | ⟨other, trap, flags⟩ | ⟨other, mem, ec, lane⟩
  · exact exactEnd (post.trans (eq.trans pre))
  · exact .inl (.inl ⟨4, .inr rfl, by rw [post]; exact eq.trans pre,
      fun _ => ⟨by rw [esr, ec], svc⟩⟩)
  · exact .inl (.inr ⟨other, by unfold fpTrapExit; rw [esr]; exact trap,
      by rw [post, ← pre]; exact flags⟩)
  · exact .inr ⟨other, by rw [esr, ec], f, x, dr, w, r, u, d, cs, reach, form, mem,
      run, hel, finish, post, by rw [← pre]; exact lane⟩

theorem checkedPrewrite (start : L1CycleStartPremises357S fullInventory inv s c acc)
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32} {d : DecodedForm inv}
    {cs : Case d.witness.spec.Fields} (reach : ReachExec s f x dr w)
    (form : ExecForm real inv w x r d cs) (mem : d.form ∈ staticForms) :
    L5C.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have args := scope357 (real := real) start f x r dr w d cs reach form
  exact exit_of_faultCase H directEntry reach form args (.inr
    (staticChecked.faultCase H reach form mem (L6Primitive.simpleCalls _ _)))

theorem classCycle_remaining (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (rest : ∀ f x dr w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s f x dr w → ExecForm real inv w x r d cs →
      (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) →
      d.form ∉ staticForms → CaseExit s w d.form (cs.prog real d.fields) x r) :
    (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t := by
  apply classCycle start cfg wr hc nz
  intro f x dr w r d cs reach form args
  by_cases h : d.form ∈ staticForms
  · intro u
    have ex := checkedPrewrite start reach form h u
    refine ⟨ex.1, fun run hel => ?_⟩
    obtain ⟨ready, eq⟩ := ex.2 run hel
    exact ⟨ready, .inl eq⟩
  exact rest f x dr w r d cs reach form args h

end IsaWitness.Release.Export.L6Faults
