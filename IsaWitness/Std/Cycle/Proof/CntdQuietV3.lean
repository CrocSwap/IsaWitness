/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.CntdExecute
public import IsaWitness.Std.Cycle.Proof.FetchNoDataV3
import all IsaWitness.Std.Forms.Sve.CntdExecute
import all IsaWitness.Std.Forms.Sve.Cntd
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.AlwaysErr
import all IsaWitness.Std.Kit.GprResult
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Forms.Sve.Cntd
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.SveCount
open IsaWitness.Std.SimdLength IsaWitness.Std.SimdControlFacts
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

private def CountOk (x : Fields) (p : Prog) : Prop :=
  ∀ s t, p.run s = .ok () t → t.events = s.events ∧
    t.regs = Forms.AddSubShift.writeX64 x.rd (countValue x.imm4 x.pattern s.regs) s.regs

private theorem countClosed (x : Fields) : ControlClosed (CountOk x) := by
  constructor
  · intro check yes no hy hn s t h
    rw [Prog.run_test] at h
    split at h
    · exact hy s t h
    · exact hn s t h
  · intro site p hp s t h
    rw [Prog.run_bump] at h
    exact hp (bumpState site s) t h

private theorem bumpsEv (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).events = s.events := by
  unfold BtiStep.bumpsState
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem countFinish (x : Fields) : CountOk x (finish x.imm4 x.pattern x.rd) := by
  intro s t h
  obtain ⟨u, hu, regs⟩ := finish_returns x.imm4 x.pattern x.rd s
  obtain rfl := (EStateM.Result.ok.inj (hu.symm.trans h)).2
  refine ⟨?_, regs⟩
  unfold finish testRegs at hu
  rw [Prog.run_test] at hu
  split at hu <;> rw [lengthSetup_run, GprResult.run] at hu <;> cases hu <;>
    exact (bumpsEv _ _).trans (bumpsEv _ _)

private theorem countAccess (x : Fields) : CountOk x (checkSVE (finish x.imm4 x.pattern x.rd)) := by
  apply checkSVE_closed (countClosed x)
  · intro kind code target s t h
    obtain ⟨_, _, err⟩ := (ae_enterTrap kind code target).err s
    rw [err] at h
    cases h
  · intro el s t h
    rw [fpTrap_result] at h
    obtain ⟨_, _, err⟩ := (ae_fpTrap el).err s
    rw [err] at h
    cases h
  · intro s t h
    rw [Prog.run_raise] at h
    cases h
  · exact countFinish x

private theorem countEod (x : Fields) (bti : Bool) {p : Prog} (h : CountOk x p) :
    CountOk x (EodCases.eodW bti p) := by
  cases bti
  · exact h
  · apply (countClosed x).test _ h
    intro s t ran
    obtain ⟨_, _, err⟩ := (ae_bte (pcBits s)).err s
    simp only [EodCases.bteCall, Prog.run_call, Call.run, Exc.run, err] at ran
    cases ran

private theorem countBody (x : Fields) (bti : Bool) : CountOk x (body bti x) := by
  apply (countClosed x).test (countEod x bti (countAccess x)) (countEod x bti ?_)
  intro s t h
  rw [undef, Prog.run_raise] at h
  cases h

public theorem cntd_ok {real : Type} [SailReal real] {cs : Case Fields} (hc : cs ∈ spec.cases)
    {x : Fields} {s t : State} (h : (cs.prog real x).run s = .ok () t) :
    t.events = s.events ∧ t.regs = Forms.AddSubShift.writeX64 x.rd
      (countValue x.imm4 x.pattern s.regs) (Register.SEE.set form.seeIndex s.regs) := by
  change cs ∈ EodCases.cases body form.seeIndex [] at hc
  let u : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  rcases List.mem_cons.1 hc with rfl | later
  · exact countBody x false u t h
  · obtain rfl := List.mem_singleton.mp later
    exact countBody x true u t h

public theorem cntd_noDataV3 {real : Type} [SailReal real] {cs : Case Fields}
    (hc : cs ∈ spec.cases) {x : Fields} {s t : State} (h : (cs.prog real x).run s = .ok () t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  noDataV3_of_events_eq (cntd_ok hc h).1

/-- Even replacing every vector and predicate bit leaves the GPR result of
a successful CNTD unchanged. The vector and predicate banks are preserved. -/
public theorem cntd_vector_independent {real : Type} [SailReal real] {cs : Case Fields}
    (hc : cs ∈ spec.cases) {x : Fields} {s t u : State} (other : Regs)
    (h : (cs.prog real x).run s = .ok () t)
    (k : (cs.prog real x).run {s with regs := {s.regs with _Z := other._Z, _P := other._P}} = .ok () u) :
    t.regs.gpr = u.regs.gpr ∧ t.regs._Z = s.regs._Z ∧ t.regs._P = s.regs._P ∧
      u.regs._Z = other._Z ∧ u.regs._P = other._P := by
  rw [(cntd_ok hc h).2, (cntd_ok hc k).2]
  unfold Forms.AddSubShift.writeX64
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

public theorem cntd_execute_noDataV3 {x : Fields} {s t : State}
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : ∀ next : Prog, (CheckSVEEnabled () >>= fun _ => next.run) s = (checkSVE next).run s)
    (h : execBody x s = .ok () t) :
    (EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = []) ∧
    t.regs = Forms.AddSubShift.writeX64 x.rd (countValue x.imm4 x.pattern s.regs) s.regs := by
  rw [exec_eq_of_access x s cfg access] at h
  obtain ⟨ev, regs⟩ := countAccess x s t h
  exact ⟨noDataV3_of_events_eq ev, regs⟩

end IsaWitness.Std.Cycle.Proof
