/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.NoDataV3
import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.FormsStepSveCntd
public import IsaWitness.ModelIface.Step.Export.UserCycleEvents
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.Base.Tools.HostRegime

public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Forms.Impl.Forms.Sve.Cntd
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
namespace IsaWitness.Release.Export.Cntd
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

private def Result (x : Fields) (p : Prog) : Prop :=
  ∀ s t, p.run s = .ok () t → t.events = s.events ∧
    t.regs = Impl.Forms.AddSubShift.writeX64 x.rd
      (SveCount.countValue x.imm4 x.pattern s.regs) s.regs

variable {x : Fields}

private theorem closed : ControlClosed (Result x) := by
  constructor
  · intro c yes no hy hn s t h
    rw [run_test] at h
    split at h
    · exact hy s t h
    · exact hn s t h
  · intro site p hp s t h
    rw [run_bump] at h
    exact hp (bumpState site s) t h

private theorem fail : Result x undef := by
  intro s t h
  rw [undef, run_raise] at h
  cases h

private theorem sveEnter (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    Result x (Impl.SveAccess.enterTrap kind code target) := by
  intro s t h
  obtain ⟨e, u, eq⟩ :=
    IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck.ae_enterTrap_u kind code target s
  cases eq.symm.trans h

private theorem fpTrap (target : BitVec 2) : Result x (Impl.SimdAccess.fpTrap target) := by
  intro s t h
  obtain ⟨e, u, eq⟩ := IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck.ae_fpTrap_u target s
  have run := IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts.fpTrap_result target s
  cases (run.trans eq).symm.trans h

private theorem route (kind : Exception) (code : BitVec 25) (el : BitVec 2) :
    Result x (Impl.SveAccess.routeTrap kind code el) := by
  unfold Impl.SveAccess.routeTrap
  split
  · apply askEL2 closed
    intro enabled
    split
    · exact closed.test (sveEnter _ _ _) (sveEnter _ _ _)
    · exact sveEnter _ _ _
  · exact sveEnter _ _ _

private theorem vectorTrap (stream : Bool) (el : BitVec 2) :
    Result x (Impl.SveAccess.vectorTrap stream el) := by
  cases stream <;> exact route _ _ _

private theorem vectorEL3 (stream : Bool) {p : Prog} (h : Result x p) :
    Result x (Impl.SveAccess.checkVectorEL3 stream p) := by
  cases stream
  · exact closed.test (closed.test fail (vectorTrap false EL3)) (checkEL3 closed h fpTrap fail)
  · exact closed.test (vectorTrap true EL3) (closed.test (fpTrap _) h)

private theorem vectorEL2 (stream : Bool) {p : Prog} (h : Result x p) :
    Result x (Impl.SveAccess.checkVectorEL2 stream p) := by
  have rest := vectorEL3 stream h
  apply askEL2 closed
  intro enabled
  cases enabled
  · exact rest
  · exact closed.test (vectorTrap stream _)
      (closed.test (closed.test (fpTrap _) rest) (closed.test (fpTrap _) rest))

private theorem mode (stream : Bool) {p : Prog} (h : Result x p) :
    Result x (Impl.SveAccess.checkVectorMode stream p) := by
  have rest := vectorEL2 stream h
  apply closed.bump
  apply askHost closed
  intro host
  cases host
  · exact closed.test (vectorTrap stream _) (closed.test (fpTrap _) rest)
  · exact rest

private theorem checkSVE {p : Prog} (h : Result x p) : Result x (Impl.SveAccess.checkSVE p) :=
  closed.test (mode true h)
    (closed.test (mode true (route .Exception_SMEAccessTrap 2#25 EL1)) (mode false h))

private theorem finish : Result x (SveCount.finish x.imm4 x.pattern x.rd) := by
  have last : Result x (Impl.GprResult.prog [1743] x.rd
      (SveCount.countValue x.imm4 x.pattern)) := by
    intro s t ok
    have run := IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts.run
      [1743] x.rd
      (SveCount.countValue x.imm4 x.pattern) s
    cases run.symm.trans ok
    exact ⟨rfl, rfl⟩
  unfold SveCount.finish
  exact closed.test (SimdControlFacts.lengthSetup closed true last)
    (SimdControlFacts.lengthSetup closed false last)

private theorem eod (b : Bool) {p : Prog} (h : Result x p) : Result x (Impl.EodCases.eodW b p) := by
  cases b
  · exact h
  · apply closed.test _ h
    intro s t ran
    obtain ⟨e, u, err⟩ :=
      (IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts.ae_bte (pcBits s)).err s
    have bad : (Call.exc (.branchTargetException (pcBits s))).run s = .error e u := err
    change (IsaWitness.Std.EodCases.bteCall p).run s = _ at ran
    unfold IsaWitness.Std.EodCases.bteCall at ran
    rw [run_call, bad] at ran
    cases ran

private theorem bodyOk (b : Bool) : Result x (body b x) :=
  closed.test (eod b (checkSVE finish)) (eod b fail)

open IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A

theorem cntd_ok {real : Type} [SailReal real] {cs : Case Fields} (hc : cs ∈ data.cases)
    {x : Fields} {s t : State} (h : (cs.prog real x).run s = .ok () t) :
    t.events = s.events ∧ t.regs = Impl.Forms.AddSubShift.writeX64 x.rd
      (SveCount.countValue x.imm4 x.pattern s.regs) (Register.SEE.set form.seeIndex s.regs) := by
  change cs ∈ Impl.EodCases.cases body form.seeIndex [] at hc
  let u : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  rcases List.mem_cons.1 hc with rfl | later
  · exact bodyOk (x := x) false u t h
  · obtain rfl := List.mem_singleton.mp later
    exact bodyOk (x := x) true u t h

theorem cntd_noDataV3 {real : Type} [SailReal real] {cs : Case Fields}
    (hc : cs ∈ data.cases) {x : Fields} {s t : State} (h : (cs.prog real x).run s = .ok () t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.NoDataV3.noDataV3_of_events_eq (cntd_ok hc h).1

/-- Even replacing every vector and predicate bit leaves the GPR result of
a successful CNTD unchanged. The vector and predicate banks are preserved. -/
theorem cntd_vector_independent {real : Type} [SailReal real] {cs : Case Fields}
    (hc : cs ∈ data.cases) {x : Fields} {s t u : State} (other : Regs)
    (h : (cs.prog real x).run s = .ok () t)
    (k : (cs.prog real x).run {s with regs := {s.regs with _Z := other._Z, _P := other._P}} =
      .ok () u) :
    t.regs.gpr = u.regs.gpr ∧ t.regs._Z = s.regs._Z ∧ t.regs._P = s.regs._P ∧
      u.regs._Z = other._Z ∧ u.regs._P = other._P := by
  rw [(cntd_ok hc h).2, (cntd_ok hc k).2]
  unfold Impl.Forms.AddSubShift.writeX64
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem decode {real : Type} [SailReal real] (x : Fields) (pc : Int) (s : State)
    (ready : UserReady form s) :
    (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s =
      ((Impl.EodCases.caseB body form.seeIndex []
        (featureAt s.regs .FEAT_BTI)).prog real x).run s :=
  IsaWitness.ModelIface.Decode.FormsStep.SveCntd.step_cntd x.imm4 x.pattern x.rd pc s _ ready rfl
    (IsaWitness.Forms.Export.encode_mask form data rfl x)

/-- A37. Actual CNTD has no data events and changes only SEE and the scalar result.
Replacing both vector banks preserves that result for any pair of successful runs. -/
theorem successful {real : Type} [SailReal real] {x : Fields} {s t : State} {pc : Int}
    (ready : UserReady form s)
    (ok : (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s = .ok () t) :
    (EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = []) ∧
    t.events = s.events ∧ t.regs = Impl.Forms.AddSubShift.writeX64 x.rd
      (SveCount.countValue x.imm4 x.pattern s.regs) (Register.SEE.set form.seeIndex s.regs) ∧
    t.regs._Z = s.regs._Z ∧ t.regs._P = s.regs._P ∧
    ∀ (other : Regs) (u : State),
      (__DecodeA64 (real := real) pc (encode x) : SailM Unit)
        {s with regs := {s.regs with _Z := other._Z, _P := other._P}} = .ok () u →
      t.regs.gpr = u.regs.gpr ∧ u.regs._Z = other._Z ∧ u.regs._P = other._P := by
  have member (b : Bool) : Impl.EodCases.caseB body form.seeIndex [] b ∈ data.cases := by
    cases b
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  rw [decode x pc s ready] at ok
  obtain ⟨events, regs⟩ := cntd_ok (member _) ok
  have banks : t.regs._Z = s.regs._Z ∧ t.regs._P = s.regs._P := by
    rw [regs]
    unfold Impl.Forms.AddSubShift.writeX64
    split <;> exact ⟨rfl, rfl⟩
  refine ⟨cntd_noDataV3 (member _) ok, events, regs, banks.1, banks.2, ?_⟩
  intro other u run
  let y := {s with regs := {s.regs with _Z := other._Z, _P := other._P}}
  have c := ready.census
  have e := c.encoding
  have hy : UserReady form y :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.seeLt, ready.seeGe,
      ready.noAArch32Above, ready.implementationParameters, ready.securityEncoding,
      ⟨c.debugResources, c.pmuCounters, c.paMax, c.zeroBlock, c.brbeRecords, c.rmeDependencies,
        ⟨e.res0Walk, (e.mairEncodings.congr rfl rfl rfl rfl rfl rfl), e.gptConfig, e.realmEL2⟩⟩⟩
  rw [decode x pc y hy] at run
  obtain ⟨g, _, _, z, p⟩ := cntd_vector_independent (member _) other ok run
  exact ⟨g, z, p⟩

end IsaWitness.Release.Export.Cntd
