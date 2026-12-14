/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.ProjStep
public import IsaWitness.Forms.Interface.SveV1.P

public section
namespace IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions UserView UserView.LocAlg
set_option autoImplicit false
set_option maxRecDepth 14000
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Projection through actual decoder runs, including failures. The BTI feature
selects the same case in both states, independently of the program counters. -/
theorem decodeProjection {k : DeltaKey} {p : Program k} (facts : ProgramFacts p)
    (frames : p.Every (·.FramesOK))
    (shape : ∀ c ∈ p.cases, ∃ b, c.ctx = [.feature .FEAT_BTI b])
    {w : BitVec 32} (hit : w &&& k.desc.mask = k.desc.value)
    {V : List Loc} (I : Interp V p.calls) (handler : @I.H = (fun {_} c => c.run))
    (reads : ∀ l ∈ p.reads, l ∈ V) (hov : OverlapOK V p.writes)
    (s t : State) (rs : Ready k s) (rt : Ready k t)
    (bti : featureAt s.regs .FEAT_BTI = featureAt t.regs .FEAT_BTI)
    (agree : Agree V s.regs t.regs) (related : I.M s t)
    (real : Type) [SailReal real] (pc pc' : Int) :
    ResRel V I.M ((__DecodeA64 (real := real) pc w : SailM Unit) s)
      ((__DecodeA64 (real := real) pc' w : SailM Unit) t) := by
  obtain ⟨x, rfl⟩ := facts.onto w hit
  obtain ⟨c, hc, ctx⟩ := facts.covers s rs
  have ctx' : c.ctx.Holds t.regs := by
    obtain ⟨b, hb⟩ := shape c hc
    rw [hb] at ctx ⊢
    intro a ha
    rw [List.mem_singleton.mp ha]
    simpa [Atom.holds, bti] using ctx (.feature .FEAT_BTI b) (List.Mem.head _)
  have proj := projStep I reads hov _ (facts.reads c hc real x) (facts.writes c hc real x)
    (facts.calls c hc real x) (frames c hc real x) s t agree related
  rw [facts.step c hc real x pc s rs ctx, facts.step c hc real x pc' t rt ctx',
    UserView.Prog.run_eq_runWith, UserView.Prog.run_eq_runWith]
  rw [handler] at proj
  exact proj

end IsaWitness.Std.SveV1
