/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecLdpR
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleDecAluShiftR
import IsaWitness.ModelIface.Core.Export.LawfulReal
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.AluWord
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
attribute [local instance] SveV1.stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000

export _root_.IsaWitness.Release.TwoRun (decodeExecute_spair_of_sruleE_R)

theorem decodeEInput : ∃ (_er : Event → Event) (real : Type), Exists fun [SailReal real] =>
    Step.StepFacts ∧ ∃ (L : Lab) (I R : State → Prop) (S' : SLab)
    (Err : State → State → Prop) (form : Form) (Fields : Type)
    (encode : Fields → BitVec 32) (x : Fields), Loc.field ._PC ∈ L.pub ∧
    (∀ s, I s → R s → UserReady form s) ∧
    (∀ s, I s → haltedAt s.regs = false) ∧
    (∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s = .error e t → False) ∧
    (∀ (pc : Int) (s s' : State), UserReady form s → UserReady form s' →
      SLow ⟨L, I⟩ s s' → SPairAtE _er Err S' (fun _ _ => True)
        (__DecodeA64 (real := real) pc (encode x) : SailM Unit)
        (__DecodeA64 (real := real) pc (encode x)) s s') := by
  obtain ⟨er, R, inst, step, L, I, pre, post, form, F, enc, x, pc, ready, halt,
    noerr, pair⟩ := decodeInput
  refine ⟨er, R, inst, step, L, I, pre, post, SLow ⟨L, I⟩, form, F, enc, x, pc, ready,
    halt, noerr, ?_⟩
  intro addr s t hs ht low
  have h := pair addr s t hs ht low
  unfold SPairAt at h
  unfold SPairAtE
  cases a : (__DecodeA64 (real := R) addr (enc x) : SailM Unit) s <;>
    cases b : (__DecodeA64 (real := R) addr (enc x) : SailM Unit) t <;>
    rw [a, b] at h <;> exact h

end IsaWitness.Release.Export.InstructionFacts.TwoRun
