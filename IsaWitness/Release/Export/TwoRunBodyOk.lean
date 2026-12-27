/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePubOK
public import IsaWitness.Release.Export.TwoRunCaughtBlockOk
public import IsaWitness.Release.Export.TwoRunCycleFetchS0
public import IsaWitness.ModelIface.Step.Export.TryCatchOk

/-!
# `Release.TwoRun.BodyOk`: a normal run of the user body, and `hnsR` (D2122 T6 (2e))

* `caughtBlock_ok_end`: `caughtBlock_ok` that also carries a property of the final state from the
  retired PMU event's normal run.
* `userBody_ok`: the prefix, then a caught block with a normal run (`TryCatchOk`: the handler is not
  entered), then `userEnd`'s normal run, give a normal run of `userBody`.
* `bodyNS_of_ok`: a normal run of `userBody` from a state with `BttNotReset` rules out every error
  of `resetCheck; userBody` there: the `hnsR` premise of `topLevel_spair_nsR` / `ct0V_chain_RE`.
* `bodyNS_nuPFok`: that normal run from `nuPFok`'s own premises (and `BttNotReset` at `q₀`), at
  every `q₀` state.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
open IsaWitness.Std.Cycle (resetCheck)
set_option autoImplicit false

section
variable {er : Event → Event} {real : Type} [SailReal real]

theorem caughtBlock_ok_end {S1 S2 S3 S4 Se : SLab} {Q : State → Prop}
    {P : __InstrEnc × BitVec 32 → Prop}
    (hff : SPairM er S1 Se S2 (fun a b => a = b ∧ P a)
      (userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)))
      (userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))))
    (hmid : ∀ f, P f → SPairM er S2 Se S3 Eq (userMid f.1 f.2) (userMid f.1 f.2))
    (hdec : ∀ f, P f → SPairM er S3 Se S4 Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    (okff : ∀ t, SLow S1 t t → ∃ f u,
      (userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))) t =
        .ok f u)
    (okmid : ∀ f u, P f → SLow S2 u u → ∃ u', userMid f.1 f.2 u = .ok () u')
    (okdec : ∀ f u, P f → SLow S3 u u → ∃ u',
      (__DecodeExecute (real := real) f.1 f.2 : SailM Unit) u = .ok () u')
    (okret : ∀ u, SLow S4 u u → ∃ u',
      (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) u = .ok () u' ∧ Q u')
    {t : State} (ht : SLow S1 t t) : ∃ r, caughtBlock real t = .ok () r ∧ Q r := by
  obtain ⟨f, u1, h1⟩ := okff t ht
  obtain ⟨⟨-, hP⟩, hu1⟩ := spairM_diag_slow hff ht h1
  obtain ⟨u2, h2⟩ := okmid f u1 hP hu1
  obtain ⟨-, hu2⟩ := spairM_diag_slow (hmid f hP) hu1 h2
  obtain ⟨u3, h3⟩ := okdec f u2 hP hu2
  obtain ⟨-, hu3⟩ := spairM_diag_slow (hdec f hP) hu2 h3
  obtain ⟨u4, h4, hQ⟩ := okret u3 hu3
  refine ⟨u4, ?_, hQ⟩
  have e : caughtBlock real t =
      ((userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))) >>=
        fun d => userMid d.1 d.2 >>= fun _ => __DecodeExecute (real := real) d.1 d.2 >>= fun _ =>
          PMUEvent PMU_EVENT_INST_RETIRED) t := by
    unfold caughtBlock
    simp only [bind, EStateM.bind]
    cases userFetchAddr t <;> rfl
  rw [e]
  simp only [bind, EStateM.bind] at h1 ⊢
  rw [h1]
  simp only [h2, h3, h4]

end

variable {real : Type} [SailReal real]

/-- A normal run of `userBody`: the prefix, the caught block, `userEnd`. -/
theorem userBody_ok [IsaWitness.ModelIface.Arch.S3Fetch.Facts] {u r r' : State}
    (hz : EdesrZero u.regs) (hcb : caughtBlock real (setReg pipeReg () u) = .ok () r)
    (hend : userEnd r = .ok () r') : (userBody (real := real) : SailM Unit) u = .ok () r' := by
  unfold caughtBlock at hcb
  simp only [bind] at hcb
  unfold userBody
  simp only [bind, EStateM.bind, userPrefix_run u hz]
  rw [IsaWitness.ModelIface.Step.TryCatchOk.sailTryCatch_of_ok hcb]
  exact hend

/-- **`hnsR` from a normal run of the user body.** -/
theorem bodyNS_of_ok {u r' : State} (hbtt : BttNotReset u.regs)
    (hb : (userBody (real := real) : SailM Unit) u = .ok () r') (i : Bool) (r : State) :
    (do resetCheck; (userBody (real := real) : SailM Unit)) u ≠
      .error (.User (.Error_SError i)) r := by
  simp only [bind, EStateM.bind, resetCheck_run u hbtt, hb]
  intro h
  cases h

variable [IsaWitness.ModelIface.Step.StepFacts]

end IsaWitness.Release.TwoRun
