/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleHandler

/-!
# `Release.TwoRun.CycleBody`: assembling the instruction body (C6 b3.1)

`body_spair`: the instruction body's shape (`__InstructionExecute` after `UserStep`, and
`userBody`): a prefix draws `drawn`, then under `sailTryCatch` with the handler at `drawn` the fetch
address, `__FetchInstr`, the mid step, `__DecodeExecute` and the retired-instruction PMU step, then
the end step. It pairs when each step pairs. The fetch pairing (`SFetchPair`, OPEN) relates equal
results satisfying `P` (e.g. the A64 encoding of a word a rule form covers), which the mid and
decode pairings may assume. Errors end at one label `E`; the handler starts from the body's error
label `Se`. Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- OPEN (named, D1678 b1): the fetch at a public `_PC` pairs, with results satisfying `P`. -/
@[expose] def SFetchPair (er : Event → Event) (S Se S' : SLab)
    (P : __InstrEnc × BitVec 32 → Prop) : Prop :=
  ∀ pc : BitVec 64, SPairM er S Se S' (fun a b => a = b ∧ P a)
    (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) (__FetchInstr pc)

variable {er : Event → Event} {real : Type} [SailReal real]

theorem body_spair {S S1 S1' S2 S3 S4 S5 S' Se E : SLab}
    {P : __InstrEnc × BitVec 32 → Prop}
    (pre : SailM (__InstrEnc × BitVec 32)) (fa : SailM (BitVec 64))
    (mid : __InstrEnc → BitVec 32 → SailM Unit)
    (hdl : __InstrEnc → BitVec 32 → exception → SailM Unit) (fin : SailM Unit)
    (hle : Se.Le E)
    (hpre : SPairM er S E S1 Eq pre pre)
    (hfa : SPairM er S1 Se S1' Eq fa fa)
    (hfetch : SFetchPair er S1' Se S2 P)
    (hmid : ∀ f, P f → SPairM er S2 Se S3 Eq (mid f.1 f.2) (mid f.1 f.2))
    (hdec : ∀ f, P f → SPairM er S3 Se S4 Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    (hret : SPairM er S4 Se S5 Eq (PMUEvent PMU_EVENT_INST_RETIRED)
      (PMUEvent PMU_EVENT_INST_RETIRED))
    (hh : ∀ (d : __InstrEnc × BitVec 32) (e : exception),
      SPairM er Se E S5 Eq (hdl d.1 d.2 e) (hdl d.1 d.2 e))
    (hend : SPairM er S5 E S' Eq fin fin) :
    SPairM er S E S' Eq
      (do
        let drawn ← pre
        sailTryCatch (do
            let pc ← fa
            let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
            mid fetched.1 fetched.2
            __DecodeExecute (real := real) fetched.1 fetched.2
            PMUEvent PMU_EVENT_INST_RETIRED)
          (hdl drawn.1 drawn.2)
        fin)
      (do
        let drawn ← pre
        sailTryCatch (do
            let pc ← fa
            let fetched ← (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))
            mid fetched.1 fetched.2
            __DecodeExecute (real := real) fetched.1 fetched.2
            PMUEvent PMU_EVENT_INST_RETIRED)
          (hdl drawn.1 drawn.2)
        fin) := by
  intro s s' hs
  refine SPairAt.bind (hpre s s' hs) (fun d d' t t' hd ht => ?_)
  subst hd
  refine SPairAt.bind (V := Eq) (SPairAt.tryCatch hle ?_ (fun e u u' hu => hh d e u u' hu))
    (fun _ _ u u' _ hu => hend u u' hu)
  refine SPairAt.bind (hfa t t' ht) (fun pc pc' u u' hp hu => ?_)
  subst hp
  refine SPairAt.bind (hfetch pc u u' hu) (fun f f' v v' hf hv => ?_)
  obtain ⟨rfl, hP⟩ := hf
  refine SPairAt.bind (hmid f hP v v' hv) (fun _ _ w w' _ hw => ?_)
  refine SPairAt.bind (hdec f hP w w' hw) (fun _ _ x x' _ hx => ?_)
  exact hret x x' hx

theorem stepInt_userPrefix : StepInt.userPrefix = userPrefix := rfl
theorem stepInt_userFetchAddr : StepInt.userFetchAddr = userFetchAddr := rfl
theorem stepInt_userMid : StepInt.userMid = userMid := rfl
theorem stepInt_execHandler : StepInt.execHandler = execHandler := rfl
theorem stepInt_userEnd : StepInt.userEnd = userEnd := rfl

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `__InstructionExecute ()` pairs from the step pairings (`UserStep`, `body_spair`). -/
theorem instructionExecute_spair {S S1 S1' S2 S3 S4 S5 S' Se E : SLab}
    {P : __InstrEnc × BitVec 32 → Prop} (hle : Se.Le E)
    (hpre : SPairM er S E S1 Eq userPrefix userPrefix)
    (hfa : SPairM er S1 Se S1' Eq userFetchAddr userFetchAddr)
    (hfetch : SFetchPair er S1' Se S2 P)
    (hmid : ∀ f, P f → SPairM er S2 Se S3 Eq (userMid f.1 f.2) (userMid f.1 f.2))
    (hdec : ∀ f, P f → SPairM er S3 Se S4 Eq (__DecodeExecute (real := real) f.1 f.2)
      (__DecodeExecute (real := real) f.1 f.2))
    (hret : SPairM er S4 Se S5 Eq (PMUEvent PMU_EVENT_INST_RETIRED)
      (PMUEvent PMU_EVENT_INST_RETIRED))
    (hh : ∀ (d : __InstrEnc × BitVec 32) (e : exception),
      SPairM er Se E S5 Eq (execHandler d.1 d.2 e) (execHandler d.1 d.2 e))
    (hend : SPairM er S5 E S' Eq userEnd userEnd) :
    SPairM er S E S' Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ()) := by
  rw [userStep real, stepInt_userPrefix, stepInt_userFetchAddr, stepInt_userMid,
    stepInt_execHandler, stepInt_userEnd]
  exact body_spair _ _ _ _ _ hle hpre hfa hfetch hmid hdec hret hh hend

end IsaWitness.Release.TwoRun
