/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME

public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem
    IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.Forms.LoadStore.LdpswOffset

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

private theorem setPairGeneric_checked (dsz : Nat) (signed rtU : Bool) (Rt Rt2 : BitVec 5)
    (d1 d2 : BitVec dsz) (s : State) :
    Checked ((setPair dsz signed rtU Rt Rt2 d1 d2 speTail).run s) := by
  have sample (t : State) : Checked (speTail.run t) := by
    simp only [speTail, Prog.run_test]
    split <;> simp only [Prog.run_setRegs, Prog.run_done] <;> trivial
  cases rtU
  · simp only [setPair, Bool.false_eq_true, ite_false, setX, Prog.run_setRegs]
    apply sample
  · simp only [setPair, ite_true, Prog.run_choose]
    let choice := Undef.bits (Sail.Int.toNatChecked (dsz : Int))
    obtain ⟨v, draw⟩ := undef_pure choice (by trivial) (nextLabel 6 s) (bumpState 6 s)
    obtain ⟨w, draw2⟩ :=
      undef_pure choice (by trivial) (nextLabel 6 (bumpState 6 s)) (bumpState 6 (bumpState 6 s))
    change choice.run (nextLabel 6 s) (bumpState 6 s) = _ at draw
    rw [show (Undef.bits (Sail.Int.toNatChecked (dsz : Int))) = choice from rfl, draw]
    dsimp only
    rw [draw2]
    simp only [setX, Prog.run_setRegs]
    apply sample

/-- LDPSW reads two separate words even on FEAT_LSE2 systems. -/
def SignedPairReadReady (va : BitVec 64) (acc : AccessDescriptor) (s : State) : Prop :=
  let left := Mem_read (BitVec.addInt va 0) 4 acc
  let right := Mem_read (BitVec.addInt va 4) 4 acc
  ((∃ v t, left s = .ok v t) ∨ ∃ t, left s = .error (.User (.Error_ExceptionTaken ())) t) ∧
    (∀ v t, left s = .ok v t →
      (∃ w u, right t = .ok w u) ∨ ∃ u, right t = .error (.User (.Error_ExceptionTaken ())) u)

private theorem signedPairRead_checked (rtU : Bool) (Rt Rt2 : BitVec 5) (va : BitVec 64)
    (acc : AccessDescriptor) (s : State) (memory : SignedPairReadReady va acc s) :
    Checked ((.call (fun _ => .mem (.read (BitVec.addInt va 0) 4 acc)) (fun left =>
      .call (fun _ => .mem (.read (BitVec.addInt va 4) 4 acc)) (fun right =>
        setPair 32 true rtU Rt Rt2 left right speTail)) : Prog).run s) := by
  obtain ⟨first, second⟩ := memory
  simp only [Prog.run_call, Call.run, Mem.Call.run]
  rcases first with ⟨left, t, read⟩ | ⟨t, fault⟩
  · simp only [read]
    rcases second left t read with ⟨right, u, other⟩ | ⟨u, fault⟩
    · simpa only [other] using setPairGeneric_checked 32 true rtU Rt Rt2 left right u
    · exact checkedOfTaken (state := u) (by simp only [fault])
  · exact checkedOfTaken (state := t) (by simp only [fault])

theorem ldpswBody_checked (x : Fields) (rtU : Bool) (s : State)
    (stack : LoadStackEntry x.Rn (pairBaseState s))
    (memory : ∀ base before, SimdMemoryAddress x.Rn (pairBaseState s) base before →
      SignedPairReadReady (base + offset x) (pairLoadAccess (tc x) s) before) :
    Checked ((pairLoadProg (dsz x) true x.Rn x.Rt x.Rt2 (offset x) false false false rtU (tc x)).run s) :=
      by
  simp only [pairLoadProg, Prog.run_bump, accGPRProg_run, Bool.not_true, Bool.and_false, wbTail,
    dsz, pbytes, Bool.false_eq_true, ite_false, Sail.BitVec.castWidth_eq]
  refine baseProg_checked x.Rn _ (pairBaseState s) stack ?_ ?_
  · intro isSP aligned
    exact signedPairRead_checked rtU x.Rt x.Rt2 _ _ _ (memory _ _ (.inl ⟨isSP, aligned, rfl, rfl⟩))
  · intro isGPR
    exact signedPairRead_checked rtU x.Rt x.Rt2 _ _ _ (memory _ _ (.inr ⟨isGPR, rfl, rfl⟩))

noncomputable def ldpswEntryState (x : Fields) (s : State) : State :=
  let decoded := loadDecodeState form [] s
  if ovLDP x then bumpState 1197 decoded else decoded

theorem ldpswOffset_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn (pairBaseState (ldpswEntryState x s)))
    (memory : let cut := ldpswEntryState x s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ base before, SimdMemoryAddress x.Rn (pairBaseState cut) base before →
        SignedPairReadReady (base + offset x) (pairLoadAccess (tc x) cut) before)
    (bti : TakenBtiEdge (ldpswEntryState x s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [] s
  let cut := ldpswEntryState x s
  let b := featureAt s.regs .FEAT_BTI
  let code rtU := pairLoadProg (dsz x) true x.Rn x.Rt x.Rt2 (offset x) false false false rtU (tc x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have cutRegs : cut.regs = after.regs := by
    unfold cut ldpswEntryState
    split
    · exact bump_regs _ _
    · rfl
  have feature : featureAt cut.regs .FEAT_BTI = b := by rw [cutRegs, regs]; rfl
  have live (rtU : Bool) : NoME (EodCases.eodW b (code rtU)).run cut ∧ NoSee
      ((EodCases.eodW b (code rtU)).run cut) :=
    by
    exact eodProgram_noME b _ cut feature bti (fun ordinary => noME_noSee_of_checked
      (ldpswBody_checked x rtU cut stack (memory (by rwa [feature]))))
  have dispatch := decode_eq b real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off (D b x) after dispatch ?_
  by_cases overlap : ovLDP x = true
  · let chooser : Undef Int := .range 0 2
    have safe : chooser.Safe := by change (0 : Int) ≤ 2; decide
    obtain ⟨v, draw⟩ := undef_pure chooser safe (nextLabel 1197 after) (bumpState 1197 after)
    have atCut : cut = bumpState 1197 after :=
      by simp only [cut, ldpswEntryState, overlap, ite_true, after]
    have runEq : (D b x).run after =
        ((match Sail.Int.toNatChecked v with
          | 0 => EodCases.eodW b nopProg
          | 1 => EodCases.eodW b undefProg
          | _ => EodCases.eodW b (code true)).run cut) := by
      simp only [D, ovWB, pairOverlapLD, Bool.false_eq_true, ite_false, ldpOverlap, overlap,
                 ite_true,
        Prog.run_choose, atCut]
      rw [show (Undef.range 0 2) = chooser from rfl, draw]
      rfl
    refine outcomes_of_eq runEq ?_
    cases selected : Sail.Int.toNatChecked v with
    | zero =>
      exact eodProgram_noME b nopProg cut feature bti (fun _ => noME_noSee_of_checked (by rfl))
    | succ k =>
      cases k
      · exact eodProgram_noME b undefProg cut feature bti (fun _ => noME_noSee_of_checked (by rfl))
      · exact live true
  · have atCut : cut = after := by simp only [cut, ldpswEntryState, ite_eq_right overlap, after]
    apply outcomes_of_eq (b := (EodCases.eodW b (code false)).run) (t := cut) ?_ (live false)
    simp only [D, ovWB, pairOverlapLD, Bool.false_eq_true, ite_false, ldpOverlap,
               ite_eq_right overlap, atCut, code]

end IsaWitness.Std.UserView.Decode

end
