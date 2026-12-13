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
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Regime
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
    obtain ⟨w, draw2⟩ := undef_pure choice (by trivial) (nextLabel 6 (bumpState 6 s)) (bumpState 6 (bumpState 6 s))
    change choice.run (nextLabel 6 s) (bumpState 6 s) = _ at draw
    rw [show (Undef.bits (Sail.Int.toNatChecked (dsz : Int))) = choice from rfl, draw]
    dsimp only
    rw [draw2]
    simp only [setX, Prog.run_setRegs]
    apply sample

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
    Checked ((pairLoadProg (dsz x) true x.Rn x.Rt x.Rt2 (offset x) false false false rtU (tc x)).run s) := by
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

end IsaWitness.Std.UserView.Decode

end
