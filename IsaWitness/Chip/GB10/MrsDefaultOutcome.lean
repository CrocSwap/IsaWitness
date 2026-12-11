/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseSystemDecoderOutcome
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsReadDispatch
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsReadSelection
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.UnallocatedSystemWrite
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Model.SimdAccess

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
open IsaWitness.Std.Exception IsaWitness.Std.SimdAccess IsaWitness.Std.SysTable
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000

/-- The MRS dispatcher misses and the opcode lies outside the outer counter, ID and reserved CRn cases. -/
def MrsOrdinaryDefault (x : Mrs.Fields) : Prop :=
  (MrsDispatch.selectedHandler (1#1 +++ x.o0) x.op1 x.crn x.op2 x.crm).isNone = true ∧
  MrsRead.noCounterPrefix (2 + (x.o0.toNat : Int)) x.op1.toNat x.crn.toNat = true ∧
  ((1#1 +++ x.o0) ≠ 3#2 ∨ x.crn ≠ 0#4) ∧ x.crn ≠ 11#4 ∧ x.crn ≠ 15#4

private theorem executeDefault (x : Mrs.Fields) (s : State) (selected : MrsOrdinaryDefault x)
    (user : Debug.UserCtx s) :
    ∃ finish, Mrs.execute x s = .error (.User (.Error_Undefined ())) finish ∧ finish.regs = s.regs := by
  obtain ⟨missing, plain, noId, n11, n15⟩ := selected
  let u := skipState [2895,2896] s
  let finish := BtiStep.bumpsState (el2Sites u.regs) (bumpState 2888 u)
  have sf : u.regs = s.regs := skipState_regs _ _
  refine ⟨finish, ?_, (BtiStep.bumpsState_regs _ _).trans sf⟩
  change AArch64_SysRegRead (2 + (x.o0.toNat : Int)) x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat s = _
  apply MrsRead.error_of_dispatch x.rt s finish _ plain
  have w2 : ∀ v : BitVec 1, integer_subrange (2 + (v.toNat : Int)) 1 0 = 1#1 +++ v := by
    intro v
    have casesOf : ∀ v : BitVec 1, v = 0#1 ∨ v = 1#1 := by decide
    rcases casesOf v with rfl | rfl <;> rfl
  have w3 : ∀ v : BitVec 3, integer_subrange v.toNat 2 0 = v := by
    intro v
    simp [integer_subrange, get_slice_int, Sail.BitVec.castWidth]
    change (BitVec.setWidth 4 v).extractLsb' 0 3 = v
    exact (show ∀ x : BitVec 3, (BitVec.setWidth 4 x).extractLsb' 0 3 = x by decide) v
  have w4 : ∀ v : BitVec 4, integer_subrange v.toNat 3 0 = v := by
    intro v
    simp [integer_subrange, get_slice_int, Sail.BitVec.castWidth]
    change (BitVec.setWidth 5 v).extractLsb' 0 4 = v
    exact (show ∀ x : BitVec 4, (BitVec.setWidth 5 x).extractLsb' 0 4 = x by decide) v
  rw [w2, w3, w4, w3, w4, MrsDispatch.dispatch_eq, Option.isNone_iff_eq_none.mp missing]
  exact unallocatedSysRegAccess_ordinary true _ _ _ _ _ _ u (userCtx_congr user sf) (.inr noId) n11 n15

/-- Full actual A64 decoder outcome for an ordinary unallocated MRS selector, for arbitrary Rt. -/
theorem gb10_mrsOrdinaryDefault_selected {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (selected : MrsOrdinaryDefault x) (ready : UserReady Mrs.form s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s := by
  apply gb10_mrs_decoderOutcome_of_execute x s ready phase latch matched
  let after : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
  have live : CycleExecReady after := cycleExecReady_see s Mrs.form.seeIndex phase
  obtain ⟨finish, actual, fb⟩ := executeDefault x after selected ((cycleExecReady_iff after).1 live).1.user
  exact cycleDecodeOutcome_of_undefined actual (Decode.cycleExecReady_sameRegs fb live)

end IsaWitness.Chip.GB10
end
