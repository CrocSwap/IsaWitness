/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Frame.Internal.BttCycle
public import IsaWitness.ModelIface.Step.Cycle.Internal.LatchedCycleInv
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Frame.Internal.BttCycle
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.UserView.Btt

set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {real : Type} [SailReal real]

/-- The decode result contract is applied to the recorded word at the real fetch edge. -/
theorem userBody_bttAt_latched {P I E Selected : State → Prop} (hR : LatchedCycleInv P I E Selected)
    (hDec : ∀ u, I u → Selected u → ThisInstrA64 u.regs →
      KeepsBtt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get u.regs) : SailM
                Unit) u) (t : State) (it : P t) :
    KeepsBtt (userBody (real := real)) t := by
  obtain ⟨-, -, -, -, -, -, -, prefixK, fetchAddrK, fetchScope, fetchK', midK', -, selected, -, -,
          -, -, -⟩ :=
    (latchedCycleInv_iff P I E Selected).1 hR
  unfold userBody
  refine keeps_bindI (toKeeps userPrefixK t) fun d t3 h3 => ?_
  have i3 : P t3 := pres_ok prefixK it h3
  refine keeps_bindI (keeps_tryCatchI ?_ fun ex t' => toKeeps (execHandlerK _ _ ex) t') fun _ t4 _
      =>
    toKeeps userEndK t4
  refine keeps_bindI (toKeeps userFetchAddrK t3) fun pc t5 h5 => ?_
  have i5 : P t5 := pres_ok fetchAddrK i3 h5
  refine keeps_bindI (toKeeps (fetchK pc) t5) fun f t6 h6 => ?_
  obtain ⟨enc, opcode⟩ := f
  have a64 := scoped_fetch_encoding (fetchScope t3 pc t5 i3 h5) h6
  subst enc
  have i6 : I t6 := by simpa only [h6, cycleOutcomeReady_ok_iff] using fetchK' pc t5 i5
  refine keeps_bindI (toKeeps (userMidK _ _) t6) fun _ t7 h7 => ?_
  have i7 : I t7 := pres_ok (midK' _ _) i6 h7
  obtain ⟨encoding, word⟩ := userMid_instruction_of_ok opcode h7
  have live := hDec t7 i7 (selected pc t5 opcode t6 t7 i5 h6 h7) encoding
  rw [word] at live
  exact keeps_bindI live fun _ t8 _ => toKeeps (pmuK _) t8

/-- A complete actual-latch decoder contract supplies the cycle's branch-state edge. -/
theorem bttPreserved_at_latchedKeeps {P I E Selected : State → Prop}
    (hR : LatchedCycleInv P I E Selected)
    (hDec : ∀ u, I u → Selected u → ThisInstrA64 u.regs →
      KeepsBtt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get u.regs) : SailM
                Unit) u) (s : State) (hs : P s) :
    BttNotReset
        (Kit.Core.ObservationFrame.stateOf ((__TopLevel (real := real) () : SailM Unit) s)).regs :=
            by
  obtain ⟨offI, -, -, bttI, entryI, drawsI, noIntI, -⟩ := (latchedCycleInv_iff P I E Selected).1 hR
  rw [topLevel_userBody cycleSplit userStep s (offI s (entryI s hs))]
  refine (?_ : KeepsBtt _ s) (bttI s (entryI s hs))
  refine keeps_bindI (toKeeps cycleDrawsK s) fun req t1 h1 => ?_
  have i1 := drawsI s req t1 hs h1
  refine keeps_tryCatchI ?_ fun ex t => toKeeps (topHandlerK ex) t
  refine keeps_bindI (toKeeps (tpiK req) t1) fun taken t2 h2 => ?_
  cases taken
  · have i2 := noIntI req t1 t2 i1 h2
    have hb : (BEq.beq (Register.Branchtypetaken.get t2.regs) BranchType.BranchType_RESET) = false
        :=
      by
      have h := bttI t2 (entryI t2 i2)
      unfold BttNotReset at h
      revert h
      show ¬Register.Branchtypetaken.get t2.regs = _ → _
      cases Register.Branchtypetaken.get t2.regs <;> intro h <;> first | rfl | exact absurd rfl h
    refine keeps_bindI (x := (readReg Register.Branchtypetaken : SailM BranchType))
      (fun hb' => by rw [show (readReg Register.Branchtypetaken : SailM BranchType) t2 = .ok _ t2 from rfl]; exact hb')
      fun w t3 h3 => ?_
    injection h3 with hw ht
    subst hw ht
    rw [show (Register.Branchtypetaken.get t2.regs == BranchType.BranchType_RESET) = false from hb]
    simp only [Bool.false_eq_true, ite_false]
    exact userBody_bttAt_latched hR hDec t2 i2
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    exact toKeeps (pureK ()) t2
theorem bttPreserved_at_latched {P I E Selected : State → Prop}
    (inv : LatchedCycleInv P I E Selected)
    (selectResult : ∀ t, I t → Selected t → ThisInstrA64 t.regs →
      ResultOK ((__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs) : SailM
                 Unit) t))
    (s : State) (start : P s) :
    BttNotReset
        (Kit.Core.ObservationFrame.stateOf ((__TopLevel (real := real) () : SailM Unit) s)).regs :=
  bttPreserved_at_latchedKeeps inv (fun t live selected enc =>
    resultKeepsBtt (selectResult t live selected enc)) s start


end IsaWitness.Std.UserView.Btt
end
