/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SeeRetry
import all IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import all IsaWitness.ModelIface.Step.Decode.Forms.Internal.Retry
import all IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
import all IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.KaReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
public section

/-! Actual `ExecuteA64` SEE-retry proofs for the 5 non-SIMD SEE-retry-capable release roots:
`BTI`, `Autia`, `Autib`, `Hint`, and `MsrImmediate`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure
open IsaWitness.Std.Forms.Branch IsaWitness.Std.Forms.System

namespace IsaWitness.Std.UserView.Decode

#replay_table ka_p0 [
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch64_CheckForWFxTrap,
    #[4, 61, 4, 28, 1, 4, 4, 15, 20, 1, 4, 5, 4, 5, 4, 61, 7, 4, 61, 7, 1, 7, 5, 4, 5, 4, 9, 7,
      4, 9, 7, 1, 7, 5, 4, 5, 4, 9, 7, 4, 9, 7, 1, 7, 7, 5, 61, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch64_UndefinedFault,
    #[4, 3, 4, 7, 1, 0, 5, 4, 9, 7, 7, 5, 4, 61, 2, 4, 7, 2, 4, 61, 1, 4, 61, 3, 5, 5, 13, 13]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch64_WFxTrap,
    #[3, 4, 28, 4, 61, 1, 4, 61, 4, 61, 1, 4, 60, 60, 1, 7, 60, 1, 7, 60, 1, 1, 4, 61, 1, 7, 60,
      1, 1, 4, 61, 1, 7, 4, 1, 0, 5, 4, 9, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 13, 13]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AuthIA,
    #[4, 4, 15, 20, 4, 4, 15, 20, 4, 4, 15, 19, 4, 9, 4, 9, 1, 3, 1, 4, 5, 4, 61, 1, 4, 5, 4, 9,
      7, 4, 9, 7, 1, 4, 4, 61, 1, 0, 5, 4, 9, 4, 7, 5, 7, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2,
      1, 4, 4, 61, 5, 4, 9, 7, 7, 1, 7, 60, 60, 5, 7, 4, 5, 61, 7, 5, 12, 5, 4, 61, 4, 15, 19, 5,
      4, 61, 5, 12, 4, 61, 4, 15, 19, 61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AuthIB,
    #[4, 4, 15, 20, 4, 4, 15, 20, 4, 4, 15, 19, 4, 9, 4, 9, 1, 3, 1, 4, 5, 4, 61, 1, 4, 5, 4, 9,
      7, 4, 9, 7, 1, 4, 4, 61, 1, 0, 5, 4, 9, 4, 7, 5, 7, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2,
      1, 4, 4, 61, 5, 4, 9, 7, 7, 1, 7, 60, 60, 5, 7, 4, 5, 61, 7, 5, 12, 5, 4, 61, 4, 15, 19, 5,
      4, 61, 5, 12, 4, 61, 4, 15, 19, 61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ClearEventRegister,
    #[11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HCR_read,
    #[4, 9, 4, 9, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveFeatWFxT,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveTWEDExt,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.Hint_WFE,
    #[4, 4, 15, 21, 4, 4, 15, 20, 4, 4, 15, 61, 4, 4, 15, 20, 4, 61, 5, 61, 4, 4, 61, 5, 61, 7,
      5, 61, 4, 4, 15, 19, 1, 3, 4, 5, 4, 61, 5, 4, 61, 1, 1, 7, 4, 61, 7, 60, 60, 4, 1, 0, 1, 0,
      5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 3, 4, 7, 5, 7, 3, 7, 2, 4, 7, 2, 4, 5, 4, 61,
      5, 4, 9, 1, 1, 7, 4, 61, 7, 7, 4, 1, 0, 5, 3, 7, 7, 5, 4, 61, 2, 4, 7, 2, 4, 5, 4, 61, 5,
      4, 9, 1, 1, 7, 4, 61, 7, 7, 4, 5, 3, 7, 7, 5, 4, 61, 1, 1, 1, 4, 61, 5, 61, 7, 61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.Hint_WFI,
    #[4, 4, 61, 5, 4, 9, 7, 7, 1, 0, 4, 4, 61, 5, 7, 4, 61, 5, 61, 7, 5, 61, 3, 1, 0, 4, 3, 4, 7,
      1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 7, 2, 4, 3, 7, 2, 1, 0, 4, 4, 61,
      5, 3, 7, 7, 1, 0, 61, 5, 4, 61, 2, 2, 5, 4, 61, 2, 2, 5, 4, 61, 2, 5, 4, 61, 2, 2]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.IRQPending,
    #[4, 61, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.InterruptPending,
    #[4, 4, 15, 20, 4, 4, 15, 20, 1, 4, 61, 60, 60, 1, 1, 1, 4, 4, 61, 1, 0, 5, 4, 9, 7, 7, 5, 4,
      3, 4, 7, 5, 7, 3, 7, 2, 4, 7, 2, 4, 5, 4, 4, 9, 4, 7, 5, 4, 61, 5, 7, 4, 9, 7, 7, 4, 4, 9,
      4, 7, 5, 4, 61, 5, 7, 4, 9, 7, 7, 4, 4, 9, 4, 7, 5, 4, 61, 5, 7, 4, 9, 7, 7, 1, 7, 7, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.IsEventRegisterSet,
    #[4, 9, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.IsVirtualSErrorPending,
    #[4, 61, 5, 4, 61, 7, 4, 9, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.LocalTimeoutEvent,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SendEventLocal,
    #[11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.VirtualFIQPending,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.VirtualIRQPending,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.WFETrapDelay,
    #[4, 4, 15, 20, 4, 4, 15, 21, 1, 4, 5, 4, 61, 5, 4, 9, 1, 4, 9, 1, 7, 4, 9, 1, 4, 9, 1, 7, 5,
      4, 61, 4, 28, 4, 9, 1, 4, 9, 1, 7, 5, 4, 9, 1, 4, 9, 1, 7, 7, 60, 60, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.WaitForEvent,
    #[4, 4, 61, 5, 7, 4, 61, 5, 61, 7, 5, 4, 11, 4, 9, 4, 11, 7, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.WaitForEventUntilDelay,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.WaitForInterrupt,
    #[4, 4, 61, 5, 61, 7, 5, 4, 11, 4, 9, 4, 11, 7, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__GIC_InterruptPending,
    #[4, 9, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.undefined_SCTLRType,
    #[19])]
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Evaluate `__DecodeA64` on a concrete Branch/Exc/Sys word with a concrete `SEE` hypothesis in
    context. -/
macro "eval_decode_bes " hsee:term : tactic => `(tactic| (
  rw [ArmFull.Functions.__DecodeA64]
  simp (config := {decide := true}) only [
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub,
        Nat.reduceAdd,
    BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  rw [ArmFull.Functions.__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub,
        Nat.reduceAdd,
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
    pure, EStateM.pure, pure_bind, EStateM.bind, bind, PreSail.readReg_apply,
        PreSail.writeReg_apply,
    $hsee:term]
  try rfl))

/-- `EodCases.eodW` preserves `A64EL0OK` whenever its continuation does. -/
private theorem eodW_a64EL0 (bti : Bool) (p : Prog) (s : State)
    (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1)
    (hp : A64EL0OK (p.run s)) :
    A64EL0OK ((EodCases.eodW bti p).run s) := by
  cases bti with
  | false => simpa only [EodCases.eodW, Bool.false_eq_true, ↓reduceIte] using hp
  | true =>
    simp only [EodCases.eodW, ↓reduceIte, Prog.run_test]
    split
    · simp only [EodCases.bteCall, Prog.run_call, Call.run, Exc.run, bteAt_run]
      have hbte := KAAuto.ArmFull.Functions.AArch64_BranchTargetException (pcBits s) s h0 hn
      cases oe : AArch64_BranchTargetException (pcBits s) s with
      | error e t =>
        rw [oe] at hbte
        cases e <;> simpa only [EStateM.bind, oe, A64EL0OK] using hbte
      | ok a t =>
        exact absurd oe (branchTargetException_noOk (pcBits s) s a t)
    · exact hp

/-- `EodCases.eodW` never raises `Error_See` when its continuation doesn't (given `TakenBtiEdge`).
    -/
private theorem eodW_noSee (bti : Bool) (p : Prog) (s : State)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (taken : TakenBtiEdge s)
    (hp : NoSee (p.run s)) :
    NoSee ((EodCases.eodW bti p).run s) := by
  cases bti with
  | false => simpa only [EodCases.eodW, Bool.false_eq_true, ↓reduceIte] using hp
  | true =>
    simp only [EodCases.eodW, ↓reduceIte, Prog.run_test]
    split
    · rename_i hf
      simp only [EodCases.bteCall, Prog.run_call, Call.run, Exc.run, bteAt_run]
      obtain ⟨e, t, heq, hsee⟩ := (takenBtiEdge_iff s).1 taken hbti hf
      simp only [EStateM.bind, heq, NoSee]
      exact hsee
    · exact hp

elab "#ka_seeretries_hint" : command => do
  let script ← `(Lean.Parser.Tactic.tacticSeq| ka_replay_with [] [(split)])
  let names : Array Lean.Name := #[
    `ArmFull.Functions.WaitForEventUntilDelay,
    `ArmFull.Functions.undefined_SCTLRType,
    `ArmFull.Functions.HaveTWEDExt,
    `ArmFull.Functions.ClearEventRegister,
    `ArmFull.Functions.undefined_PASpace,
    `ArmFull.Functions.undefined_FullAddress,
    `ArmFull.Functions.undefined_Exception,
    `ArmFull.Functions.undefined_ExceptionRecord,
    `ArmFull.Functions.__UNKNOWN_PASpace,
    `ArmFull.Functions.AArch64_UndefinedFault,
    `ArmFull.Functions.AArch64_WFxTrap,
    `ArmFull.Functions.AArch64_CheckForWFxTrap,
    `ArmFull.Functions.IsEventRegisterSet,
    `ArmFull.Functions.HaveFeatWFxT,
    `ArmFull.Functions.LocalTimeoutEvent,
    `ArmFull.Functions.WaitForEvent,
    `ArmFull.Functions.WFETrapDelay,
    `ArmFull.Functions.Hint_WFE,
    `ArmFull.Functions.WaitForInterrupt,
    `ArmFull.Functions.HCR_read,
    `ArmFull.Functions.IsVirtualSErrorPending,
    `ArmFull.Functions.VirtualIRQPending,
    `ArmFull.Functions.__GIC_InterruptPending,
    `ArmFull.Functions.IRQPending,
    `ArmFull.Functions.VirtualFIQPending,
    `ArmFull.Functions.InterruptPending,
    `ArmFull.Functions.Hint_WFI,
    `ArmFull.Functions.SendEventLocal
  ]
  propGenNames "SeeRetryHint" names (Lean.mkIdent `IsaWitness.Std.UserView.Decode.KeepsA64EL0)
    (Lean.mkIdent `IsaWitness.Std.UserView.Decode.KAAuto) script

#ka_seeretries_hint

private theorem ka_endOfInstruction {α : Type} (k : Unit → SailM α) :
    KeepsA64EL0 (EndOfInstruction () >>= k) := by
  intro s h0 hn
  change A64EL0OK (.error (.User (.Error_ExceptionTaken ())) s :
    EStateM.Result (Sail.Error exception) State α)
  exact ⟨Or.inl h0.1, h0.2⟩

private theorem decode_hint_unalloc_a64EL0 (op2 : BitVec 3) (crm : BitVec 4) (s : State)
    (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1)
    (hop : (crm = 1#4 ∧ op2 = 5#3) ∨ (crm = 1#4 ∧ op2 = 7#3)) :
    A64EL0OK (decode_hint_aarch64_instrs_system_hints op2 crm s) := by
  have checked : KeepsA64EL0 (decode_hint_aarch64_instrs_system_hints op2 crm) := by
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      unfold decode_hint_aarch64_instrs_system_hints
      simp (config := {decide := true}) only [
        show BitVec.setWidth 7 (1#4 +++ 5#3) = 13#7 from rfl,
        show BitVec.setWidth 7 (1#4 +++ 7#3) = 15#7 from rfl,
        show (Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb (13#7) 6 3)) = 1#4 from rfl,
        show (Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb (15#7) 6 3)) = 1#4 from rfl,
        beq_self_eq_true, ↓reduceIte, undefined_SystemHintOp, bind_assoc, pure_bind]
      repeat' (first | exact ka_endOfInstruction _ | ka_step_no_unfold | exact ka_pure _ | split)
  exact checked s h0 hn

private theorem execute_hints_call_a64EL0 (op : SystemHintOp)
    (hop : op = .SystemHintOp_WFE ∨ op = .SystemHintOp_WFI ∨ op = .SystemHintOp_SEVL) :
    KeepsA64EL0 (execute_aarch64_instrs_system_hints op) := by
  rcases hop with rfl | rfl | rfl <;>
  · unfold execute_aarch64_instrs_system_hints
    repeat' (first | ka_step_no_unfold | exact ka_pure _ | split)

theorem KAAuto.ArmFull.Functions.AuthIA (x y : BitVec 64) (is_combined : Bool) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AuthIA x y is_combined) := by
  unfold _root_.ArmFull.Functions.AuthIA
  ka_replay_with [] [(split)]

theorem KAAuto.ArmFull.Functions.AuthIB (x y : BitVec 64) (is_combined : Bool) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AuthIB x y is_combined) := by
  unfold _root_.ArmFull.Functions.AuthIB
  ka_replay_with [] [(split)]

/-! ### Retry routing lemmas (exact `__DecodeA64` evaluation at post-SEE state) -/

private theorem retry_autia_hint {real : Type} [SailReal real] (pc : Int) (t : State)
    (hsee : Register.SEE.get t.regs = 63) :
    (__DecodeA64 (real := real) pc (Autia.encode ⟨0#1, 1#1⟩) : SailM Unit) t =
      decode_hint_aarch64_instrs_system_hints 5#3 1#4 { t with regs := Register.SEE.set 104 t.regs }
          := by
  have hw : Autia.encode ⟨0#1, 1#1⟩ = 0xD50321BF#32 := by decide
  rw [hw]; eval_decode_bes hsee

private theorem retry_autib_hint {real : Type} [SailReal real] (pc : Int) (t : State)
    (hsee : Register.SEE.get t.regs = 65) :
    (__DecodeA64 (real := real) pc (Autib.encode ⟨0#1, 1#1⟩) : SailM Unit) t =
      decode_hint_aarch64_instrs_system_hints 7#3 1#4 { t with regs := Register.SEE.set 104 t.regs }
          := by
  have hw : Autib.encode ⟨0#1, 1#1⟩ = 0xD50321FF#32 := by decide
  rw [hw]; eval_decode_bes hsee

private theorem retry_hint_0_7 {real : Type} [SailReal real] (pc : Int) (t : State)
    (hsee : Register.SEE.get t.regs = 104) :
    (__DecodeA64 (real := real) pc (Hint.raw 0#4 7#3) : SailM Unit) t =
      decode_xpac_aarch64_instrs_integer_pac_strip_hint ()
          { t with regs := Register.SEE.set 1033 t.regs } := by
  have hw : Hint.raw 0#4 7#3 = 0xD50320FF#32 := by decide
  rw [hw]; eval_decode_bes hsee

private theorem retry_hint_1_0 {real : Type} [SailReal real] (pc : Int) (t : State)
    (hsee : Register.SEE.get t.regs = 104) :
    (__DecodeA64 (real := real) pc (Hint.raw 1#4 0#3) : SailM Unit) t =
      decode_pacia_aarch64_instrs_integer_pac_pacia_hint 0#3 1#4
          { t with regs := Register.SEE.set 712 t.regs } := by
  have hw : Hint.raw 1#4 0#3 = 0xD503211F#32 := by decide
  rw [hw]; eval_decode_bes hsee

private theorem retry_hint_1_2 {real : Type} [SailReal real] (pc : Int) (t : State)
    (hsee : Register.SEE.get t.regs = 104) :
    (__DecodeA64 (real := real) pc (Hint.raw 1#4 2#3) : SailM Unit) t =
      decode_pacib_aarch64_instrs_integer_pac_pacib_hint 2#3 1#4
          { t with regs := Register.SEE.set 714 t.regs } := by
  have hw : Hint.raw 1#4 2#3 = 0xD503215F#32 := by decide
  rw [hw]; eval_decode_bes hsee

private theorem retry_hint_3_0 {real : Type} [SailReal real] (pc : Int) (t : State)
    (hsee : Register.SEE.get t.regs = 104) :
    (__DecodeA64 (real := real) pc (Hint.raw 3#4 0#3) : SailM Unit) t =
      decode_pacia_aarch64_instrs_integer_pac_pacia_hint 0#3 3#4
          { t with regs := Register.SEE.set 712 t.regs } := by
  have hw : Hint.raw 3#4 0#3 = 0xD503231F#32 := by decide
  rw [hw]; eval_decode_bes hsee

private theorem retry_hint_3_1 {real : Type} [SailReal real] (pc : Int) (t : State)
    (hsee : Register.SEE.get t.regs = 104) :
    (__DecodeA64 (real := real) pc (Hint.raw 3#4 1#3) : SailM Unit) t =
      decode_pacia_aarch64_instrs_integer_pac_pacia_hint 1#3 3#4
          { t with regs := Register.SEE.set 712 t.regs } := by
  have hw : Hint.raw 3#4 1#3 = 0xD503233F#32 := by decide
  rw [hw]; eval_decode_bes hsee

private theorem retry_hint_3_2 {real : Type} [SailReal real] (pc : Int) (t : State)
    (hsee : Register.SEE.get t.regs = 104) :
    (__DecodeA64 (real := real) pc (Hint.raw 3#4 2#3) : SailM Unit) t =
      decode_pacib_aarch64_instrs_integer_pac_pacib_hint 2#3 3#4
          { t with regs := Register.SEE.set 714 t.regs } := by
  have hw : Hint.raw 3#4 2#3 = 0xD503235F#32 := by decide
  rw [hw]; eval_decode_bes hsee

private theorem retry_hint_3_3 {real : Type} [SailReal real] (pc : Int) (t : State)
    (hsee : Register.SEE.get t.regs = 104) :
    (__DecodeA64 (real := real) pc (Hint.raw 3#4 3#3) : SailM Unit) t =
      decode_pacib_aarch64_instrs_integer_pac_pacib_hint 3#3 3#4
          { t with regs := Register.SEE.set 714 t.regs } := by
  have hw : Hint.raw 3#4 3#3 = 0xD503237F#32 := by decide
  rw [hw]; eval_decode_bes hsee

theorem retry_msr_xaflag {real : Type} [SailReal real] (pc : Int) (t : State)
    (hsee : Register.SEE.get t.regs = 703) :
    (__DecodeA64 (real := real) pc (MsrImmediate.Raw.encode ⟨0#3, 0#4, 1#3⟩) : SailM Unit) t =
      decode_xaflag_aarch64_instrs_integer_flags_xaflag 0#4
          { t with regs := Register.SEE.set 1030 t.regs } := by
  have hw : MsrImmediate.Raw.encode ⟨0#3, 0#4, 1#3⟩ = 0xD500403F#32 := by decide
  rw [hw]; eval_decode_bes hsee

private theorem bv4_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  rcases x with ⟨⟨v, hv⟩⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl) | 2, _ => exact Or.inr (Or.inr
      (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | 4, _ => exact Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | 8, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  | 9, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl)))))))))
  | 10, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl))))))))))
  | 11, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl rfl)))))))))))
  | 12, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl rfl))))))))))))
  | 13, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
  | 14, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
  | 15, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))))
  | _ + 16, h => exfalso; omega

theorem retry_msr_unalloc {real : Type} [SailReal real] (pc : Int) (t : State)
    (op2 : BitVec 3) (crm : BitVec 4)
    (hop2 : op2 = 0#3 ∨ op2 = 1#3 ∨ op2 = 2#3)
    (hne : ¬ (op2 = 1#3 ∧ crm = 0#4))
    (hsee : Register.SEE.get t.regs = 703) :
    (__DecodeA64 (real := real) pc (MsrImmediate.Raw.encode ⟨0#3, crm, op2⟩) : SailM Unit) t =
      (do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ()) : SailM Unit) t := by
  rcases hop2 with rfl | rfl | rfl <;>
  · rcases bv4_cases crm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                              | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd ⟨rfl, rfl⟩ hne
      | (eval_decode_bes hsee)

/-! ### 1. BTI (`Branch.BTI`, SEE 97 — no SEE retry on form encodings) -/

theorem bti_decodeExecute_a64EL0 {real : Type} [SailReal real] (x : BTI.Fields) (s : State)
    (ready : UserReady BTI.form s) (step : StepReady s) (off : Debug.Off s)
    (taken : TakenBtiEdge
      { (bumpState 4011 { s with regs := Register.SEE.set 97 s.regs }) with
        regs := Register.BTypeCompatible.set
          (BTI.compatible x.hint
              (bumpState 4011 { s with regs := Register.SEE.set 97 s.regs }).regs)
          (bumpState 4011 { s with regs := Register.SEE.set 97 s.regs }).regs }) :
    A64EL0OK ((__DecodeExecute (real := real) .__A64 (BTI.encode x) : SailM Unit) s) := by
  let bti := featureAt s.regs .FEAT_BTI
  have hdec := BTI.decode_eq bti real x (BitVec.toNat s.regs._PC) s ready rfl
  let t0 : State := bumpState 4011 { s with regs := Register.SEE.set 97 s.regs }
  let t1 : State :=
      { t0 with regs := Register.BTypeCompatible.set (BTI.compatible x.hint t0.regs) t0.regs }
  have h0 : AtEL0 t1 := ⟨step.user.el0, step.btt⟩
  have hn : t1.regs.PSTATE.nRW = 0#1 := step.user.aarch64
  have hbti : featureAt t1.regs .FEAT_BTI = bti := rfl
  have hclear : A64EL0OK (BTI.clearNext.run t1) := by
    simp only [BTI.clearNext, Prog.run_setRegs, Prog.run_done, A64EL0OK]
    exact ⟨h0, hn⟩
  have hclearNoSee : NoSee (BTI.clearNext.run t1) := by
    simp only [BTI.clearNext, Prog.run_setRegs, Prog.run_done, NoSee]; trivial
  have hdec1 : (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (BTI.encode x) : SailM Unit) s
      =
      (EodCases.eodW bti BTI.clearNext).run t1 := by
    simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs, Prog.run_bump,
               BTI.body] at hdec; exact hdec
  have hfirst : A64EL0OK
      ((__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (BTI.encode x) : SailM Unit) s) := by
    rw [hdec1]; exact eodW_a64EL0 bti BTI.clearNext t1 h0 hn hclear
  have hnoSee : NoSee
      ((__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (BTI.encode x) : SailM Unit) s) := by
    rw [hdec1]; exact eodW_noSee bti BTI.clearNext t1 hbti taken hclearNoSee
  rw [decodeExecute_eq_of_noSee (BTI.encode x) s off hnoSee]
  exact hfirst

theorem bti_btt {real : Type} [SailReal real] (x : BTI.Fields) (s : State)
    (ready : UserReady BTI.form s) (step : StepReady s) (off : Debug.Off s)
    (taken : TakenBtiEdge
      { (bumpState 4011 { s with regs := Register.SEE.set 97 s.regs }) with
        regs := Register.BTypeCompatible.set
          (BTI.compatible x.hint
              (bumpState 4011 { s with regs := Register.SEE.set 97 s.regs }).regs)
          (bumpState 4011 { s with regs := Register.SEE.set 97 s.regs }).regs }) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (BTI.encode x)) s :=
  keepsBtt_of_a64EL0OK (bti_decodeExecute_a64EL0 x s ready step off taken)

/-! ### 2 & 3. AUTIA and AUTIB hints
    (`System.Autia` SEE 63, `System.Autib` SEE 65 — retry to `decode_hint` SEE 104) -/

private theorem pacHint_program_a64EL0 (keyA : Bool) (mode : PacHint.Mode) (s : State)
    (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK ((PacHint.program keyA mode).run s) := by
  simp only [PacHint.program, Prog.run_test]
  split
  · cases keyA with
    | true =>
      simp only [PacHint.enabled, Prog.run_peek, Prog.run_call, Call.run, PacOp.run, PacHint.key,
                 ite_true, ite_false, Bool.false_eq_true]
      have hauth := KAAuto.ArmFull.Functions.AuthIA (PacHint.target mode s.regs)
          (PacHint.modifier mode s.regs) false s h0 hn
      cases oa : AuthIA (PacHint.target mode s.regs) (PacHint.modifier mode s.regs) false s with
      | error e t =>
        rw [oa] at hauth
        cases e <;> simpa only [EStateM.bind, oa, A64EL0OK] using hauth
      | ok v t =>
        rw [oa] at hauth
        simp only [EStateM.bind, oa, Prog.run_setRegs, Prog.run_done, A64EL0OK]
        simpa only [A64EL0OK, AtEL0, BttNotReset, PacHint.output] using hauth
    | false =>
      simp only [PacHint.enabled, Prog.run_peek, Prog.run_call, Call.run, PacOp.run, PacHint.key,
                 ite_true, ite_false, Bool.false_eq_true]
      have hauth := KAAuto.ArmFull.Functions.AuthIB (PacHint.target mode s.regs)
          (PacHint.modifier mode s.regs) false s h0 hn
      cases oa : AuthIB (PacHint.target mode s.regs) (PacHint.modifier mode s.regs) false s with
      | error e t =>
        rw [oa] at hauth
        cases e <;> simpa only [EStateM.bind, oa, A64EL0OK] using hauth
      | ok v t =>
        rw [oa] at hauth
        simp only [EStateM.bind, oa, Prog.run_setRegs, Prog.run_done, A64EL0OK]
        simpa only [A64EL0OK, AtEL0, BttNotReset, PacHint.output] using hauth
  · simp only [Prog.run_done, A64EL0OK]; exact ⟨h0, hn⟩

theorem autia_decodeExecute_a64EL0 {real : Type} [SailReal real] (x : Autia.Fields) (s : State)
    (ready : UserReady Autia.form s) (step : StepReady s) (off : Debug.Off s)
    (taken : TakenBtiEdge { s with regs := Register.SEE.set 63 s.regs })
    (noSeeAuth : ∀ mode, PacHint.select x.link x.second = some mode →
      NoSee ((PacHint.program true mode).run { s with regs := Register.SEE.set 63 s.regs })) :
    A64EL0OK ((__DecodeExecute (real := real) .__A64 (Autia.encode x) : SailM Unit) s) := by
  let bti := featureAt s.regs .FEAT_BTI
  have hdec := Autia.decode_eq bti real x (BitVec.toNat s.regs._PC) s ready rfl
  let t0 : State := { s with regs := Register.SEE.set 63 s.regs }
  have h0 : AtEL0 t0 := ⟨step.user.el0, step.btt⟩
  have hn : t0.regs.PSTATE.nRW = 0#1 := step.user.aarch64
  have hbti : featureAt t0.regs .FEAT_BTI = bti := rfl
  have hsee0 : Register.SEE.get t0.regs = 63 := rfl
  have hhalt0 : haltedAt t0.regs = false := haltedAt_of_off (s := s) off
  have hdec' : (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (Autia.encode x) : SailM Unit)
      s =
      (Autia.body bti x).run t0 := by
    simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr,
               Prog.run_setRegs] at hdec; exact hdec
  refine decodeExecute_a64EL0_of_retry (Autia.encode x) s off ?_ ?_
  · rw [hdec', Autia.body]
    cases hm : PacHint.select x.link x.second with
    | none => simp only [PacHint.body, Prog.run_raise, A64EL0OK]; exact ⟨Or.inl h0.1, h0.2⟩
    | some mode => exact eodW_a64EL0 bti _ t0 h0 hn (pacHint_program_a64EL0 true mode t0 h0 hn)
  · intro err t hres hisSee
    rw [hdec', Autia.body] at hres
    cases hm : PacHint.select x.link x.second with
    | some mode =>
      rw [hm] at hres; dsimp only [PacHint.body] at hres
      have hns := eodW_noSee bti _ t0 hbti taken (noSeeAuth mode hm)
      rw [hres] at hns; exact absurd hisSee (by rw [hns]; decide)
    | none =>
      rw [hm] at hres
      simp only [PacHint.body, Prog.run_raise] at hres
      injection hres with _ ht
      subst ht
      refine ⟨hhalt0, ?_⟩
      have hx : x = ⟨0#1, 1#1⟩ := by
        rcases x with ⟨l, sc⟩
        rcases
            (show l = 0#1 ∨ l = 1#1 by
              rcases l with ⟨⟨v, hv⟩⟩
              match v, hv with
              | 0, _ => exact Or.inl rfl
              | 1, _ => exact Or.inr rfl) with rfl | rfl <;>
        rcases
            (show sc = 0#1 ∨ sc = 1#1 by
              rcases sc with ⟨⟨v, hv⟩⟩
              match v, hv with
              | 0, _ => exact Or.inl rfl
              | 1, _ => exact Or.inr rfl) with rfl | rfl <;>
        simp [PacHint.select] at hm ⊢
      subst hx
      rw [retry_autia_hint _ t0 hsee0]
      exact decode_hint_unalloc_a64EL0 5#3 1#4 _ h0 hn (Or.inl ⟨rfl, rfl⟩)

theorem autia_btt {real : Type} [SailReal real] (x : Autia.Fields) (s : State)
    (ready : UserReady Autia.form s) (step : StepReady s) (off : Debug.Off s)
    (taken : TakenBtiEdge { s with regs := Register.SEE.set 63 s.regs })
    (noSeeAuth : ∀ mode, PacHint.select x.link x.second = some mode →
      NoSee ((PacHint.program true mode).run { s with regs := Register.SEE.set 63 s.regs })) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Autia.encode x)) s :=
  keepsBtt_of_a64EL0OK (autia_decodeExecute_a64EL0 x s ready step off taken noSeeAuth)

theorem autib_decodeExecute_a64EL0 {real : Type} [SailReal real] (x : Autib.Fields) (s : State)
    (ready : UserReady Autib.form s) (step : StepReady s) (off : Debug.Off s)
    (taken : TakenBtiEdge { s with regs := Register.SEE.set 65 s.regs })
    (noSeeAuth : ∀ mode, PacHint.select x.link x.second = some mode →
      NoSee ((PacHint.program false mode).run { s with regs := Register.SEE.set 65 s.regs })) :
    A64EL0OK ((__DecodeExecute (real := real) .__A64 (Autib.encode x) : SailM Unit) s) := by
  let bti := featureAt s.regs .FEAT_BTI
  have hdec := Autib.decode_eq bti real x (BitVec.toNat s.regs._PC) s ready rfl
  let t0 : State := { s with regs := Register.SEE.set 65 s.regs }
  have h0 : AtEL0 t0 := ⟨step.user.el0, step.btt⟩
  have hn : t0.regs.PSTATE.nRW = 0#1 := step.user.aarch64
  have hbti : featureAt t0.regs .FEAT_BTI = bti := rfl
  have hsee0 : Register.SEE.get t0.regs = 65 := rfl
  have hhalt0 : haltedAt t0.regs = false := haltedAt_of_off (s := s) off
  have hdec' : (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (Autib.encode x) : SailM Unit)
      s =
      (Autib.body bti x).run t0 := by
    simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr,
               Prog.run_setRegs] at hdec; exact hdec
  refine decodeExecute_a64EL0_of_retry (Autib.encode x) s off ?_ ?_
  · rw [hdec', Autib.body]
    cases hm : PacHint.select x.link x.second with
    | none => simp only [PacHint.body, Prog.run_raise, A64EL0OK]; exact ⟨Or.inl h0.1, h0.2⟩
    | some mode => exact eodW_a64EL0 bti _ t0 h0 hn (pacHint_program_a64EL0 false mode t0 h0 hn)
  · intro err t hres hisSee
    rw [hdec', Autib.body] at hres
    cases hm : PacHint.select x.link x.second with
    | some mode =>
      rw [hm] at hres; dsimp only [PacHint.body] at hres
      have hns := eodW_noSee bti _ t0 hbti taken (noSeeAuth mode hm)
      rw [hres] at hns; exact absurd hisSee (by rw [hns]; decide)
    | none =>
      rw [hm] at hres
      simp only [PacHint.body, Prog.run_raise] at hres
      injection hres with _ ht
      subst ht
      refine ⟨hhalt0, ?_⟩
      have hx : x = ⟨0#1, 1#1⟩ := by
        rcases x with ⟨l, sc⟩
        rcases
            (show l = 0#1 ∨ l = 1#1 by
              rcases l with ⟨⟨v, hv⟩⟩
              match v, hv with
              | 0, _ => exact Or.inl rfl
              | 1, _ => exact Or.inr rfl) with rfl | rfl <;>
        rcases
            (show sc = 0#1 ∨ sc = 1#1 by
              rcases sc with ⟨⟨v, hv⟩⟩
              match v, hv with
              | 0, _ => exact Or.inl rfl
              | 1, _ => exact Or.inr rfl) with rfl | rfl <;>
        simp [PacHint.select] at hm ⊢
      subst hx
      rw [retry_autib_hint _ t0 hsee0]
      exact decode_hint_unalloc_a64EL0 7#3 1#4 _ h0 hn (Or.inr ⟨rfl, rfl⟩)

theorem autib_btt {real : Type} [SailReal real] (x : Autib.Fields) (s : State)
    (ready : UserReady Autib.form s) (step : StepReady s) (off : Debug.Off s)
    (taken : TakenBtiEdge { s with regs := Register.SEE.set 65 s.regs })
    (noSeeAuth : ∀ mode, PacHint.select x.link x.second = some mode →
      NoSee ((PacHint.program false mode).run { s with regs := Register.SEE.set 65 s.regs })) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Autib.encode x)) s :=
  keepsBtt_of_a64EL0OK (autib_decodeExecute_a64EL0 x s ready step off taken noSeeAuth)

/-! ### 4. HINT
    (`System.Hint`, SEE 104 — retries to `xpac` 1033, `pacia_hint` 712, `pacib_hint` 714) -/

theorem hint_decodeExecute_a64EL0 {real : Type} [SailReal real] (x : Hint.Fields) (s : State)
    (ready : UserReady Hint.form s) (step : StepReady s) (off : Debug.Off s)
    (taken : TakenBtiEdge (bumpState 4018 { s with regs := Register.SEE.set 104 s.regs }))
    (noSeeCall : ∀ op, Hint.kind x.CRm x.op2 = .call op →
      NoSee (execute_aarch64_instrs_system_hints op
          (bumpState 4018 { s with regs := Register.SEE.set 104 s.regs }))) :
    A64EL0OK ((__DecodeExecute (real := real) .__A64 (Hint.encode x) : SailM Unit) s) := by
  let bti := featureAt s.regs .FEAT_BTI
  have hdec := Hint.decode_eq bti real x (BitVec.toNat s.regs._PC) s ready rfl
  let t0 : State := bumpState 4018 { s with regs := Register.SEE.set 104 s.regs }
  have h0 : AtEL0 t0 := ⟨step.user.el0, step.btt⟩
  have hn : t0.regs.PSTATE.nRW = 0#1 := step.user.aarch64
  have hbti : featureAt t0.regs .FEAT_BTI = bti := rfl
  have hsee0 : Register.SEE.get t0.regs = 104 := rfl
  have hhalt0 : haltedAt t0.regs = false := haltedAt_of_off (s := s) off
  have hdec' : (__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (Hint.encode x) : SailM Unit) s
      =
      (Hint.body bti x).run t0 := by
    simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs,
               Prog.run_bump] at hdec; exact hdec
  refine decodeExecute_a64EL0_of_retry (Hint.encode x) s off ?_ ?_
  · rw [hdec']
    unfold Hint.body
    cases hk : Hint.kind x.CRm x.op2 with
    | nop => exact eodW_a64EL0 bti .done t0 h0 hn ⟨h0, hn⟩
    | call op =>
      have hop : op = .SystemHintOp_WFE ∨ op = .SystemHintOp_WFI ∨ op = .SystemHintOp_SEVL := by
        have h : ∀ (c : BitVec 4) (o : BitVec 3),
            (match Hint.kind c o with
            | .call .SystemHintOp_WFE | .call .SystemHintOp_WFI | .call .SystemHintOp_SEVL => true
            | .call _ => false
            | _ => true) = true := by decide
        have h' := h x.CRm x.op2
        rw [hk] at h'
        cases op <;> simp at h' ⊢
      exact eodW_a64EL0 bti (Hint.callP op) t0 h0 hn (by
        simp only [Hint.callP, Prog.run_call, Call.run, UserSysOp.run]
        have he := execute_hints_call_a64EL0 op hop t0 h0 hn
        cases oe : execute_aarch64_instrs_system_hints op t0 with
        | ok v t => rw [oe] at he; simpa only [EStateM.bind, Prog.run_done, A64EL0OK] using he
        | error e t => rw [oe] at he; cases e <;> simpa only [EStateM.bind, A64EL0OK] using he)
    | feat f =>
      simp only [Prog.run_test]
      split
      · exact eodW_a64EL0 bti .done t0 h0 hn ⟨h0, hn⟩
      · exact eodW_a64EL0 bti Hint.skipped t0 h0 hn ⟨Or.inr rfl, h0.2⟩
    | see n =>
      simp only [Prog.run_raise, A64EL0OK]
      exact ⟨Or.inl h0.1, h0.2⟩
    | unalloc =>
      exact eodW_a64EL0 bti Hint.skipped t0 h0 hn ⟨Or.inr rfl, h0.2⟩
  · intro err t hres hisSee
    rw [hdec'] at hres
    unfold Hint.body at hres
    cases hk : Hint.kind x.CRm x.op2 with
    | nop =>
      rw [hk] at hres
      have hns := eodW_noSee bti .done t0 hbti taken (by simp [Prog.run_done, NoSee])
      rw [hres] at hns; exact absurd hisSee (by rw [hns]; decide)
    | call op =>
      rw [hk] at hres
      have hcallNS : NoSee ((Hint.callP op).run t0) := by
        simp only [Hint.callP, Prog.run_call, Call.run, UserSysOp.run]
        have hns0 := noSeeCall op hk
        cases oe : execute_aarch64_instrs_system_hints op t0 with
        | ok v t => simp only [Prog.run_done, NoSee]
        | error e t => rw [oe] at hns0; simpa only [EStateM.bind] using hns0
      have hns := eodW_noSee bti (Hint.callP op) t0 hbti taken hcallNS
      rw [hres] at hns; exact absurd hisSee (by rw [hns]; decide)
    | feat f =>
      rw [hk] at hres
      simp only [Prog.run_test] at hres
      split at hres
      · have hns := eodW_noSee bti .done t0 hbti taken (by simp [Prog.run_done, NoSee])
        rw [hres] at hns; exact absurd hisSee (by rw [hns]; decide)
      · have hns := eodW_noSee bti Hint.skipped t0 hbti taken (by simp [Hint.skipped,
                                                                        Prog.run_raise, NoSee,
                                                                            IsSEE])
        rw [hres] at hns; exact absurd hisSee (by rw [hns]; decide)
    | unalloc =>
      rw [hk] at hres
      have hns := eodW_noSee bti Hint.skipped t0 hbti taken (by simp [Hint.skipped,
                                                                      Prog.run_raise, NoSee, IsSEE])
      rw [hres] at hns; exact absurd hisSee (by rw [hns]; decide)
    | see n =>
      rw [hk] at hres
      simp only [Prog.run_raise] at hres
      injection hres with _ ht
      subst ht
      refine ⟨hhalt0, ?_⟩
      obtain ⟨crm, op2, _⟩ := x
      have hcases : (crm = 0#4 ∧ op2 = 7#3) ∨ (crm = 1#4 ∧ op2 = 0#3) ∨ (crm = 1#4 ∧ op2 = 2#3) ∨
          (crm = 3#4 ∧ op2 = 0#3) ∨ (crm = 3#4 ∧ op2 = 1#3) ∨ (crm = 3#4 ∧ op2 = 2#3) ∨
          (crm = 3#4 ∧ op2 = 3#3) := by
        have h : ∀ (c : BitVec 4) (o : BitVec 3),
            (match Hint.kind c o with | .see _ => true | _ => false) = true →
            (c = 0#4 ∧ o = 7#3) ∨ (c = 1#4 ∧ o = 0#3) ∨ (c = 1#4 ∧ o = 2#3) ∨
            (c = 3#4 ∧ o = 0#3) ∨ (c = 3#4 ∧ o = 1#3) ∨ (c = 3#4 ∧ o = 2#3) ∨
            (c = 3#4 ∧ o = 3#3) := by decide
        exact h crm op2 (by rw [hk])
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                         | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Hint.encode, retry_hint_0_7 _ t0 hsee0]
        exact KAAuto.ArmFull.Functions.decode_xpac_aarch64_instrs_integer_pac_strip_hint () _ h0 hn
      · rw [Hint.encode, retry_hint_1_0 _ t0 hsee0]
        exact KAAuto.ArmFull.Functions.decode_pacia_aarch64_instrs_integer_pac_pacia_hint 0#3 1#4 _
            h0 hn
      · rw [Hint.encode, retry_hint_1_2 _ t0 hsee0]
        exact KAAuto.ArmFull.Functions.decode_pacib_aarch64_instrs_integer_pac_pacib_hint 2#3 1#4 _
            h0 hn
      · rw [Hint.encode, retry_hint_3_0 _ t0 hsee0]
        exact KAAuto.ArmFull.Functions.decode_pacia_aarch64_instrs_integer_pac_pacia_hint 0#3 3#4 _
            h0 hn
      · rw [Hint.encode, retry_hint_3_1 _ t0 hsee0]
        exact KAAuto.ArmFull.Functions.decode_pacia_aarch64_instrs_integer_pac_pacia_hint 1#3 3#4 _
            h0 hn
      · rw [Hint.encode, retry_hint_3_2 _ t0 hsee0]
        exact KAAuto.ArmFull.Functions.decode_pacib_aarch64_instrs_integer_pac_pacib_hint 2#3 3#4 _
            h0 hn
      · rw [Hint.encode, retry_hint_3_3 _ t0 hsee0]
        exact KAAuto.ArmFull.Functions.decode_pacib_aarch64_instrs_integer_pac_pacib_hint 3#3 3#4 _
            h0 hn

theorem hint_btt {real : Type} [SailReal real] (x : Hint.Fields) (s : State)
    (ready : UserReady Hint.form s) (step : StepReady s) (off : Debug.Off s)
    (taken : TakenBtiEdge (bumpState 4018 { s with regs := Register.SEE.set 104 s.regs }))
    (noSeeCall : ∀ op, Hint.kind x.CRm x.op2 = .call op →
      NoSee (execute_aarch64_instrs_system_hints op
          (bumpState 4018 { s with regs := Register.SEE.set 104 s.regs }))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Hint.encode x)) s :=
  keepsBtt_of_a64EL0OK (hint_decodeExecute_a64EL0 x s ready step off taken noSeeCall)

/-! ### 5. MSR immediate (`System.MsrImmediate`, SEE 703 — retries to `xaflag` 1030 or Unallocated)
    -/

theorem msrImmediate_decodeExecute_a64EL0 {real : Type} [SailReal real] (x : MsrImmediate.Fields)
    (s : State)
    (ready : UserReady MsrImmediate.form s) (step : StepReady s) (off : Debug.Off s)
    (noSeeBody : MsrImmediate.routingError x = none →
      NoSee ((do __ArmCertEndOfDecode (); MsrImmediate.body x : SailM Unit)
        { s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs })) :
    A64EL0OK ((__DecodeExecute (real := real) .__A64 (MsrImmediate.encode x) : SailM Unit) s) := by
  have hdec := MsrImmediate.decode_eq real x (BitVec.toNat s.regs._PC) s ready
  let t0 : State := { s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs }
  have h0 : AtEL0 t0 := ⟨step.user.el0, step.btt⟩
  have hn : t0.regs.PSTATE.nRW = 0#1 := step.user.aarch64
  have hsee0 : Register.SEE.get t0.regs = 703 := rfl
  have hhalt0 : haltedAt t0.regs = false := haltedAt_of_off (s := s) off
  refine decodeExecute_a64EL0_of_retry (MsrImmediate.encode x) s off ?_ ?_
  · rw [hdec, ← MsrImmediate.decode_fields x]
    exact KAAuto.ArmFull.Functions.decode_msr_imm_aarch64_instrs_system_register_cpsr x.op2 x.crm
        x.op1 t0 h0 hn
  · intro err t hres hisSee
    rw [hdec] at hres
    unfold MsrImmediate.routedBody at hres
    cases hr : MsrImmediate.routingError x with
    | none =>
      rw [hr] at hres
      dsimp only at hres
      have hns := noSeeBody hr
      rw [hres] at hns
      exact absurd hisSee (by rw [hns]; decide)
    | some msg =>
      rw [hr] at hres
      simp only [ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw] at hres
      injection hres with _ ht
      subst ht
      refine ⟨hhalt0, ?_⟩
      have hsel : x.op1 = 0#3 ∧ (x.op2 = 0#3 ∨ x.op2 = 1#3 ∨ x.op2 = 2#3) := by
        unfold MsrImmediate.routingError at hr
        split at hr
        · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1, Or.inl h.2⟩
        · split at hr
          · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
            exact ⟨h.1, Or.inr (Or.inl h.2)⟩
          · split at hr
            · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact ⟨h.1, Or.inr (Or.inr h.2)⟩
            · cases hr
      rcases x with ⟨⟨op1, crm, op2⟩, _, _⟩
      obtain ⟨rfl, hop2⟩ := hsel
      by_cases hxa : op2 = 1#3 ∧ crm = 0#4
      · rcases hxa with ⟨rfl, rfl⟩
        rw [MsrImmediate.encode, retry_msr_xaflag _ t0 hsee0]
        exact KAAuto.ArmFull.Functions.decode_xaflag_aarch64_instrs_integer_flags_xaflag 0#4 _ h0 hn
      · rw [MsrImmediate.encode, retry_msr_unalloc _ t0 op2 crm hop2 hxa hsee0]
        exact ka_bind (KAAuto.ArmFull.Functions.__ArmCertEndOfDecode ())
            (fun _ => ka_throwUser _) t0 h0 hn

theorem msrImmediate_btt {real : Type} [SailReal real] (x : MsrImmediate.Fields) (s : State)
    (ready : UserReady MsrImmediate.form s) (step : StepReady s) (off : Debug.Off s)
    (noSeeBody : MsrImmediate.routingError x = none →
      NoSee ((do __ArmCertEndOfDecode (); MsrImmediate.body x : SailM Unit)
        { s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs })) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (MsrImmediate.encode x)) s :=
  keepsBtt_of_a64EL0OK (msrImmediate_decodeExecute_a64EL0 x s ready step off noSeeBody)


end IsaWitness.Std.UserView.Decode
end
