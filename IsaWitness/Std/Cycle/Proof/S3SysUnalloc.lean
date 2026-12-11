/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
public import IsaWitness.Std.Cycle.Proof.S3Sys128
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Kit.SysTableCore
import all IsaWitness.Std.Model.SimdAccess

/-! # The unallocated system-register access at EL0 (S1), and the closed 128-bit wrappers

`AArch64_UnallocatedSysRegAccess` at EL0, for both directions, outside the IMPDEF scope (`himp`, signed):
- case A (`unallocA_ps`): CRn 11/15 with op0 00/10. The TIDCP1 block traps (SCTLR_EL1/EL2.TIDCP, ec 24, to EL1, or EL2 under TGE or in host), or the access is Undefined.
- case C (`unallocC_ps`): an ID-space read (op0 11, CRn 0). The feature-space trap goes to EL2 (EL2 enabled, AArch64, TGE) or EL1, with ec 0x18 (FEAT_IDST) or 0. Outside the feature space the access is Undefined. The EL3 arm of that path is guarded by PSTATE.EL == EL3, so it is unreachable at EL0.
- otherwise (`Decode.unallocatedSysRegAccess_ordinary`): Undefined.

`unallocAny_ps` combines the three cases. It closes the `hU` premise of the 128-bit wrappers (`sysRegRead128_closed`, `sysRegWrite128_closed`, `sysInstr128_closed`).

Proof method: one evaluation loop (`ua_eval`). It does the following:
- rewrites with run facts for EL2Enabled, IsInHost and ELUsingAArch32 EL2, stated for every state with the start's registers;
- applies simp;
- splits lazily on the named control bits, and on any remaining closed `if` (`ua_byIte`).

Leaves close by `undef_leaf` (draw bumps keep registers, memory and tags) or `trap_eq` / `trap_ok`. Those two give `AArch64_SystemAccessTrap`'s equation and admissibility, naming the trap's end state with `Classical.epsilon`, so no new def is needed. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Cycle.Proof.SysOpsW
set_option autoImplicit false
-- `el2Sites`/`hostSites` stay folded: unfolding them on symbolic registers (`hasEL2` → `featureAt` on the
-- feature vector) dominated `unallocC_ps` (75k unfolds), while every proof here only uses `bumpsState_regs`.
attribute [local irreducible] IsaWitness.Std.SimdAccess.el2Sites IsaWitness.Std.SimdAccess.hostSites
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

public section

variable {W : Footprint} {sX : State}

theorem bump_mem' (n : Nat) (s : State) : (bumpState n s).mem = s.mem := rfl
theorem bump_tags' (n : Nat) (s : State) : (bumpState n s).tags = s.tags := rfl
theorem bumps_mem' (ks : List Nat) (s : State) : (BtiStep.bumpsState ks s).mem = s.mem := (bumpsState_mem_tags ks s).1
theorem bumps_tags' (ks : List Nat) (s : State) : (BtiStep.bumpsState ks s).tags = s.tags := (bumpsState_mem_tags ks s).2

theorem elK_mt (el : BitVec 2) (sec : Bool) (s : State) : (elK el sec s).2.mem = s.mem ∧ (elK el sec s).2.tags = s.tags := by
  unfold elK; dsimp only; repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem isSecureBelowEL3_mt (s : State) :
    (isSecureBelowEL3 s).2.mem = s.mem ∧ (isSecureBelowEL3 s).2.tags = s.tags := by
  unfold isSecureBelowEL3; repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem elUsing_mem' (el : BitVec 2) (s : State) : (elUsing el s).2.mem = s.mem :=
  (elK_mt _ _ _).1.trans (isSecureBelowEL3_mt s).1
theorem elUsing_tags' (el : BitVec 2) (s : State) : (elUsing el s).2.tags = s.tags :=
  (elK_mt _ _ _).2.trans (isSecureBelowEL3_mt s).2

theorem encNeT16_of_strong {u : State} (h : ExecInvW W sX u) : u.regs.__ThisInstrEnc ≠ .__T16 := by
  have hA64 := (execW_iff.1 (execInv_iff.1 (execInvW_iff.1 h).1).1).2.1.2
  rw [thisInstrA64_iff.1 hA64]
  intro hEq; cases hEq

theorem sailThrow_run {α : Type} (e : exception) (u : State) :
    (sailThrow e : SailM α) u = .error (.User e) u := rfl

/-- A system-access trap at a strong state: its result, as an equation, and its admissibility. -/
theorem trap_leaf (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) {u : State} (h : ExecInvW W sX u)
    (target : BitVec 2) (ec : Int) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24)
    (hT : target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled u).1 = true)) :
    ∃ tE, AArch64_SystemAccessTrap target ec u = .error (.User (.Error_ExceptionTaken ())) tE ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
        (.error (.User (.Error_ExceptionTaken ())) tE : EStateM.Result (Sail.Error exception) State Unit) := by
  have hr := systemAccessTrap_runOK2 hW ha64 h target ec hEc hT
  have hEW := (execInv_iff.1 (execInvW_iff.1 h).1).1
  obtain ⟨tE, -, hrun, -⟩ :=
    systemAccessTrap_call_from_s target ec u hEW.1 hEW.2.1.1 (encNeT16_of_strong h) hEc hT
  rw [hrun] at hr
  exact ⟨tE, hrun, hr⟩


/-- The trap's end state, named through `Classical.epsilon` (no new def). -/
theorem trap_eq (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (target : BitVec 2) (ec : Int) (u : State)
    (h : ExecInvW W sX u) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24)
    (hT : target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled u).1 = true)) :
    AArch64_SystemAccessTrap target ec u = .error (.User (.Error_ExceptionTaken ()))
      (Classical.epsilon fun tE => AArch64_SystemAccessTrap target ec u = .error (.User (.Error_ExceptionTaken ())) tE) := by
  obtain ⟨tE, he, -⟩ := trap_leaf hW ha64 h target ec hEc hT
  exact Classical.epsilon_spec (p := fun tE => AArch64_SystemAccessTrap target ec u = .error (.User (.Error_ExceptionTaken ())) tE) ⟨tE, he⟩

theorem trap_ok (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (target : BitVec 2) (ec : Int) (u : State)
    (h : ExecInvW W sX u) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24)
    (hT : target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled u).1 = true)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (.error (.User (.Error_ExceptionTaken ()))
        (Classical.epsilon fun tE => AArch64_SystemAccessTrap target ec u = .error (.User (.Error_ExceptionTaken ())) tE) :
        EStateM.Result (Sail.Error exception) State Unit) := by
  obtain ⟨tE, he, hr⟩ := trap_leaf hW ha64 h target ec hEc hT
  have e2 := he.symm.trans (trap_eq hW ha64 target ec u h hEc hT)
  injection e2 with _ e3
  rw [← e3]; exact hr

/-- `Error_Undefined` at a state with the start's registers, memory and tags. -/
theorem undef_leaf {s u : State} (hs : ExecInvW W sX s) (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (ht : u.tags = s.tags) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (.error (.User (.Error_Undefined ())) u : EStateM.Result (Sail.Error exception) State Unit) := by
  refine ⟨by simp [AllowedExc, IsUNDEFINED], ?_⟩
  simp only [IsExceptionTaken, Bool.false_eq_true, ↓reduceIte]
  exact execW_same hr hm ht hs.1.1

set_option hygiene false in
/-- `ua_simp` with every local hypothesis (the split facts). -/
local macro "ua_simp" : tactic => `(tactic| simp only [*, ArmFull.SailME.run, PreSail.PreSailME.run,
      liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.bindCont,
      ExceptT.run, ExceptT.mk, bind, EStateM.bind, Functor.map, EStateM.map, pure,
      EStateM.pure, ExceptT.pure, PreSail.readReg_apply, sailThrow_run, occLabel_run, EL0, EL1, EL2, EL3,
      HaveIDSExt, HaveFeatTIDCP1, feature_run, bump_regs, BtiStep.bumpsState_regs, elUsing_regs, BitVec.reduceBEq,
      Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_true, Bool.false_or,
      Bool.or_false, Bool.false_eq_true, Bool.true_eq, Bool.not_true, Bool.not_false, ↓reduceIte])

/-- The regs side goal of a regs-generic run fact. -/
local macro "ua_regs" : tactic => `(tactic| first | rfl | simp only [bump_regs, BtiStep.bumpsState_regs, elUsing_regs])

open Lean Elab Tactic Meta in
/-- `by_cases` on the outermost `if` of the goal whose condition is closed (no bound variables). -/
local elab "ua_byIte" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some e := tgt.find? (fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars)
    | throwError "ua_byIte: no closed if"
  let c ← Term.exprToSyntax (e.getArg! 1)
  evalTactic (← `(tactic| by_cases hIte : $c))

set_option hygiene false in
/-- The evaluation loop: queries at bumped states, simp, lazy splits on closed conditions. -/
local macro "ua_eval" : tactic => `(tactic| repeat' (first
    | (rw [hostG]; rotate_left; ua_regs)
    | (rw [el2G]; rotate_left; ua_regs)
    | (rw [elU]; rotate_left; ua_regs)
    | ua_simp
    | (cases hF : featureAt s.regs .FEAT_TIDCP1 <;> ua_simp)
    | (cases hH : hostAt s.regs <;> ua_simp)
    | (cases hE : el2At s.regs <;> ua_simp)
    | (cases hT1 : (_get_SCTLR_EL1_Type_TIDCP (Register.SCTLR_EL1.get s.regs) == 1#1) <;> ua_simp)
    | (cases hT2 : (_get_SCTLR_EL2_Type_TIDCP (Register.SCTLR_EL2.get s.regs) == 1#1) <;> ua_simp)
    | (cases hG : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) <;> ua_simp)
    | (cases hC : (_get_HCR_EL2_Type_TIDCP (Register.HCR_EL2.get s.regs) == 1#1) <;> ua_simp)
    | (cases hI : featureAt s.regs .FEAT_IDST <;> ua_simp)
    | (ua_byIte <;> ua_simp)))

set_option hygiene false in
/-- Frame side goals (registers, memory, tags of a bumped state). -/
local macro "ua_frame" : tactic => `(tactic| simp only [bump_regs, BtiStep.bumpsState_regs, bumps_mem', bumps_tags',
  bump_mem', bump_tags', elUsing_regs, elUsing_mem', elUsing_tags'])

set_option hygiene false in
/-- Leaves: `Error_Undefined`, or a trap (EL1, or EL2 with EL2 enabled) whose matches then collapse. -/
local macro "ua_leaf" : tactic => `(tactic| first
    | (refine undef_leaf hs ?_ ?_ ?_ <;> ua_frame)
    | (rw [trap_eq hW ha64]
       · simp only []
         apply trap_ok hW ha64
         · exact execInvW_same (by ua_frame) (by ua_frame) (by ua_frame) hs
         · decide
         · first | exact Or.inl rfl | exact Or.inr ⟨rfl, by rw [el2Val _ (by ua_frame)]; simp_all [hostAt]⟩
       · exact execInvW_same (by ua_frame) (by ua_frame) (by ua_frame) hs
       · decide
       · first | exact Or.inl rfl | exact Or.inr ⟨rfl, by rw [el2Val _ (by ua_frame)]; simp_all [hostAt]⟩))

set_option maxHeartbeats 3000000 in
/-- Case A: CRn 11/15 with `op0` 00/10 (the IMPDEF scope's complement there): only the TIDCP1 block can trap. -/
theorem unallocA_ps (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (read : Bool) (t : Int)
    (hc : crn = 11#4 ∨ crn = 15#4) (ho : op0 = 0#2 ∨ op0 = 2#2) :
    Ps W sX (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm read t) := fun s hs => by
  have user := userCtx_of_strong hs.1.1
  have h32 := user.noAArch32Above
  have h64 := user.aa64el0
  have lvlG : (Register.PSTATE.get s.regs).EL = 0#2 := user.el0
  obtain ⟨b, hb⟩ := undef_pure .bool trivial (nextLabel 2888 s) (bumpState 2888 s)
  simp only [Undef.run] at hb
  have el2G : ∀ u : State, u.regs = s.regs →
      EL2Enabled () u = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) u) := fun u hu => by
    have := el2Query_run u (hu ▸ h32) (hu ▸ h64); rwa [hu] at this
  have hostG : ∀ u : State, u.regs = s.regs →
      IsInHost () u = .ok (hostAt s.regs) (BtiStep.bumpsState (hostSites s.regs) u) := fun u hu => by
    have := isInHost_run u (hu ▸ user.el0) (hu ▸ h32) (hu ▸ h64); rwa [hu] at this
  have elU : ∀ u : State, u.regs = s.regs → ELUsingAArch32 (2#2) u = .ok false (elUsing EL2 u).2 := fun u hu => by
    rw [show (2#2 : BitVec 2) = EL2 from rfl, elUsing_run EL2 u (by decide), elUsing_false EL2 u (hu ▸ h32) (by decide)]
  have hmask : ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb crn 3 3) == 1#1) &&
      (Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb crn 1 0) == 3#2)) = true := by
    rcases hc with rfl | rfl <;> decide
  have h3 : (op0 == 3#2) = false := by rcases ho with rfl | rfl <;> decide
  have h13 : (op0 == 1#2 || op0 == 3#2) = false := by rcases ho with rfl | rfl <;> decide
  have h1 : (op0 == 1#2) = false := by rcases ho with rfl | rfl <;> decide
  have opCast : ∀ o : BitVec 2, Sail.BitVec.castWidth (m := 2) (Sail.BitVec.slice o 0 2) = o := by decide
  have crnCast : ∀ n : BitVec 4, Sail.BitVec.castWidth (m := 4) (Sail.BitVec.slice n 0 4) = n := by decide
  have el2Val : ∀ u : State, u.regs = s.regs → (el2Enabled u).1 = el2At s.regs := fun u hu => by
    have e := (el2Enabled_run u).symm.trans (el2G u hu)
    injection e
  show RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm read t s)
  unfold AArch64_UnallocatedSysRegAccess
  ua_eval
  all_goals ua_leaf

set_option maxHeartbeats 8000000 in
/-- Case C: an ID-space read (`op0 = 11`, CRn 0): the feature-space trap (EL2 under TGE, else EL1), or Undefined. -/
theorem unallocC_ps (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (ho : op0 = 3#2) (hc : crn = 0#4) :
    Ps W sX (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm true t) := fun s hs => by
  have user := userCtx_of_strong hs.1.1
  have h32 := user.noAArch32Above
  have h64 := user.aa64el0
  have lvlG : (Register.PSTATE.get s.regs).EL = 0#2 := user.el0
  obtain ⟨b, hb⟩ := undef_pure .bool trivial (nextLabel 2888 s) (bumpState 2888 s)
  simp only [Undef.run] at hb
  have el2G : ∀ u : State, u.regs = s.regs →
      EL2Enabled () u = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) u) := fun u hu => by
    have := el2Query_run u (hu ▸ h32) (hu ▸ h64); rwa [hu] at this
  have hostG : ∀ u : State, u.regs = s.regs →
      IsInHost () u = .ok (hostAt s.regs) (BtiStep.bumpsState (hostSites s.regs) u) := fun u hu => by
    have := isInHost_run u (hu ▸ user.el0) (hu ▸ h32) (hu ▸ h64); rwa [hu] at this
  have elU : ∀ u : State, u.regs = s.regs → ELUsingAArch32 (2#2) u = .ok false (elUsing EL2 u).2 := fun u hu => by
    rw [show (2#2 : BitVec 2) = EL2 from rfl, elUsing_run EL2 u (by decide), elUsing_false EL2 u (hu ▸ h32) (by decide)]
  have hmask : ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb crn 3 3) == 1#1) &&
      (Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb crn 1 0) == 3#2)) = false := by subst hc; decide
  have h3 : (op0 == 3#2) = true := by subst ho; decide
  have h1 : (op0 == 1#2) = false := by subst ho; decide
  have h0 : (crn == 0#4) = true := by subst hc; decide
  have hcrn : (crn == 11#4 || crn == 15#4) = false := by subst hc; decide
  have opCast : ∀ o : BitVec 2, Sail.BitVec.castWidth (m := 2) (Sail.BitVec.slice o 0 2) = o := by decide
  have crnCast : ∀ n : BitVec 4, Sail.BitVec.castWidth (m := 4) (Sail.BitVec.slice n 0 4) = n := by decide
  have el2Val : ∀ u : State, u.regs = s.regs → (el2Enabled u).1 = el2At s.regs := fun u hu => by
    have e := (el2Enabled_run u).symm.trans (el2G u hu)
    injection e
  show RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm true t s)
  unfold AArch64_UnallocatedSysRegAccess
  ua_eval
  all_goals ua_leaf

/-- **The unallocated system-register access at EL0, any direction**, outside the IMPDEF scope (`himp`):
CRn 11/15 (op0 00/10) is case A, an ID-space read is case C, everything else is the ordinary Undefined end. -/
theorem unallocAny_ps (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (read : Bool) (t : Int)
    (himp : ((op0 == 0b01#2 || op0 == 0b11#2) && (crn == 0b1011#4 || crn == 0b1111#4)) = false) :
    Ps W sX (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm read t) := by
  by_cases hc : crn = 11#4 ∨ crn = 15#4
  · have ho : op0 = 0#2 ∨ op0 = 2#2 := by
      rcases hc with rfl | rfl <;> revert himp <;> revert op0 <;> decide
    exact unallocA_ps hW ha64 op0 op1 crn op2 crm read t hc ho
  · have h11 : crn ≠ 11#4 := fun h => hc (Or.inl h)
    have h15 : crn ≠ 15#4 := fun h => hc (Or.inr h)
    by_cases hid : read = true ∧ op0 = 3#2 ∧ crn = 0#4
    · obtain ⟨rfl, ho, hc0⟩ := hid
      exact unallocC_ps hW ha64 op0 op1 crn op2 crm t ho hc0
    · have noId : read = false ∨ op0 ≠ 3#2 ∨ crn ≠ 0#4 := by
        cases read
        · exact Or.inl rfl
        · by_cases h3 : op0 = 3#2
          · exact Or.inr (Or.inr fun h0 => hid ⟨rfl, h3, h0⟩)
          · exact Or.inr (Or.inl h3)
      intro s hs
      show RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm read t s)
      rw [Decode.unallocatedSysRegAccess_ordinary read op0 op1 op2 crn crm t s (userCtx_of_strong hs.1.1) noId h11 h15]
      exact undef_leaf hs (by ua_frame) (by ua_frame) (by ua_frame)

/-- **`AArch64_SysRegRead128` (MRRS) at EL0, closed**: the unallocated fallback by `unallocAny_ps`. -/
theorem sysRegRead128_closed (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (op0 op1 crn crm op2 t t2 : Int)
    (himp : ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
      (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false) :
    Ps W sX (AArch64_SysRegRead128 op0 op1 crn crm op2 t t2) :=
  sysRegRead128_ps op0 op1 crn crm op2 t t2 himp (unallocAny_ps hW ha64 _ _ _ _ _ true t himp)

/-- **`AArch64_SysRegWrite128` (MSRR) at EL0, closed**. -/
theorem sysRegWrite128_closed (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (op0 op1 crn crm op2 t t2 : Int)
    (himp : ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
      (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false) :
    Ps W sX (AArch64_SysRegWrite128 op0 op1 crn crm op2 t t2) :=
  sysRegWrite128_ps op0 op1 crn crm op2 t t2 himp (unallocAny_ps hW ha64 _ _ _ _ _ false t himp)

/-- **`AArch64_SysInstr128` (SYSP) at EL0, closed for every `op0`**. -/
theorem sysInstr128_closed (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (op0 op1 crn crm op2 t t2 : Int)
    (himp : ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
      (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false) :
    Ps W sX (AArch64_SysInstr128 op0 op1 crn crm op2 t t2) :=
  sysInstr128_ps op0 op1 crn crm op2 t t2 himp (unallocAny_ps hW ha64 _ _ _ _ _ false t himp)

end

end IsaWitness.Std.Cycle.Proof.SysOpsW

