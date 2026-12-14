/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls.Sys128
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Base
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.UnallocatedSystemWrite

@[expose] public noncomputable section
variable [IsaWitness.ModelIface.Step.StepFacts]

/-! # Unallocated system-register access at EL0, and closed 128-bit wrappers (D1029) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls
set_option autoImplicit false
attribute [local irreducible] IsaWitness.Std.SimdAccess.el2Sites IsaWitness.Std.SimdAccess.hostSites
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {W : Footprint} {sX : State} {Iw E : State → Prop}

private theorem bump_mem' (n : Nat) (s : State) : (bumpState n s).mem = s.mem := rfl
private theorem bump_tags' (n : Nat) (s : State) : (bumpState n s).tags = s.tags := rfl

private theorem bumps_mt (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).mem = s.mem ∧ (BtiStep.bumpsState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

private theorem bumps_mem' (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).mem = s.mem := (bumps_mt ks s).1
private theorem bumps_tags' (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).tags = s.tags := (bumps_mt ks s).2

private theorem elK_mt (el : BitVec 2) (sec : Bool) (s : State) :
    (elK el sec s).2.mem = s.mem ∧ (elK el sec s).2.tags = s.tags := by
  unfold elK; dsimp only; repeat' split
  all_goals exact ⟨rfl, rfl⟩

private theorem isSecureBelowEL3_mt (s : State) :
    (isSecureBelowEL3 s).2.mem = s.mem ∧ (isSecureBelowEL3 s).2.tags = s.tags := by
  unfold isSecureBelowEL3; repeat' split
  all_goals exact ⟨rfl, rfl⟩

private theorem elUsing_mem' (el : BitVec 2) (s : State) :
    (elUsing el s).2.mem = s.mem := (elK_mt _ _ _).1.trans (isSecureBelowEL3_mt s).1
private theorem elUsing_tags' (el : BitVec 2) (s : State) :
    (elUsing el s).2.tags = s.tags := (elK_mt _ _ _).2.trans (isSecureBelowEL3_mt s).2

private theorem sailThrow_run {α : Type} (e : exception) (u : State) :
    (sailThrow e : SailM α) u = .error (.User e) u := rfl

/-- Trap handler premise for `AArch64_SystemAccessTrap` with `ec ∈ {0, 24}`. -/
abbrev Trap024OK (W : Footprint) (sX : State) (E : State → Prop) : Prop :=
  ∀ v target ec, ExecInvW W sX v → (ec = 0 ∨ ec = 24) →
    (target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) →
    ∃ final, AArch64_SystemAccessTrap target ec v =
      .error (.User (.Error_ExceptionTaken ())) final ∧ E final

private theorem trap_eq (hTrap : Trap024OK W sX E) (target : BitVec 2) (ec : Int) (u : State)
    (h : ExecInvW W sX u) (hEc : ec = 0 ∨ ec = 24)
    (hT : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) :
    AArch64_SystemAccessTrap target ec u = .error (.User (.Error_ExceptionTaken ()))
      (Classical.epsilon fun tE => AArch64_SystemAccessTrap target ec u =
        .error (.User (.Error_ExceptionTaken ())) tE) := by
  obtain ⟨tE, he, -⟩ := hTrap u target ec h hEc hT
  exact Classical.epsilon_spec
    (p := fun tE => AArch64_SystemAccessTrap target ec u =
      .error (.User (.Error_ExceptionTaken ())) tE) ⟨tE, he⟩

private theorem trap_ok (hTrap : Trap024OK W sX E) (target : BitVec 2) (ec : Int) (u : State)
    (h : ExecInvW W sX u) (hEc : ec = 0 ∨ ec = 24)
    (hT : target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) :
    StepOK (ExecInvW W sX) Iw E
      (.error (.User (.Error_ExceptionTaken ()))
        (Classical.epsilon fun tE => AArch64_SystemAccessTrap target ec u =
          .error (.User (.Error_ExceptionTaken ())) tE) :
        EStateM.Result (Sail.Error exception) State Unit) := by
  obtain ⟨tE, he, hE⟩ := hTrap u target ec h hEc hT
  have e2 := he.symm.trans (trap_eq hTrap target ec u h hEc hT)
  injection e2 with _ e3
  rw [← e3]
  exact ⟨by decide, by simpa [IsExceptionTaken] using hE⟩

private theorem undef_leaf (hIw : ∀ v, ExecInvW W sX v → Iw v) {s u : State}
    (hs : ExecInvW W sX s) (hr : u.regs = s.regs) (hm : u.mem = s.mem) (ht : u.tags = s.tags) :
    StepOK (ExecInvW W sX) Iw E
      (.error (.User (.Error_Undefined ())) u :
        EStateM.Result (Sail.Error exception) State Unit) := by
  exact ⟨by decide, by simpa [IsExceptionTaken] using hIw u (sI_same s u hr hm ht hs)⟩

set_option hygiene false in
local macro "ua_simp" : tactic => `(tactic| simp only [*, ArmFull.SailME.run, PreSail.PreSailME.run,
      liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.bindCont,
      ExceptT.run, ExceptT.mk, bind, EStateM.bind, Functor.map, EStateM.map, pure,
      EStateM.pure, ExceptT.pure, PreSail.readReg_apply, sailThrow_run, occLabel_run,
      EL0, EL1, EL2, EL3, HaveIDSExt, HaveFeatTIDCP1, feature_run, bump_regs,
      BtiStep.bumpsState_regs, elUsing_regs, BitVec.reduceBEq,
      Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_true, Bool.false_or,
      Bool.or_false, Bool.false_eq_true, Bool.true_eq, Bool.not_true, Bool.not_false, ↓reduceIte])

local macro "ua_regs" : tactic => `(tactic| first
    | rfl
    | simp only [bump_regs, BtiStep.bumpsState_regs, elUsing_regs])

open Lean Elab Tactic Meta in
local elab "ua_byIte" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some e := tgt.find? (fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars)
    | throwError "ua_byIte: no closed if"
  let c ← Term.exprToSyntax (e.getArg! 1)
  evalTactic (← `(tactic| by_cases hIte : $c))

set_option hygiene false in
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
local macro "ua_frame" : tactic => `(tactic| simp only [bump_regs, BtiStep.bumpsState_regs,
  bumps_mem', bumps_tags', bump_mem', bump_tags', elUsing_regs, elUsing_mem', elUsing_tags'])

set_option hygiene false in
local macro "ua_leaf" : tactic => `(tactic| first
    | (refine undef_leaf hIw hs ?_ ?_ ?_ <;> ua_frame)
    | (rw [trap_eq hTrap]
       · simp only []
         apply trap_ok hTrap
         · exact sI_same s _ (by ua_frame) (by ua_frame) (by ua_frame) hs
         · decide
         · first | exact Or.inl rfl
                 | exact Or.inr ⟨rfl, by rw [← hEl2sX]; simp_all [hostAt]⟩
       · exact sI_same s _ (by ua_frame) (by ua_frame) (by ua_frame) hs
       · decide
       · first | exact Or.inl rfl
               | exact Or.inr ⟨rfl, by rw [← hEl2sX]; simp_all [hostAt]⟩))

set_option maxHeartbeats 3000000 in
theorem unallocA_ps (hIw : ∀ v, ExecInvW W sX v → Iw v) (hTrap : Trap024OK W sX E)
    (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (read : Bool) (t : Int)
    (hc : crn = 11#4 ∨ crn = 15#4) (ho : op0 = 0#2 ∨ op0 = 2#2) :
    Ps W sX Iw E (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm read t) := fun s hs => by
  have user := hs.1.1.1.1.user
  have h32 := user.noAArch32Above
  have h64 := user.aa64el0
  have lvlG : (Register.PSTATE.get s.regs).EL = 0#2 := user.el0
  have hEl2sX : SimdAccess.el2At s.regs = SimdAccess.el2At sX.regs := el2At_of_execInvW hs
  obtain ⟨b, hb⟩ := undef_pure .bool trivial (nextLabel 2888 s) (bumpState 2888 s)
  simp only [Undef.run] at hb
  have el2G : ∀ u : State, u.regs = s.regs →
      EL2Enabled () u = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) u) :=
    fun u hu => by
    have := el2Query_run u (hu ▸ h32) (hu ▸ h64); rwa [hu] at this
  have hostG : ∀ u : State, u.regs = s.regs →
      IsInHost () u = .ok (hostAt s.regs) (BtiStep.bumpsState (hostSites s.regs) u) :=
    fun u hu => by
    have := isInHost_run u (hu ▸ user.el0) (hu ▸ h32) (hu ▸ h64); rwa [hu] at this
  have elU : ∀ u : State, u.regs = s.regs →
      ELUsingAArch32 (2#2) u = .ok false (elUsing EL2 u).2 := fun u hu => by
    rw [show (2#2 : BitVec 2) = EL2 from rfl, elUsing_run EL2 u (by decide),
      elUsing_false EL2 u (hu ▸ h32) (by decide)]
  have hmask : ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb crn 3 3) == 1#1) &&
      (Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb crn 1 0) == 3#2)) = true := by
    rcases hc with rfl | rfl <;> decide
  have h3 : (op0 == 3#2) = false := by rcases ho with rfl | rfl <;> decide
  have h13 : (op0 == 1#2 || op0 == 3#2) = false := by rcases ho with rfl | rfl <;> decide
  have h1 : (op0 == 1#2) = false := by rcases ho with rfl | rfl <;> decide
  have opCast : ∀ o : BitVec 2, Sail.BitVec.castWidth (m := 2) (Sail.BitVec.slice o 0 2) = o := by
    decide
  have crnCast : ∀ n : BitVec 4, Sail.BitVec.castWidth (m := 4) (Sail.BitVec.slice n 0 4) = n := by
    decide
  show StepOK (ExecInvW W sX) Iw E
    (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm read t s)
  unfold AArch64_UnallocatedSysRegAccess
  ua_eval
  all_goals ua_leaf

set_option maxHeartbeats 3000000 in
theorem unallocC_ps (hIw : ∀ v, ExecInvW W sX v → Iw v) (hTrap : Trap024OK W sX E)
    (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (ho : op0 = 3#2) (hc : crn = 0#4) :
    Ps W sX Iw E (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm true t) := fun s hs => by
  have user := hs.1.1.1.1.user
  have h32 := user.noAArch32Above
  have h64 := user.aa64el0
  have lvlG : (Register.PSTATE.get s.regs).EL = 0#2 := user.el0
  have hEl2sX : SimdAccess.el2At s.regs = SimdAccess.el2At sX.regs := el2At_of_execInvW hs
  obtain ⟨b, hb⟩ := undef_pure .bool trivial (nextLabel 2888 s) (bumpState 2888 s)
  simp only [Undef.run] at hb
  have el2G : ∀ u : State, u.regs = s.regs →
      EL2Enabled () u = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) u) :=
    fun u hu => by
    have := el2Query_run u (hu ▸ h32) (hu ▸ h64); rwa [hu] at this
  have hostG : ∀ u : State, u.regs = s.regs →
      IsInHost () u = .ok (hostAt s.regs) (BtiStep.bumpsState (hostSites s.regs) u) :=
    fun u hu => by
    have := isInHost_run u (hu ▸ user.el0) (hu ▸ h32) (hu ▸ h64); rwa [hu] at this
  have elU : ∀ u : State, u.regs = s.regs →
      ELUsingAArch32 (2#2) u = .ok false (elUsing EL2 u).2 := fun u hu => by
    rw [show (2#2 : BitVec 2) = EL2 from rfl, elUsing_run EL2 u (by decide),
      elUsing_false EL2 u (hu ▸ h32) (by decide)]
  have hmask : ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb crn 3 3) == 1#1) &&
      (Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb crn 1 0) == 3#2)) = false := by
    subst hc; decide
  have h3 : (op0 == 3#2) = true := by subst ho; decide
  have h1 : (op0 == 1#2) = false := by subst ho; decide
  have h0 : (crn == 0#4) = true := by subst hc; decide
  have hcrn : (crn == 11#4 || crn == 15#4) = false := by subst hc; decide
  have opCast : ∀ o : BitVec 2, Sail.BitVec.castWidth (m := 2) (Sail.BitVec.slice o 0 2) = o := by
    decide
  have crnCast : ∀ n : BitVec 4, Sail.BitVec.castWidth (m := 4) (Sail.BitVec.slice n 0 4) = n := by
    decide
  show StepOK (ExecInvW W sX) Iw E
    (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm true t s)
  unfold AArch64_UnallocatedSysRegAccess
  ua_eval
  all_goals ua_leaf

theorem unallocAny_ps (hIw : ∀ v, ExecInvW W sX v → Iw v) (hTrap : Trap024OK W sX E)
    (op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (read : Bool) (t : Int)
    (himp : ((op0 == 0b01#2 || op0 == 0b11#2) &&
      (crn == 0b1011#4 || crn == 0b1111#4)) = false) :
    Ps W sX Iw E (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm read t) := by
  by_cases hc : crn = 11#4 ∨ crn = 15#4
  · have ho : op0 = 0#2 ∨ op0 = 2#2 := by
      rcases hc with rfl | rfl <;> revert himp <;> revert op0 <;> decide
    exact unallocA_ps hIw hTrap op0 op1 crn op2 crm read t hc ho
  · have h11 : crn ≠ 11#4 := fun h => hc (Or.inl h)
    have h15 : crn ≠ 15#4 := fun h => hc (Or.inr h)
    by_cases hid : read = true ∧ op0 = 3#2 ∧ crn = 0#4
    · obtain ⟨rfl, ho, hc0⟩ := hid
      exact unallocC_ps hIw hTrap op0 op1 crn op2 crm t ho hc0
    · have noId : read = false ∨ op0 ≠ 3#2 ∨ crn ≠ 0#4 := by
        cases read
        · exact Or.inl rfl
        · by_cases h3 : op0 = 3#2
          · exact Or.inr (Or.inr fun h0 => hid ⟨rfl, h3, h0⟩)
          · exact Or.inr (Or.inl h3)
      intro s hs
      show StepOK (ExecInvW W sX) Iw E
        (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm read t s)
      rw [Decode.unallocatedSysRegAccess_ordinary read op0 op1 op2 crn crm t s
        hs.1.1.1.1.user noId h11 h15]
      exact undef_leaf hIw hs (by ua_frame) (by ua_frame) (by ua_frame)

theorem sysRegRead128_closed (hIw : ∀ v, ExecInvW W sX v → Iw v) (hTrap : Trap024OK W sX E)
    (op0 op1 crn crm op2 t t2 : Int)
    (himp : ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
      (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false) :
    Ps W sX Iw E (AArch64_SysRegRead128 op0 op1 crn crm op2 t t2) :=
  sysRegRead128_ps hIw op0 op1 crn crm op2 t t2 himp
    (unallocAny_ps hIw hTrap _ _ _ _ _ true t himp)

theorem sysRegWrite128_closed (hIw : ∀ v, ExecInvW W sX v → Iw v) (hTrap : Trap024OK W sX E)
    (op0 op1 crn crm op2 t t2 : Int)
    (himp : ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
      (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false) :
    Ps W sX Iw E (AArch64_SysRegWrite128 op0 op1 crn crm op2 t t2) :=
  sysRegWrite128_ps hIw op0 op1 crn crm op2 t t2 himp
    (unallocAny_ps hIw hTrap _ _ _ _ _ false t himp)

theorem sysInstr128_closed (hIw : ∀ v, ExecInvW W sX v → Iw v) (hTrap : Trap024OK W sX E)
    (op0 op1 crn crm op2 t t2 : Int)
    (himp : ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
      (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false) :
    Ps W sX Iw E (AArch64_SysInstr128 op0 op1 crn crm op2 t t2) :=
  sysInstr128_ps hIw op0 op1 crn crm op2 t t2 himp
    (unallocAny_ps hIw hTrap _ _ _ _ _ false t himp)

end IsaWitness.ModelIface.Step.Cycle.Internal.S3SysCalls
