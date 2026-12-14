/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6SysReg.WrapReadPmu
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead00
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead05
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead06
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead07
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead12
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead13
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead14
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead18
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead19
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception
open IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.SysReg.Projected
open IsaWitness.ModelIface.Step.SysReg.Projected.WrapWrite

namespace IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [h03A : IsaWitness.ModelIface.Step.S3SysRegW.Facts03A]
  [h03B : IsaWitness.ModelIface.Step.S3SysRegW.Facts03B]

/-! ## Concrete `ReadPostNoOk` encodings (21 EL1+/EL2+/EL3+/DBGDTR encodings) -/

def ReadPostNoOk (op0 op1 crn crm op2 : Int) : Prop :=
  (op0 = 3 ∧ crn = 10 ∧ crm = 5 ∧ op2 = 0 ∧ (op1 = 0 ∨ op1 = 4 ∨ op1 = 5)) ∨
  (op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 10 ∧ op2 = 7) ∨
  (op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 14 ∧ (op2 = 1 ∨ op2 = 2)) ∨
  (op0 = 2 ∧ (op1 = 0 ∨ op1 = 1) ∧ crn = 7 ∧ (crm = 8 ∨ crm = 9) ∧ op2 = 6) ∨
  (op0 = 3 ∧ op1 = 0 ∧ crn = 12 ∧ crm = 1 ∧ op2 = 0) ∨
  (op0 = 3 ∧ op1 = 1 ∧ crn = 0 ∧ crm = 0 ∧ (op2 = 0 ∨ op2 = 2)) ∨
  (op0 = 3 ∧ op1 = 0 ∧ crn = 5 ∧ crm = 4 ∧ op2 = 0) ∨
  (op0 = 2 ∧ op1 = 0 ∧ crn = 7 ∧ crm = 14 ∧ op2 = 6) ∨
  (op0 = 2 ∧ op1 = 3 ∧ crn = 0 ∧ (crm = 4 ∨ crm = 5) ∧ op2 = 0) ∨
  (op0 = 3 ∧ op1 = 4 ∧ crn = 12 ∧ crm = 11 ∧ op2 = 7) ∨
  (op0 = 3 ∧ op1 = 0 ∧ crn = 4 ∧ crm = 6 ∧ op2 = 0) ∨
  (op0 = 3 ∧ op1 = 4 ∧ crn = 1 ∧ crm = 1 ∧ op2 = 0) ∨
  (op0 = 3 ∧ op1 = 6 ∧ crn = 12 ∧ crm = 0 ∧ op2 = 2)

theorem noOk_of_el0_undef_bump {W : Footprint} {sX : State} {E : State → Prop} {m : SailM Unit}
    (h : ∀ s, s.regs.PSTATE.EL = EL0 →
      ∃ t, m s = .error (.User (.Error_Undefined ())) t ∧
        t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) :
    GTNoOk W sX E m := by
  intro s hs
  obtain ⟨t, hrun, hr, hm, ht⟩ := h s hs.1.1.1.1.user.el0
  rw [hrun]
  refine ⟨by decide, ?_⟩
  simp only [IsExceptionTaken, ↓reduceIte]
  exact weakOfInv (sI_same s t hr hm ht hs)

theorem noOk_throw_undef {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs} :
    GTNoOkAt W sX E r0 (sailThrow (exception.Error_Undefined ()) : SailM Unit) := by
  intro s hs _
  refine ⟨by decide, ?_⟩
  simp only [IsExceptionTaken, ↓reduceIte]
  exact weakOfInv hs

theorem ccsidr_el0_read_noOk {W : Footprint} {sX : State} {E : State → Prop}
    (hTrap : SysTrapExc W sX E) (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GTNoOk W sX E (CCSIDR_EL1_SysRegRead_5f1582fb2f446af0 el op0 op1 crn op2 crm t) := by
  refine gtNoOk_of_at fun _ _ => ?_
  unfold CCSIDR_EL1_SysRegRead_5f1582fb2f446af0
  have hEL0 : (EL0 == EL0) = true := by decide
  repeat (first
    | (with_reducible apply noOk_bind_assoc)
    | (with_reducible apply noOk_bind_pure)
    | ((with_reducible apply noOk_bind_readPSTATE); intro _ hEL; try simp only [hEL, hEL0,
      ↓reduceIte])
    | ((with_reducible apply noOk_bind_ps (ps_readReg _)); intro _))
  with_reducible apply noOk_bind_feature_cases
  · intro _
    apply noOk_ite_true rfl
    apply noOk_bind_assoc; apply noOk_bind_el2Enabled; intro b hb
    apply noOk_bind_pure
    exact noOk_trap_el2_or_el1 hTrap b hb _
  · intro _
    apply noOk_ite_false rfl
    exact noOk_throw_undef

theorem ccsidr2_el0_read_noOk {W : Footprint} {sX : State} {E : State → Prop}
    (hTrap : SysTrapExc W sX E) (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GTNoOk W sX E (CCSIDR2_EL1_SysRegRead_7161997c851583ee el op0 op1 crn op2 crm t) := by
  refine gtNoOk_of_at fun _ _ => ?_
  unfold CCSIDR2_EL1_SysRegRead_7161997c851583ee
  have hEL0 : (EL0 == EL0) = true := by decide
  repeat (first
    | (with_reducible apply noOk_bind_assoc)
    | (with_reducible apply noOk_bind_pure)
    | ((with_reducible apply noOk_bind_readPSTATE); intro _ hEL; try simp only [hEL, hEL0,
      ↓reduceIte])
    | ((with_reducible apply noOk_bind_ps (ps_readReg _)); intro _))
  with_reducible apply noOk_bind_feature_cases
  · intro _
    apply noOk_ite_true rfl
    apply noOk_bind_assoc; apply noOk_bind_el2Enabled; intro b hb
    apply noOk_bind_pure
    exact noOk_trap_el2_or_el1 hTrap b hb _
  · intro _
    apply noOk_ite_false rfl
    exact noOk_throw_undef

theorem dbgdtr_el0_read_noOk {W : Footprint} {sX : State} {E : State → Prop}
    (hTrap : SysTrapExc W sX E) (ex : SysRegWriteExtra W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) :
    GTNoOk W sX E (DBGDTR_EL0_SysRegRead_59f5860954a90673 el op0 op1 crn op2 crm t) := by
  intro s hs
  have hel : s.regs.PSTATE.EL = EL0 := hs.1.1.1.1.user.el0
  have htdcc := ex.htdcc s hs
  have hhalt : Halted () s = .ok false s := by
    rw [IsaWitness.Std.halted_run s, IsaWitness.Std.UserView.haltedAt_of_off hs.1.1.1.1.off]
  have hrun_el2 := IsaWitness.Std.Mem.el2_run s.regs hs.1.1.1.1.user.noAArch32Above
    hs.1.1.1.1.user.aa64el0 s rfl
  have h24 : (↑(24#8).toNat : Int) = 24 := by decide
  unfold DBGDTR_EL0_SysRegRead_59f5860954a90673
  simp only [bind, EStateM.bind, pure, EStateM.pure, readReg, PreSail.readReg, get, getThe,
    MonadState.get, MonadStateOf.get, EStateM.get, Register.PSTATE, Register.MDSCR_EL1,
    Register.MDCR_EL2, Register.MDCR_EL3, hel, htdcc, hhalt,
    show (EL0 == EL0) = true by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    hrun_el2, h24]
  have hmte : (skipState (el2Sites s.regs) s).mem = s.mem ∧
      (skipState (el2Sites s.regs) s).tags = s.tags := by
    unfold skipState; exact bumpsState_mt_r (el2Sites s.regs) s
  have hs1 : ExecInvW W sX (skipState (el2Sites s.regs) s) :=
    sI_same s _ (skipState_regs _ _) hmte.1 hmte.2 hs
  by_cases he2 : SimdAccess.el2At s.regs = true
  · simp only [he2, ↓reduceIte, EStateM.bind, EStateM.get, EStateM.pure]
    have he2X : SimdAccess.el2At sX.regs = true := by rw [← el2At_of_execInvW hs]; exact he2
    by_cases htge : (_get_HCR_EL2_Type_TGE
        (Register.HCR_EL2.get (skipState (el2Sites s.regs) s).regs) == 1#1) = true
    · simp only [Register.HCR_EL2] at htge
      simp only [htge, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨final, htr, hE⟩ := hTrap EL2 24 (Or.inr (Or.inl ⟨rfl, he2X⟩)) (by decide) _ hs1
      rw [htr]; exact ⟨rfl, by simp only [IsExceptionTaken, ↓reduceIte]; exact hE⟩
    · simp only [Register.HCR_EL2] at htge
      simp only [htge, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨final, htr, hE⟩ := hTrap EL1 24 (Or.inl rfl) (by decide) _ hs1
      rw [htr]; exact ⟨rfl, by simp only [IsExceptionTaken, ↓reduceIte]; exact hE⟩
  · simp only [he2, Bool.false_eq_true, ↓reduceIte, EStateM.pure]
    obtain ⟨final, htr, hE⟩ := hTrap EL1 24 (Or.inl rfl) (by decide) _ hs1
    rw [htr]; exact ⟨rfl, by simp only [IsExceptionTaken, ↓reduceIte]; exact hE⟩

theorem dbgdtrrx_el0_read_noOk {W : Footprint} {sX : State} {E : State → Prop}
    (hTrap : SysTrapExc W sX E) (ex : SysRegWriteExtra W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) :
    GTNoOk W sX E (DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf el op0 op1 crn op2 crm t) := by
  intro s hs
  have hel : s.regs.PSTATE.EL = EL0 := hs.1.1.1.1.user.el0
  have htdcc := ex.htdcc s hs
  have hhalt : Halted () s = .ok false s := by
    rw [IsaWitness.Std.halted_run s, IsaWitness.Std.UserView.haltedAt_of_off hs.1.1.1.1.off]
  have hrun_el2 := IsaWitness.Std.Mem.el2_run s.regs hs.1.1.1.1.user.noAArch32Above
    hs.1.1.1.1.user.aa64el0 s rfl
  have h24 : (↑(24#8).toNat : Int) = 24 := by decide
  unfold DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf
  simp only [bind, EStateM.bind, pure, EStateM.pure, readReg, PreSail.readReg, get, getThe,
    MonadState.get, MonadStateOf.get, EStateM.get, Register.PSTATE, Register.MDSCR_EL1,
    Register.MDCR_EL2, Register.MDCR_EL3, hel, htdcc, hhalt,
    show (EL0 == EL0) = true by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    hrun_el2, h24]
  have hmte : (skipState (el2Sites s.regs) s).mem = s.mem ∧
      (skipState (el2Sites s.regs) s).tags = s.tags := by
    unfold skipState; exact bumpsState_mt_r (el2Sites s.regs) s
  have hs1 : ExecInvW W sX (skipState (el2Sites s.regs) s) :=
    sI_same s _ (skipState_regs _ _) hmte.1 hmte.2 hs
  by_cases he2 : SimdAccess.el2At s.regs = true
  · simp only [he2, ↓reduceIte, EStateM.bind, EStateM.get, EStateM.pure]
    have he2X : SimdAccess.el2At sX.regs = true := by rw [← el2At_of_execInvW hs]; exact he2
    by_cases htge : (_get_HCR_EL2_Type_TGE
        (Register.HCR_EL2.get (skipState (el2Sites s.regs) s).regs) == 1#1) = true
    · simp only [Register.HCR_EL2] at htge
      simp only [htge, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨final, htr, hE⟩ := hTrap EL2 24 (Or.inr (Or.inl ⟨rfl, he2X⟩)) (by decide) _ hs1
      rw [htr]; exact ⟨rfl, by simp only [IsExceptionTaken, ↓reduceIte]; exact hE⟩
    · simp only [Register.HCR_EL2] at htge
      simp only [htge, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨final, htr, hE⟩ := hTrap EL1 24 (Or.inl rfl) (by decide) _ hs1
      rw [htr]; exact ⟨rfl, by simp only [IsExceptionTaken, ↓reduceIte]; exact hE⟩
  · simp only [he2, Bool.false_eq_true, ↓reduceIte, EStateM.pure]
    obtain ⟨final, htr, hE⟩ := hTrap EL1 24 (Or.inl rfl) (by decide) _ hs1
    rw [htr]; exact ⟨rfl, by simp only [IsExceptionTaken, ↓reduceIte]; exact hE⟩

theorem autoGenRead_noOk_of_postEnc {W : Footprint} {sX : State} {E : State → Prop}
    (hTrap : SysTrapExc W sX E) (ex : SysRegWriteExtra W sX)
    (op0 op1 crn crm op2 t : Int) (hp : ReadPostNoOk op0 op1 crn crm op2) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead EL0
      (integer_subrange op0 1 0) (integer_subrange op1 2 0)
      (integer_subrange crn 3 0) (integer_subrange op2 2 0)
      (integer_subrange crm 3 0) t) := by
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl, rfl, rfl | rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl | rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact agr_hit6 rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef_bump fun s hs =>
      SystemEl0Undefined.MPAM2_EL2_SysRegRead_8458d45c0c29ff85_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit6 rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef_bump fun s hs =>
      SystemEl0Undefined.MPAM2_EL2_SysRegRead_f89d395320b0f023_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit6 rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef_bump fun s hs =>
      SystemEl0Undefined.MPAM1_EL1_SysRegRead_85039c69dab4c388_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit7 rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
      SystemEl0Undefined.PMBIDR_EL1_SysRegRead_48dfa0662916d0ce_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit3 rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
      SystemEl0Undefined.PMINTENSET_EL1_SysRegRead_84b31efb21c9f5ab_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit2 rfl rfl rfl (noOk_of_el0_undef fun s hs =>
      SystemEl0Undefined.PMINTENCLR_EL1_SysRegRead_fb98bdd5aa053775_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit2 rfl rfl rfl (noOk_of_el0_undef fun s hs =>
      SystemEl0Undefined.DBGCLAIMSET_EL1_SysRegRead_e478959c32681458_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit6 rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
      SystemEl0Undefined.DBGCLAIMCLR_EL1_SysRegRead_ffbb497475eb383a_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_unalloc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  · exact agr_unalloc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  · exact agr_hit3 rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
      SystemEl0Undefined.ISR_EL1_SysRegRead_9452dc797f0bae53_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit5 rfl rfl rfl rfl rfl rfl (ccsidr_el0_read_noOk hTrap _ _ _ _ _ _ _)
  · exact agr_hit4 rfl rfl rfl rfl rfl (ccsidr2_el0_read_noOk hTrap _ _ _ _ _ _ _)
  · exact agr_hit8 rfl rfl rfl rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
      SystemEl0Undefined.ERXFR_EL1_SysRegRead_f8186cd7f820b3af_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit5 rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
      SystemEl0Undefined.DBGAUTHSTATUS_EL1_SysRegRead_d85001e86a493d96_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit5 rfl rfl rfl rfl rfl rfl (dbgdtr_el0_read_noOk hTrap ex _ _ _ _ _ _ _)
  · exact agr_hit3 rfl rfl rfl rfl (dbgdtrrx_el0_read_noOk hTrap ex _ _ _ _ _ _ _)
  · exact agr_hit4 rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
      SystemEl0Undefined.ICH_VMCR_EL2_SysRegRead_7485c707cb4a586a_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit0 rfl (noOk_of_el0_undef_rme fun s hs hr =>
      SystemEl0Undefined.ICC_PMR_EL1_SysRegRead_538510958f22076c_el0 _ _ _ _ _ _ _ s hs hr)
  · exact agr_hit0 rfl (noOk_of_el0_undef fun s hs =>
      SystemEl0Undefined.HCR_EL2_SysRegRead_5224f361c75e16cb_el0 _ _ _ _ _ _ _ s hs)
  · exact agr_hit5 rfl rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs => by
      simp only [RMR_EL3_SysRegRead_412ca53e076c7a6e, bind, EStateM.bind, readReg,
        PreSail.readReg, get, getThe, MonadState.get, MonadStateOf.get, EStateM.get,
        pure, EStateM.pure, Register.PSTATE, hs, EL0, EL3, BitVec.reduceBEq,
        Bool.false_eq_true, ↓reduceIte]
      rfl)

/-! ## `ExecW`-level post-phase combinators (`PwW`, `GwME`, `PsOrGwME`) -/

/-- Pure `SailM α` preserving `regs`, `mem`, `tags` on any `ExecW sX` state. -/
def PwW (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecW sX s →
    ∃ v t, m s = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

/-- `SailME Unit Unit` preserving `ExecW sX` (either returns `()` or terminates in `ExecW`/`E`). -/
def GwME (W : Footprint) (sX : State) (E : State → Prop) (m : SailME Unit Unit) : Prop :=
  ∀ s, ExecW sX s → StepOK (ExecW sX) (Weak W sX) E (SailME.run m s)

/-- Linear sequential block on `ExecW sX`: always returns `()` preserving `ExecW sX`. -/
def EwME (sX : State) (m : SailME Unit Unit) : Prop :=
  ∀ s, ExecW sX s → ∃ t, m s = .ok (.ok ()) t ∧ ExecW sX t

private theorem takenInv_refl (s : State) : Cycle.TakenInv s s :=
  ⟨rfl, fun _ h => absurd rfl h,
   fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, id, fun _ => rfl, Or.inr rfl⟩, fun _ h => h⟩

private theorem execInvW_nil_self {sX s : State} (hW : ExecW sX s) : ExecInvW [] s s := by
  refine ⟨⟨⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, fun _ => rfl, takenInv_refl s⟩, ?_⟩, rfl⟩
  intro l hl; exact UserView.LocAlg.copy_self l s.regs

theorem execW_same {sX s u : State} (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (ht : u.tags = s.tags) (hW : ExecW sX s) : ExecW sX u := by
  have hCERu : CycleExecReady u := (sI_same s u hr hm ht (execInvW_nil_self hW)).1.1.1
  obtain ⟨_, hEF, hKmc, hIT, hCfg, hTI⟩ := hW
  have hCfgU : ∀ va, Translate.cfgAt u va = Translate.cfgAt sX va := fun va => by
    have hag : Agree ArchFacts.translationControlLocs s.regs u.regs := by
      intro l _; rw [hr]; exact UserView.LocAlg.copy_self l s.regs
    exact (ArchFacts.cfgAtControlLocal s u va hag).trans (hCfg va)
  have hTIu : Cycle.TakenInv sX u := by
    obtain ⟨h1, h2, h3, h4⟩ := hTI
    exact ⟨ht.trans h1, fun a ha => h2 a (hm ▸ ha),
      fun va c acc hc d hd => by
        have hmo : Translate.memOf u = Translate.memOf s := by unfold Translate.memOf; rw [hm]
        rw [hmo]; exact h3 va c acc hc d hd,
      fun a ha => by rw [hm]; exact h4 a ha⟩
  exact ⟨hCERu, by rw [hr]; exact hEF, by rw [hr]; exact hKmc, by rw [hr]; exact hIT, hCfgU, hTIu⟩

theorem gtmeAt_bind_autoGenRead_noOk {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {m : SailM Unit} (hm : GTNoOk W sX E m) (k : Unit → SailME Unit Unit) :
    GTMEAt W sX E r0 ((liftM m : SailME Unit Unit) >>= k) := by
  intro s hs _
  have h1 := hm s hs
  have hEq : SailME.run ((liftM m : SailME Unit Unit) >>= k) s =
      match m s with
      | .ok v t => SailME.run (k v) t
      | .error e t => .error e t := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
      liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      ExceptT.run, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind]
    cases m s <;> rfl
  rw [hEq]
  cases hrun : m s with
  | ok _ _ => rw [hrun] at h1; exact False.elim h1
  | error e t =>
    rw [hrun] at h1
    cases e with
    | User u => exact h1
    | _ => exact False.elim h1

theorem gtmeAt_bind_autoGenRead_gw {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {m : SailM Unit} (hm : GT W sX E m) {k : Unit → SailME Unit Unit} (hk : GwME W sX E (k ())) :
    GTMEAt W sX E r0 ((liftM m : SailME Unit Unit) >>= k) := by
  intro s hs _
  have h1 := hm s hs
  have hEq : SailME.run ((liftM m : SailME Unit Unit) >>= k) s =
      match m s with
      | .ok v t => SailME.run (k v) t
      | .error e t => .error e t := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
      liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      ExceptT.run, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind]
    cases m s <;> rfl
  rw [hEq]
  cases hrun : m s with
  | ok _ t => rw [hrun] at h1; exact hk t h1
  | error e t => rw [hrun] at h1; exact h1

theorem gwME_pure {W : Footprint} {sX : State} {E : State → Prop} : GwME W sX E (pure () : SailME
  Unit Unit) :=
  fun _ hW => hW

theorem gwME_of_ewME {W : Footprint} {sX : State} {E : State → Prop} {m : SailME Unit Unit} (hm :
  EwME sX m) :
    GwME W sX E m := by
  intro s hW
  obtain ⟨t, h1, hWt⟩ := hm s hW
  have hEq : SailME.run m s = .ok () t := by
    simp only [SailME.run, PreSail.PreSailME.run, ExceptT.run, bind, EStateM.bind, pure,
      EStateM.pure, h1]
  rw [hEq]; exact hWt

theorem gwME_seq_ewME {W : Footprint} {sX : State} {E : State → Prop} {a : SailME Unit Unit}
    {k : Unit → SailME Unit Unit} (ha : EwME sX a) (hk : GwME W sX E (k ())) :
    GwME W sX E (a >>= k) := by
  intro s hW
  obtain ⟨t, h1, hWt⟩ := ha s hW
  have hEq : SailME.run (a >>= k) s = SailME.run (k ()) t := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
      ExceptT.run, ExceptT.mk, EStateM.bind, h1]
  rw [hEq]; exact hk t hWt

theorem ewME_pure {sX : State} : EwME sX (pure () : SailME Unit Unit) :=
  fun s hW => ⟨s, rfl, hW⟩

theorem ewME_bind_ite {sX : State} {α : Type} {c : Bool} {a b : SailME Unit α}
    {k : α → SailME Unit Unit}
    (ha : c = true → EwME sX (a >>= k)) (hb : c = false → EwME sX (b >>= k)) :
    EwME sX ((if c = true then a else b) >>= k) := by
  cases hc : c with
  | true => simp only [↓reduceIte]; exact ha hc
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hb hc

theorem ewME_ite {sX : State} {c : Bool} {a b : SailME Unit Unit}
    (ha : c = true → EwME sX a) (hb : c = false → EwME sX b) :
    EwME sX (if c = true then a else b) := by
  cases hc : c with
  | true => simp only [↓reduceIte]; exact ha hc
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hb hc

theorem ewME_seq {sX : State} {a : SailME Unit Unit} {k : Unit → SailME Unit Unit}
    (ha : EwME sX a) (hk : EwME sX (k ())) : EwME sX (a >>= k) := by
  intro s hW
  obtain ⟨t, h1, hWt⟩ := ha s hW
  obtain ⟨u, h2, hWu⟩ := hk t hWt
  refine ⟨u, ?_, hWu⟩
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.bind, h1, h2]

theorem ewME_bind_pw {sX : State} {α : Type} {a : SailM α} (ha : PwW sX a)
    {k : α → SailME Unit Unit} (hk : ∀ v, EwME sX (k v)) :
    EwME sX ((liftM a : SailME Unit α) >>= k) := by
  intro s hW
  obtain ⟨v, t, h1, hr, hm, ht⟩ := ha s hW
  obtain ⟨u, h2, hWu⟩ := hk v t (execW_same hr hm ht hW)
  refine ⟨u, ?_, hWu⟩
  simp only [bind, ExceptT.bind, ExceptT.bindCont, liftM, monadLift, MonadLiftT.monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, EStateM.map,
    EStateM.bind, h1, h2]

theorem ewME_bind_pure {sX : State} {α : Type} (v : α) {k : α → SailME Unit Unit}
    (hk : EwME sX (k v)) : EwME sX (pure v >>= k) := hk

theorem ewME_bind_assoc {sX : State} {α β : Type} (a : SailME Unit α)
    (f : α → SailME Unit β) (g : β → SailME Unit Unit)
    (h : EwME sX (a >>= fun x => f x >>= g)) :
    EwME sX ((a >>= f) >>= g) := by
  intro s hW
  obtain ⟨t, h1, hWt⟩ := h s hW
  refine ⟨t, ?_, hWt⟩
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.bind] at h1 ⊢
  cases ha : a s with
  | ok res s1 =>
    cases res with
    | ok v => simp only [ha] at h1 ⊢; exact h1
    | error e => simp only [ha] at h1 ⊢; exact h1
  | error e s1 => simp only [ha] at h1 ⊢; exact h1

theorem pwW_readReg {sX : State} {α : Type} (r : RegisterRef Regs α) : PwW sX (readReg r) :=
  fun s _ => ⟨r.get s.regs, s, rfl, rfl, rfl, rfl⟩

theorem pwW_xRead64 {sX : State} (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) : PwW sX (X_read t 64) := by
  intro s _
  obtain ⟨v, hv, _⟩ := xRead64_det t ht s
  exact ⟨v, s, hv, rfl, rfl, rfl⟩

theorem pwW_el2Enabled {sX : State} : PwW sX (EL2Enabled ()) := by
  intro s hW
  have hrun := IsaWitness.Std.Mem.el2_run s.regs hW.1.1.user.noAArch32Above hW.1.1.user.aa64el0 s
    rfl
  have hmte : (skipState (el2Sites s.regs) s).mem = s.mem ∧
      (skipState (el2Sites s.regs) s).tags = s.tags := by
    unfold skipState; exact bumpsState_mt_r (el2Sites s.regs) s
  exact ⟨_, _, hrun, skipState_regs _ _, hmte.1, hmte.2⟩

theorem pwW_isInHost {sX : State} : PwW sX (IsInHost ()) := by
  intro s hW
  have hrun := SimdAccess.isInHost_run s hW.1.1.user.el0
    hW.1.1.user.noAArch32Above hW.1.1.user.aa64el0
  have hmt := bumpsState_mt_r (SimdAccess.hostSites s.regs) s
  exact ⟨_, _, hrun, BtiStep.bumpsState_regs _ _, hmt.1, hmt.2⟩

theorem pwW_getNumEventCounters {sX : State} : PwW sX (GetNumEventCounters ()) := by
  intro s _
  unfold GetNumEventCounters __IMPDEF_integer ImpDefInt
  exact ⟨_, s, rfl, rfl, rfl, rfl⟩

theorem pwW_checkNVConds {sX : State} (op0 op1 crn crm op2 : Int) :
    PwW sX (AArch64_CheckNVCondsIfCurrentEL op0 op1 crn crm op2) := by
  intro s hW
  have hel : s.regs.PSTATE.EL = EL0 := hW.1.1.user.el0
  have hrun : AArch64_CheckNVCondsIfCurrentEL op0 op1 crn crm op2 s = .ok false s := by
    unfold AArch64_CheckNVCondsIfCurrentEL HaveNVExt IsFeatureImplemented
    simp only [bind, EStateM.bind, pure, EStateM.pure, readReg, PreSail.readReg, get, getThe,
      MonadState.get, MonadStateOf.get, EStateM.get, Register.PSTATE, hel, EL0, EL1,
      BitVec.reduceBEq, Bool.false_eq_true, Bool.and_false, ↓reduceIte]
    cases (Register.FeatureImpl.get s.regs)[Sail.Int.toNatChecked (num_of_Feature Feature.FEAT_NV)]!
      <;>
      simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure, EStateM.get,
        Register.PSTATE, hel, EL0, EL1, BitVec.reduceBEq, Bool.and_false]
  exact ⟨false, s, hrun, rfl, rfl, rfl⟩

private theorem write_gpr_ok (n : Nat) (v : BitVec 64) (s : State) :
    ∃ u, write_gpr n v s = .ok () u ∧ u.mem = s.mem ∧ u.tags = s.tags := by
  unfold write_gpr
  split <;> exact ⟨_, rfl, rfl, rfl⟩

/-- `X_set t 64 v` preserves `ExecW sX`. -/
theorem ewME_xSet64 {sX : State} (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (v : BitVec 64) :
    EwME sX (liftM (X_set t 64 v) : SailME Unit Unit) := by
  intro s hW
  have hI : ExecInvW [] s s := execInvW_nil_self hW
  have hgt := g_xSet64 (W := []) (sX := s) (E := fun _ => False) t ht v s hI
  have hok : ∃ u, X_set t 64 v s = .ok () u ∧ u.mem = s.mem ∧ u.tags = s.tags := by
    have h1 : ((t ≥b 0) && (t ≤b 31)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ht
    have h2 : (((64 : Nat) == 32) || ((64 : Nat) == 64)) = true := by decide
    have h3 : (((64 : Nat) == 8) || (((64 : Nat) == 16) || (((64 : Nat) == 32) || ((64 : Nat) ==
      64)))) = true := by decide
    unfold X_set set_R ArmFull.assert
    simp only [PreSail.assert, h1, h2, h3, Bool.or_true, ↓reduceIte, bind, EStateM.bind, pure,
      EStateM.pure]
    split
    · obtain ⟨u, h1, h2, h3⟩ := write_gpr_ok _ _ s; exact ⟨u, h1, h2, by simp [h3]⟩
    · exact ⟨s, rfl, by simp, by simp⟩
  obtain ⟨u, hrun, hum, hut⟩ := hok
  rw [hrun] at hgt
  refine ⟨u, ?_, hgt.1, hgt.2.1, hgt.2.2.1, hgt.2.2.2.1, fun va => (hgt.2.2.2.2.1 va).trans
    (hW.2.2.2.2.1 va), ?_⟩
  · simp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      ExceptT.mk, Functor.map, EStateM.map, hrun]
  · obtain ⟨h1, h2, h3, h4⟩ := hW.2.2.2.2.2
    exact ⟨hut.trans h1, fun a ha => h2 a (hum ▸ ha),
      fun va c acc hc d hd => by
        have hmo : Translate.memOf u = Translate.memOf s := by unfold Translate.memOf; rw [hum]
        rw [hmo]; exact h3 va c acc hc d hd,
      fun a ha => by rw [hum]; exact h4 a ha⟩

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
