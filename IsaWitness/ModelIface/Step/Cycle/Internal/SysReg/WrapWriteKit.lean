/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.Unalloc
import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.AutoGenWrite
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite02
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite07
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite15
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.UnallocatedSystemWrite

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception
open IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3SysRegW

namespace IsaWitness.ModelIface.Step.SysReg.WrapWrite
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [h03A : IsaWitness.ModelIface.Step.S3SysRegW.Facts03A]
  [h03B : IsaWitness.ModelIface.Step.S3SysRegW.Facts03B]

/-- `m` never returns `.ok`; it always terminates with an allowed exception into `ExecW`/`E`. -/
def GTNoOk (W : Footprint) (sX : State) (E : State → Prop) (m : SailM Unit) : Prop :=
  ∀ s, ExecInvW W sX s →
    match m s with
    | .ok _ _ => False
    | .error (.User e) t =>
        (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true ∧
        (if IsExceptionTaken e then E t else ExecW sX t)
    | .error _ _ => False

theorem gtme_bind_noOk {W : Footprint} {sX : State} {E : State → Prop}
    {m : SailM Unit} (hm : GTNoOk W sX E m) (k : Unit → SailME Unit Unit) :
    GTME W sX E ((liftM m : SailME Unit Unit) >>= k) := by
  intro s hs
  have h := hm s hs
  cases hrun : m s with
  | ok _ _ => rw [hrun] at h; exact False.elim h
  | error e t =>
    rw [hrun] at h
    have hEq : SailME.run ((liftM m : SailME Unit Unit) >>= k) s = .error e t := by
      simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind,
        liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
        ExceptT.run, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind, hrun]
    rw [hEq]
    cases e with
    | User eu => exact h
    | _ => exact h

theorem gtme_bind_gt_pure {W : Footprint} {sX : State} {E : State → Prop}
    {m : SailM Unit} (hm : GT W sX E m) :
    GTME W sX E ((liftM m : SailME Unit Unit) >>= fun _ => pure ()) := by
  intro s hs
  have h := hm s hs
  have hEq : SailME.run ((liftM m : SailME Unit Unit) >>= fun _ => pure ()) s = m s := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
      liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      ExceptT.run, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind, pure, ExceptT.pure,
      EStateM.pure]
    cases m s <;> rfl
  rw [hEq]; exact h

theorem restoringXt_false_eq (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (tx : BitVec 64) (s : State) :
    AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 crn op2 crm t false tx s =
      AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t s := by
  unfold AArch64_AutoGen_SysRegWriteRestoringXt
  simp only [sailTryCatch, PreSail.sailTryCatch, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    EStateM.tryCatch, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure,
    sailThrow, PreSail.sailThrow, EStateM.throw]
  cases h : AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t s with
  | ok v t' => rfl
  | error e t' => cases e <;> rfl

theorem noOk_of_el0_undef {W : Footprint} {sX : State} {E : State → Prop} {m : SailM Unit}
    (h : ∀ s, s.regs.PSTATE.EL = 0#2 → m s = .error (.User (.Error_Undefined ())) s) :
    GTNoOk W sX E m := by
  intro s hs
  rw [h s hs.1.1.1.1.user.el0]
  exact ⟨rfl, by simp only [IsExceptionTaken]; exact execW_of_execInvW hs⟩

theorem noOk_of_el0_undef_rme {W : Footprint} {sX : State} {E : State → Prop} {m : SailM Unit}
    (h : ∀ s, s.regs.PSTATE.EL = 0#2 → featureAt s.regs .FEAT_RME = false →
      ∃ s', m s = .error (.User (.Error_Undefined ())) s' ∧
        s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags) :
    GTNoOk W sX E m := by
  intro s hs
  obtain ⟨s', hrun, hr, hm, ht⟩ := h s hs.1.1.1.1.user.el0 hs.1.1.2.1.1.1.2.2.2.2.1
  rw [hrun]
  exact ⟨rfl, by simp only [IsExceptionTaken]; exact execW_of_execInvW (sI_same s s' hr hm ht hs)⟩

theorem noOk_of_trapOrUndef {W : Footprint} {sX : State} {E : State → Prop}
    (hTrap : SysTrapExc W sX E) {m : SailM Unit}
    (hm : ∀ s, ExecInvW W sX s → SysRegTrapOrUndef s (m s)) :
    GTNoOk W sX E m := by
  intro s hs
  rcases hm s hs with ⟨u, hrun, hr, hm', ht⟩ | ⟨u, target, htarget, hrun, hr, hm', ht⟩
  · rw [hrun]
    exact ⟨rfl, by simp only [IsExceptionTaken]; exact execW_of_execInvW (sI_same s u hr hm' ht hs)⟩
  · rw [hrun]
    have hu : ExecInvW W sX u := sI_same s u hr hm' ht hs
    rcases htarget with rfl | ⟨rfl, he2⟩
    · obtain ⟨final, htr, hE⟩ := hTrap EL1 24 (Or.inl rfl) (by decide) u hu
      rw [htr]; exact ⟨rfl, by simp only [IsExceptionTaken, ↓reduceIte]; exact hE⟩
    · have he2X : SimdAccess.el2At sX.regs = true := by
        rw [← el2At_of_execInvW hs]; exact he2
      obtain ⟨final, htr, hE⟩ := hTrap EL2 24 (Or.inr (Or.inl ⟨rfl, he2X⟩)) (by decide) u hu
      rw [htr]; exact ⟨rfl, by simp only [IsExceptionTaken, ↓reduceIte]; exact hE⟩

theorem bumpsState_mt_w (xs : List Nat) (s : State) :
    (BtiStep.bumpsState xs s).mem = s.mem ∧ (BtiStep.bumpsState xs s).tags = s.tags := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih => exact ih (bumpState x s)

theorem noOk_of_unalloc_write {W : Footprint} {sX : State} {E : State → Prop}
    (op0 : BitVec 2) (op1 op2 : BitVec 3) (crn crm : BitVec 4) (t : Int)
    (h11 : crn ≠ 11#4) (h15 : crn ≠ 15#4) :
    GTNoOk W sX E (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm false t) := by
  intro s hs
  rw [unallocatedSysRegWrite_el0 op0 op1 op2 crn crm t s hs.1.1.1.1.user h11 h15]
  refine ⟨rfl, ?_⟩
  simp only [IsExceptionTaken]
  have hr : (BtiStep.bumpsState (el2Sites s.regs) (bumpState 2888 s)).regs = s.regs :=
    BtiStep.bumpsState_regs _ _
  have hmt := bumpsState_mt_w (el2Sites s.regs) (bumpState 2888 s)
  exact execW_of_execInvW (sI_same s _ hr hmt.1 hmt.2 hs)

/-- `DBGDTR_EL0_SysRegWrite` never returns `.ok` at EL0 when `MDSCR_EL1.TDCC = 1`. -/
theorem dbgdtr_el0_write_noOk {W : Footprint} {sX : State} {E : State → Prop}
    (hTrap : SysTrapExc W sX E) (ex : SysRegWriteExtra W sX)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GTNoOk W sX E (DBGDTR_EL0_SysRegWrite_a660c15660434176 el op0 op1 crn op2 crm t) := by
  intro s hs
  have hel : s.regs.PSTATE.EL = EL0 := hs.1.1.1.1.user.el0
  have htdcc := ex.htdcc s hs
  have hhalt : Halted () s = .ok false s := by
    have h1 := IsaWitness.Std.halted_run s
    have h2 : haltedAt s.regs = false := (ex.hwriteCtx s hs).haltedFalse
    simpa [h2] using h1
  have hrun_el2 := IsaWitness.Std.Mem.el2_run s.regs hs.1.1.1.1.user.noAArch32Above
    hs.1.1.1.1.user.aa64el0 s rfl
  have h24 : (↑(24#8).toNat : Int) = 24 := by decide
  unfold DBGDTR_EL0_SysRegWrite_a660c15660434176
  simp only [bind, EStateM.bind, pure, EStateM.pure, readReg, PreSail.readReg, get, getThe,
    MonadState.get, MonadStateOf.get, EStateM.get, Register.PSTATE, Register.MDSCR_EL1,
    Register.MDCR_EL2, Register.MDCR_EL3, hel, htdcc, hhalt,
    show (EL0 == EL0) = true by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    hrun_el2, h24]
  have hmte : (skipState (el2Sites s.regs) s).mem = s.mem ∧
      (skipState (el2Sites s.regs) s).tags = s.tags := by
    unfold skipState; exact bumpsState_mt_w (el2Sites s.regs) s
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

/-- Concrete evaluation of `AArch64_AutoGen_SysRegWrite` on the 18 post-phase encodings. -/
def WritePostEnc (op0 op1 crn crm op2 : Int) : Prop :=
  (op0 = 2 ∧ op1 = 0 ∧ crn = 1 ∧ crm = 0 ∧ op2 = 4) ∨
  (op0 = 2 ∧ op1 = 1 ∧ crn = 7 ∧ (crm = 8 ∨ crm = 9) ∧ op2 = 6) ∨
  (op0 = 3 ∧ crn = 12 ∧ (op1 = 0 ∨ op1 = 4 ∨ op1 = 6) ∧ crm = 11 ∧ (op2 = 5 ∨ op2 = 6 ∨ op2 = 7)) ∨
  (op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 12 ∧ op2 = 4) ∨
  (op0 = 2 ∧ op1 = 3 ∧ crn = 0 ∧ (crm = 4 ∨ crm = 5) ∧ op2 = 0) ∨
  (op0 = 3 ∧ op1 = 0 ∧ crn = 4 ∧ crm = 6 ∧ op2 = 0) ∨
  (op0 = 3 ∧ op1 = 0 ∧ crn = 12 ∧ crm = 12 ∧ (op2 = 6 ∨ op2 = 7)) ∨
  (op0 = 3 ∧ crn = 12 ∧ (op1 = 0 ∨ op1 = 4 ∨ op1 = 6) ∧ crm = 0 ∧ op2 = 2)

theorem agw_hit0 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (heq : AArch64_AutoGen_SysRegWrite__seg0 el op0 op1 crn op2 crm t = (h >>= fun _ => pure false))
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t) := by
  intro s hs
  have h1 := hh s hs
  unfold AArch64_AutoGen_SysRegWrite
  rw [heq]
  simp only [bind, EStateM.bind, pure, EStateM.pure]
  cases hrun : h s with
  | ok _ _ => rw [hrun] at h1; exact False.elim h1
  | error e t' => rw [hrun] at h1; exact h1

theorem agw_hit1 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (h0 : AArch64_AutoGen_SysRegWrite__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegWrite__seg1 el op0 op1 crn op2 crm t = (h >>= fun _ => pure false))
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := hh s hs
  unfold AArch64_AutoGen_SysRegWrite
  rw [h0, h1]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  cases hrun : h s with
  | ok _ _ => rw [hrun] at hr; exact False.elim hr
  | error e t' => rw [hrun] at hr; exact hr

theorem agw_hit3 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (h0 : AArch64_AutoGen_SysRegWrite__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegWrite__seg1 el op0 op1 crn op2 crm t = pure true)
    (h2 : AArch64_AutoGen_SysRegWrite__seg2 el op0 op1 crn op2 crm t = pure true)
    (h3 : AArch64_AutoGen_SysRegWrite__seg3 el op0 op1 crn op2 crm t = (h >>= fun _ => pure false))
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := hh s hs
  unfold AArch64_AutoGen_SysRegWrite
  rw [h0, h1, h2, h3]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  cases hrun : h s with
  | ok _ _ => rw [hrun] at hr; exact False.elim hr
  | error e t' => rw [hrun] at hr; exact hr

theorem agw_hit4 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (h0 : AArch64_AutoGen_SysRegWrite__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegWrite__seg1 el op0 op1 crn op2 crm t = pure true)
    (h2 : AArch64_AutoGen_SysRegWrite__seg2 el op0 op1 crn op2 crm t = pure true)
    (h3 : AArch64_AutoGen_SysRegWrite__seg3 el op0 op1 crn op2 crm t = pure true)
    (h4 : AArch64_AutoGen_SysRegWrite__seg4 el op0 op1 crn op2 crm t = (h >>= fun _ => pure false))
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := hh s hs
  unfold AArch64_AutoGen_SysRegWrite
  rw [h0, h1, h2, h3, h4]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  cases hrun : h s with
  | ok _ _ => rw [hrun] at hr; exact False.elim hr
  | error e t' => rw [hrun] at hr; exact hr

theorem agw_unalloc {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    (h0 : AArch64_AutoGen_SysRegWrite__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegWrite__seg1 el op0 op1 crn op2 crm t = pure true)
    (h2 : AArch64_AutoGen_SysRegWrite__seg2 el op0 op1 crn op2 crm t = pure true)
    (h3 : AArch64_AutoGen_SysRegWrite__seg3 el op0 op1 crn op2 crm t = pure true)
    (h4 : AArch64_AutoGen_SysRegWrite__seg4 el op0 op1 crn op2 crm t = pure true)
    (h5 : AArch64_AutoGen_SysRegWrite__seg5 el op0 op1 crn op2 crm t = pure true)
    (h6 : AArch64_AutoGen_SysRegWrite__seg6 el op0 op1 crn op2 crm t = pure true)
    (h7 : AArch64_AutoGen_SysRegWrite__seg7 el op0 op1 crn op2 crm t =
      AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm false t)
    (h11 : crn ≠ 11#4) (h15 : crn ≠ 15#4) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := noOk_of_unalloc_write (W := W) (sX := sX) (E := E) op0 op1 op2 crn crm t h11 h15 s hs
  unfold AArch64_AutoGen_SysRegWrite
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  exact hr

theorem autoGenWrite_noOk_of_postEnc {W : Footprint} {sX : State} {E : State → Prop}
    (hTrap : SysTrapExc W sX E) (ex : SysRegWriteExtra W sX)
    (op0 op1 crn crm op2 t : Int) (hp : WritePostEnc op0 op1 crn crm op2) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegWrite EL0
      (integer_subrange op0 1 0) (integer_subrange op1 2 0)
      (integer_subrange crn 3 0) (integer_subrange op2 2 0)
      (integer_subrange crm 3 0) t) := by
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl | rfl, rfl⟩ |
    ⟨rfl, rfl, rfl | rfl | rfl, rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl | rfl⟩ |
    ⟨rfl, rfl, rfl | rfl | rfl, rfl, rfl⟩
  · exact agw_hit0 rfl (noOk_of_el0_undef fun s hs =>
      SystemEl0Undefined.OSLAR_EL1_SysRegWrite_749a6107662da2a0_el0 _ _ _ _ _ _ _ s hs)
  · exact agw_unalloc rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h)
  · exact agw_unalloc rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h)
  · exact agw_hit4 rfl rfl rfl rfl rfl (noOk_of_el0_undef_rme fun s hs hr =>
      SystemEl0Undefined.ICC_SGI1R_EL1_SysRegWrite_bd688469b6075cd1_el0 _ _ _ _ _ _ _ s hs hr)
  · exact agw_hit4 rfl rfl rfl rfl rfl (noOk_of_el0_undef_rme fun s hs hr =>
      SystemEl0Undefined.ICC_ASGI1R_EL1_SysRegWrite_588d10b57224783c_el0 _ _ _ _ _ _ _ s hs hr)
  · exact agw_hit0 rfl (noOk_of_el0_undef_rme fun s hs hr =>
      SystemEl0Undefined.ICC_SGI0R_EL1_SysRegWrite_97ea36eebda9c84c_el0 _ _ _ _ _ _ _ s hs hr)
  · exact agw_unalloc rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h)
  · exact agw_unalloc rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h)
  · exact agw_hit3 rfl rfl rfl rfl (noOk_of_el0_undef fun s hs =>
      SystemEl0Undefined.ICH_VMCR_EL2_SysRegWrite_dff88313df61ad5f_el0 _ _ _ _ _ _ _ s hs)
  · exact agw_unalloc rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h)
  · exact agw_unalloc rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h)
  · exact agw_unalloc rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h)
  · exact agw_hit3 rfl rfl rfl rfl (noOk_of_trapOrUndef hTrap fun s hs =>
      h03A.PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a_ok _ _ _ _ _ _ _ s (ex.hwriteCtx s hs))
  · exact agw_hit4 rfl rfl rfl rfl rfl (dbgdtr_el0_write_noOk hTrap ex _ _ _ _ _ _ _)
  · exact agw_hit3 rfl rfl rfl rfl (noOk_of_trapOrUndef hTrap fun s hs =>
      h03A.DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254_ok _ _ _ _ _ _ _ s (ex.hwriteCtx s hs))
  · exact agw_hit0 rfl (noOk_of_el0_undef_rme fun s hs hr =>
      SystemEl0Undefined.ICC_PMR_EL1_SysRegWrite_4d3a3fb3d6e1e44e_el0 _ _ _ _ _ _ _ s hs hr)
  · exact agw_hit4 rfl rfl rfl rfl rfl (noOk_of_el0_undef_rme fun s hs hr =>
      SystemEl0Undefined.ICC_IGRPEN0_EL1_SysRegWrite_dcea5bb07e468846_el0 _ _ _ _ _ _ _ s hs hr)
  · exact agw_hit0 rfl (noOk_of_el0_undef_rme fun s hs hr =>
      SystemEl0Undefined.ICC_IGRPEN1_EL1_SysRegWrite_a249f92f5cac95a3_el0 _ _ _ _ _ _ _ s hs hr)
  · exact agw_hit0 rfl (noOk_of_trapOrUndef hTrap fun s hs =>
      h03A.RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6_ok _ _ _ _ _ _ _ s (ex.hwriteCtx s hs))
  · exact agw_hit1 rfl rfl (noOk_of_trapOrUndef hTrap fun s hs =>
      h03A.RMR_EL2_SysRegWrite_fb0b01388c042301_ok _ _ _ _ _ _ _ s (ex.hwriteCtx s hs))
  · exact agw_hit4 rfl rfl rfl rfl rfl (noOk_of_el0_undef fun s hs => by
      simp only [RMR_EL3_SysRegWrite_d2303115883d7964, bind, EStateM.bind, readReg,
        PreSail.readReg, get, getThe, MonadState.get, MonadStateOf.get, EStateM.get,
        pure, EStateM.pure, Register.PSTATE, hs, EL0, EL3, BitVec.reduceBEq,
        Bool.false_eq_true, ↓reduceIte]
      rfl)

theorem read_gpr_det (n : Nat) (s : State) :
    ∃ v, read_gpr n s = .ok v s ∧
      ∀ s', s'.regs = s.regs → read_gpr n s' = .ok v s' := by
  unfold read_gpr
  split
  all_goals
    first
    | exact ⟨0#64, rfl, fun _ _ => rfl⟩
    | exact ⟨_, rfl, fun _ hr => by
        simp only [readReg, PreSail.readReg, get, getThe, MonadState.get, MonadStateOf.get,
          EStateM.get, bind, EStateM.bind, pure, EStateM.pure, hr]⟩

theorem xRead64_det (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (s : State) :
    ∃ v, X_read t 64 s = .ok v s ∧
      ∀ s', s'.regs = s.regs → X_read t 64 s' = .ok v s' := by
  have h1 : ((t ≥b 0) && (t ≤b 31)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ht
  have h2 : (((64 : Nat) == 32) || ((64 : Nat) == 64)) = true := by decide
  have h3 : (((64 : Nat) == 8) || (((64 : Nat) == 16) || (((64 : Nat) == 32) || ((64 : Nat) ==
    64)))) = true := by decide
  unfold X_read get_R ArmFull.assert
  simp only [PreSail.assert, h1, h2, h3, Bool.or_true, ↓reduceIte, bind, EStateM.bind, pure,
    EStateM.pure]
  split
  · obtain ⟨v, hv1, hv2⟩ := read_gpr_det (Sail.Int.toNatChecked t) s
    exact ⟨BitVec.castWidth (Sail.BitVec.extractLsb v (Sail.Int.toNatChecked ((↑(64 : Nat) : Int) -
      1)) 0),
      by simp only [EStateM.bind, EStateM.pure, hv1],
      fun s' hr => by simp only [EStateM.bind, EStateM.pure, hv2 s' hr]⟩
  · exact ⟨_, rfl, fun _ _ => rfl⟩

/-- `NotImpDefEnc` on `Int` implies the `BitVec` form on `integer_subrange`. -/
theorem notImpDef_bv (op0 crn : Int)
    (hRange0 : 0 ≤ op0 ∧ op0 ≤ 3) (hRangeC : 0 ≤ crn ∧ crn ≤ 15)
    (hNotImp : ¬ ((op0 = 1 ∨ op0 = 3) ∧ (crn = 11 ∨ crn = 15))) :
    ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
     (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false := by
  have ho : op0 = 0 ∨ op0 = 1 ∨ op0 = 2 ∨ op0 = 3 := by omega
  have hc : crn = 0 ∨ crn = 1 ∨ crn = 2 ∨ crn = 3 ∨ crn = 4 ∨ crn = 5 ∨ crn = 6 ∨ crn = 7 ∨
      crn = 8 ∨ crn = 9 ∨ crn = 10 ∨ crn = 11 ∨ crn = 12 ∨ crn = 13 ∨ crn = 14 ∨ crn = 15 := by
        omega
  rcases ho with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (exfalso; exact hNotImp ⟨by omega, by omega⟩) | rfl

theorem bool_eq_false_of_not_true {b : Bool} (h : b = true → False) : b = false := by
  cases b with
  | false => rfl
  | true => exact False.elim (h rfl)

/-- `GTME` specialized to states with a fixed register file `r0`. -/
def GTMEAt (W : Footprint) (sX : State) (E : State → Prop) (r0 : Regs)
    (m : SailME Unit Unit) : Prop :=
  ∀ s, ExecInvW W sX s → s.regs = r0 → StepOK (ExecW sX) (ExecW sX) E (SailME.run m s)

theorem gtmeAt_bind_assoc {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {α β : Type} (a : SailME Unit α) (f : α → SailME Unit β) (g : β → SailME Unit Unit)
    (h : GTMEAt W sX E r0 (a >>= fun x => f x >>= g)) :
    GTMEAt W sX E r0 ((a >>= f) >>= g) := by
  intro s hs hr
  have hEq : SailME.run ((a >>= f) >>= g) s = SailME.run (a >>= fun x => f x >>= g) s := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
      ExceptT.run, ExceptT.mk, EStateM.bind]
    cases a s with
    | error _ _ => rfl
    | ok r t => cases r <;> rfl
  rw [hEq]; exact h s hs hr

theorem gtmeAt_bind_pure {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {α : Type} (v : α) (k : α → SailME Unit Unit) (hk : GTMEAt W sX E r0 (k v)) :
    GTMEAt W sX E r0 (pure v >>= k) := by
  intro s hs hr
  have hEq : SailME.run (pure v >>= k) s = SailME.run (k v) s := by
    simp only [SailME.run, PreSail.PreSailME.run, pure, bind, ExceptT.pure, ExceptT.bind,
      ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.pure, EStateM.bind]
  rw [hEq]; exact hk s hs hr

theorem gtmeAt_bind_ps {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {α : Type} {a : SailM α} (ha : Ps W sX a) {k : α → SailME Unit Unit}
    (hk : ∀ v, GTMEAt W sX E r0 (k v)) :
    GTMEAt W sX E r0 ((liftM a : SailME Unit α) >>= k) := by
  intro s hs hr
  obtain ⟨v, t, h1, hr1, hm1, ht1⟩ := ha s hs
  have htI : ExecInvW W sX t := sI_same s t hr1 hm1 ht1 hs
  have hEq : SailME.run ((liftM a : SailME Unit α) >>= k) s = SailME.run (k v) t := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
      liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      ExceptT.run, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind, h1]
  rw [hEq]; exact hk v t htI (hr1.trans hr)

theorem gtmeAt_bind_xRead64 {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {t : Int} {v : BitVec 64}
    (hx : ∀ s, s.regs = r0 → X_read t 64 s = .ok v s)
    {k : BitVec 64 → SailME Unit Unit} (hk : GTMEAt W sX E r0 (k v)) :
    GTMEAt W sX E r0 ((liftM (X_read t 64) : SailME Unit (BitVec 64)) >>= k) := by
  intro s hs hr
  have hEq : SailME.run ((liftM (X_read t 64) : SailME Unit (BitVec 64)) >>= k) s =
      SailME.run (k v) s := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
      liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      ExceptT.run, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind, hx s hr]
  rw [hEq]; exact hk s hs hr

theorem gtmeAt_bind_readPSTATE {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {k : ProcState → SailME Unit Unit}
    (hk : ∀ p : ProcState, p.EL = EL0 → GTMEAt W sX E r0 (k p)) :
    GTMEAt W sX E r0 ((liftM (readReg Register.PSTATE) : SailME Unit ProcState) >>= k) := by
  intro s hs hr
  have hEq : SailME.run ((liftM (readReg Register.PSTATE) : SailME Unit ProcState) >>= k) s =
      SailME.run (k s.regs.PSTATE) s := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
      liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      ExceptT.run, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind,
      readReg, PreSail.readReg, get, getThe, MonadState.get, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Register.PSTATE]
  rw [hEq]; exact hk s.regs.PSTATE hs.1.1.1.1.user.el0 s hs hr

theorem gtmeAt_bind_throw_undef {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {α : Type} (k : α → SailME Unit Unit) :
    GTMEAt W sX E r0 ((sailThrow (exception.Error_Undefined ()) : SailME Unit α) >>= k) := by
  intro s hs _
  have hEq : SailME.run ((sailThrow (exception.Error_Undefined ()) : SailME Unit α) >>= k) s =
      .error (.User (.Error_Undefined ())) s := by
    simp only [SailME.run, PreSail.PreSailME.run, sailThrow, PreSail.sailThrow,
      ExceptT.bind, ExceptT.run, ExceptT.mk, EStateM.throw, bind, EStateM.bind]
  rw [hEq]
  exact ⟨by decide, by simp only [IsExceptionTaken]; exact execW_of_execInvW hs⟩

theorem gtmeAt_bind_psOrGTME {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {a : SailME Unit Unit} {k : Unit → SailME Unit Unit}
    (ha : PsOrGTME W sX E a) (hk : GTMEAt W sX E r0 (k ())) :
    GTMEAt W sX E r0 (a >>= k) := by
  intro s hs hr
  rcases ha s hs with ⟨t, h1, hr1, hm1, ht1⟩ | ⟨e, t, h1, hok, hres⟩
  · have hEq : SailME.run (a >>= k) s = SailME.run (k ()) t := by
      simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
        ExceptT.run, ExceptT.mk, EStateM.bind, h1]
    rw [hEq]; exact hk t (sI_same s t hr1 hm1 ht1 hs) (hr1.trans hr)
  · have hEq : SailME.run (a >>= k) s = .error (.User e) t := by
      simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
        ExceptT.run, ExceptT.mk, EStateM.bind, h1]
    rw [hEq]; exact ⟨hok, hres⟩

theorem gtmeAt_ite_false {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {a b : SailME Unit Unit} (hb : GTMEAt W sX E r0 b) :
    GTMEAt W sX E r0 (if false = true then a else b) := hb

theorem gtmeAt_ite_bind_same {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {c : Bool} {a : SailME Unit Unit} {k : Unit → SailME Unit Unit}
    (ha : PsOrGTME W sX E a) (hk : GTMEAt W sX E r0 (k ())) :
    GTMEAt W sX E r0 (if c = true then a >>= k else k ()) := by
  split
  · exact gtmeAt_bind_psOrGTME ha hk
  · exact hk

theorem psOrGTME_amcgcr_then {W : Footprint} {sX : State} {E : State → Prop}
    (crm op2 : Int) :
    PsOrGTME W sX E
        (do
          if ((((Sail.BitVec.castWidth (m := 3) (integer_subrange crm 3 1)) == 0b010#3) ||
               ((Sail.BitVec.castWidth (m := 3) (integer_subrange crm 3 1)) == 0b011#3)) : Bool)
                 then
            (do
              let w__31 ← (( do readReg Register.AMCGCR_EL0 ) : SailME Unit (BitVec 64) )
              if ((((BitVec.toNat ((BitVec.setWidth 1 (BitVec.join1 [(integer_access crm 0)])) +++
                    (integer_subrange op2 2 0))) : Int) ≥b
                  (BitVec.toNat (_get_AMCGCR_EL0_Type_CG0NC w__31))) : Bool) then
                sailThrow ((exception.Error_Undefined ()))
              else (pure (())))
          else
            (do
              if ((((Sail.BitVec.castWidth (m := 3) (integer_subrange crm 3 1)) == 0b110#3) ||
                   ((Sail.BitVec.castWidth (m := 3) (integer_subrange crm 3 1)) == 0b111#3)) : Bool)
                    then
                (do
                  let w__32 ← (( do readReg Register.AMCGCR_EL0 ) : SailME Unit (BitVec 64) )
                  if ((((BitVec.toNat ((BitVec.setWidth 1 (BitVec.join1 [(integer_access crm 0)]))
                    +++
                        (integer_subrange op2 2 0))) : Int) ≥b
                      (BitVec.toNat (_get_AMCGCR_EL0_Type_CG1NC w__32))) : Bool) then
                    sailThrow ((exception.Error_Undefined ()))
                  else (pure (())))
              else (pure (())))) := by
  split
  · apply psOrGTME_bind_ps (psME_lift (ps_readReg _)); intro _
    split
    · exact psOrGTME_throw_undef
    · exact psOrGTME_pure
  · split
    · apply psOrGTME_bind_ps (psME_lift (ps_readReg _)); intro _
      split
      · exact psOrGTME_throw_undef
      · exact psOrGTME_pure
    · exact psOrGTME_pure

theorem gtmeAt_bind_ite {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {α : Type} (c : Prop) [Decidable c] {a b : SailME Unit α} {k : α → SailME Unit Unit}
    (ha : c → GTMEAt W sX E r0 (a >>= k)) (hb : ¬ c → GTMEAt W sX E r0 (b >>= k)) :
    GTMEAt W sX E r0 ((if c then a else b) >>= k) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ha hc
  · simp only [hc, ↓reduceIte]; exact hb hc

theorem gtmeAt_have {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {α : Type} (v : α) (k : α → SailME Unit Unit) (hk : GTMEAt W sX E r0 (k v)) :
    GTMEAt W sX E r0 (have x := v; k x) := hk

theorem gtmeAt_bind_have {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {α β : Type} (v : α) (f : α → SailME Unit β) (k : β → SailME Unit Unit)
    (hk : GTMEAt W sX E r0 (f v >>= k)) :
    GTMEAt W sX E r0 ((have x := v; f x) >>= k) := hk

theorem gtmeAt_of_gtme {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {m : SailME Unit Unit} (h : GTME W sX E m) : GTMEAt W sX E r0 m :=
  fun s hs _ => h s hs

theorem gtmeAt_bind_restoringXt_noOk {W : Footprint} {sX : State} {E : State → Prop}
    {r0 : Regs} {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3}
    {crm : BitVec 4} {t : Int} {tx : BitVec 64}
    (hm : GTNoOk W sX E (AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t))
    (k : Unit → SailME Unit Unit) :
    GTMEAt W sX E r0
      ((liftM (AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 crn op2 crm t false tx) :
        SailME Unit Unit) >>= k) := by
  intro s hs _
  have hEq : AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 crn op2 crm t false tx s =
      AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t s :=
    restoringXt_false_eq el op0 op1 crn op2 crm t tx s
  have h1 := hm s hs
  cases hrun : AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t s with
  | ok _ _ => rw [hrun] at h1; exact False.elim h1
  | error e t' =>
    rw [hrun] at h1
    have hEq2 : SailME.run
        ((liftM (AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 crn op2 crm t false tx) :
          SailME Unit Unit) >>= k) s = .error e t' := by
      simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind,
        liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
        ExceptT.run, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind, hEq, hrun]
    rw [hEq2]
    cases e with
    | User eu => exact h1
    | _ => exact h1

theorem gtmeAt_bind_restoringXt_pure {W : Footprint} {sX : State} {E : State → Prop}
    {r0 : Regs} {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3}
    {crm : BitVec 4} {t : Int} {tx : BitVec 64}
    (hm : GT W sX E (AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t)) :
    GTMEAt W sX E r0
      ((liftM (AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 crn op2 crm t false tx) :
        SailME Unit Unit) >>= fun _ => pure ()) := by
  intro s hs _
  have hEq : AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 crn op2 crm t false tx s =
      AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t s :=
    restoringXt_false_eq el op0 op1 crn op2 crm t tx s
  have h1 := hm s hs
  have hEq2 : SailME.run
      ((liftM (AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 crn op2 crm t false tx) :
        SailME Unit Unit) >>= fun _ => pure ()) s =
      AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t s := by
    simp only [SailME.run, PreSail.PreSailME.run, bind, ExceptT.bind, ExceptT.bindCont,
      liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
      ExceptT.run, ExceptT.mk, Functor.map, EStateM.map, EStateM.bind, pure, ExceptT.pure,
      EStateM.pure, hEq]
    cases AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t s <;> rfl
  rw [hEq2]; exact h1


end IsaWitness.ModelIface.Step.SysReg.WrapWrite
