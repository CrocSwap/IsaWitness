/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.Replay
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6SysReg.WrapWriteKit
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.UnallocatedSystemWrite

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
set_option maxRecDepth 8000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]

theorem bumpsState_mt_r (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).mem = s.mem ∧ (BtiStep.bumpsState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ ks ih => exact ih _

theorem noOk_of_unalloc_read {W : Footprint} {sX : State} {E : State → Prop}
    (op0 : BitVec 2) (op1 op2 : BitVec 3) (crn crm : BitVec 4) (t : Int)
    (hn0 : crn ≠ 0#4) (h11 : crn ≠ 11#4) (h15 : crn ≠ 15#4) :
    GTNoOk W sX E (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm true t) := by
  intro s hs
  rw [unallocatedSysRegAccess_ordinary true op0 op1 op2 crn crm t s
    hs.1.1.1.1.user (.inr (.inr hn0)) h11 h15]
  refine ⟨by decide, ?_⟩
  simp only [IsExceptionTaken, ↓reduceIte]
  have h1 := bumpsState_mt_r (el2Sites s.regs) (bumpState 2888 s)
  have h2 := BtiStep.bumpsState_regs (el2Sites s.regs) (bumpState 2888 s)
  exact weakOfInv (sI_same s _ h2 h1.1 h1.2 hs)

theorem agr_hit0 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (h0 : AArch64_AutoGen_SysRegRead__seg0 el op0 op1 crn op2 crm t = (h >>= fun _ => pure false))
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := hh s hs
  unfold AArch64_AutoGen_SysRegRead
  rw [h0]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  cases hrun : h s with
  | ok _ _ => rw [hrun] at hr; exact False.elim hr
  | error e t' => rw [hrun] at hr; exact hr

theorem agr_hit1 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (h0 : AArch64_AutoGen_SysRegRead__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegRead__seg1 el op0 op1 crn op2 crm t = (h >>= fun _ => pure false))
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := hh s hs
  unfold AArch64_AutoGen_SysRegRead
  rw [h0, h1]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  cases hrun : h s with
  | ok _ _ => rw [hrun] at hr; exact False.elim hr
  | error e t' => rw [hrun] at hr; exact hr

theorem agr_hit2 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (h0 : AArch64_AutoGen_SysRegRead__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegRead__seg1 el op0 op1 crn op2 crm t = pure true)
    (h2 : AArch64_AutoGen_SysRegRead__seg2 el op0 op1 crn op2 crm t = (h >>= fun _ => pure false))
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := hh s hs
  unfold AArch64_AutoGen_SysRegRead
  rw [h0, h1, h2]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  cases hrun : h s with
  | ok _ _ => rw [hrun] at hr; exact False.elim hr
  | error e t' => rw [hrun] at hr; exact hr

theorem agr_hit3 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (h0 : AArch64_AutoGen_SysRegRead__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegRead__seg1 el op0 op1 crn op2 crm t = pure true)
    (h2 : AArch64_AutoGen_SysRegRead__seg2 el op0 op1 crn op2 crm t = pure true)
    (h3 : AArch64_AutoGen_SysRegRead__seg3 el op0 op1 crn op2 crm t = (h >>= fun _ => pure false))
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := hh s hs
  unfold AArch64_AutoGen_SysRegRead
  rw [h0, h1, h2, h3]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  cases hrun : h s with
  | ok _ _ => rw [hrun] at hr; exact False.elim hr
  | error e t' => rw [hrun] at hr; exact hr

theorem agr_hit4 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (h0 : AArch64_AutoGen_SysRegRead__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegRead__seg1 el op0 op1 crn op2 crm t = pure true)
    (h2 : AArch64_AutoGen_SysRegRead__seg2 el op0 op1 crn op2 crm t = pure true)
    (h3 : AArch64_AutoGen_SysRegRead__seg3 el op0 op1 crn op2 crm t = pure true)
    (h4 : AArch64_AutoGen_SysRegRead__seg4 el op0 op1 crn op2 crm t = (h >>= fun _ => pure false))
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := hh s hs
  unfold AArch64_AutoGen_SysRegRead
  rw [h0, h1, h2, h3, h4]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  cases hrun : h s with
  | ok _ _ => rw [hrun] at hr; exact False.elim hr
  | error e t' => rw [hrun] at hr; exact hr

theorem agr_hit5 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (h0 : AArch64_AutoGen_SysRegRead__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegRead__seg1 el op0 op1 crn op2 crm t = pure true)
    (h2 : AArch64_AutoGen_SysRegRead__seg2 el op0 op1 crn op2 crm t = pure true)
    (h3 : AArch64_AutoGen_SysRegRead__seg3 el op0 op1 crn op2 crm t = pure true)
    (h4 : AArch64_AutoGen_SysRegRead__seg4 el op0 op1 crn op2 crm t = pure true)
    (h5 : AArch64_AutoGen_SysRegRead__seg5 el op0 op1 crn op2 crm t = (h >>= fun _ => pure false))
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := hh s hs
  unfold AArch64_AutoGen_SysRegRead
  rw [h0, h1, h2, h3, h4, h5]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  cases hrun : h s with
  | ok _ _ => rw [hrun] at hr; exact False.elim hr
  | error e t' => rw [hrun] at hr; exact hr

theorem agr_hit6 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (h0 : AArch64_AutoGen_SysRegRead__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegRead__seg1 el op0 op1 crn op2 crm t = pure true)
    (h2 : AArch64_AutoGen_SysRegRead__seg2 el op0 op1 crn op2 crm t = pure true)
    (h3 : AArch64_AutoGen_SysRegRead__seg3 el op0 op1 crn op2 crm t = pure true)
    (h4 : AArch64_AutoGen_SysRegRead__seg4 el op0 op1 crn op2 crm t = pure true)
    (h5 : AArch64_AutoGen_SysRegRead__seg5 el op0 op1 crn op2 crm t = pure true)
    (h6 : AArch64_AutoGen_SysRegRead__seg6 el op0 op1 crn op2 crm t = (h >>= fun _ => pure false))
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := hh s hs
  unfold AArch64_AutoGen_SysRegRead
  rw [h0, h1, h2, h3, h4, h5, h6]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  cases hrun : h s with
  | ok _ _ => rw [hrun] at hr; exact False.elim hr
  | error e t' => rw [hrun] at hr; exact hr

theorem agr_hit7 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (h0 : AArch64_AutoGen_SysRegRead__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegRead__seg1 el op0 op1 crn op2 crm t = pure true)
    (h2 : AArch64_AutoGen_SysRegRead__seg2 el op0 op1 crn op2 crm t = pure true)
    (h3 : AArch64_AutoGen_SysRegRead__seg3 el op0 op1 crn op2 crm t = pure true)
    (h4 : AArch64_AutoGen_SysRegRead__seg4 el op0 op1 crn op2 crm t = pure true)
    (h5 : AArch64_AutoGen_SysRegRead__seg5 el op0 op1 crn op2 crm t = pure true)
    (h6 : AArch64_AutoGen_SysRegRead__seg6 el op0 op1 crn op2 crm t = pure true)
    (h7 : AArch64_AutoGen_SysRegRead__seg7 el op0 op1 crn op2 crm t = (h >>= fun _ => pure false))
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := hh s hs
  unfold AArch64_AutoGen_SysRegRead
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  cases hrun : h s with
  | ok _ _ => rw [hrun] at hr; exact False.elim hr
  | error e t' => rw [hrun] at hr; exact hr

theorem agr_hit8 {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    {h : SailM Unit}
    (h0 : AArch64_AutoGen_SysRegRead__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegRead__seg1 el op0 op1 crn op2 crm t = pure true)
    (h2 : AArch64_AutoGen_SysRegRead__seg2 el op0 op1 crn op2 crm t = pure true)
    (h3 : AArch64_AutoGen_SysRegRead__seg3 el op0 op1 crn op2 crm t = pure true)
    (h4 : AArch64_AutoGen_SysRegRead__seg4 el op0 op1 crn op2 crm t = pure true)
    (h5 : AArch64_AutoGen_SysRegRead__seg5 el op0 op1 crn op2 crm t = pure true)
    (h6 : AArch64_AutoGen_SysRegRead__seg6 el op0 op1 crn op2 crm t = pure true)
    (h7 : AArch64_AutoGen_SysRegRead__seg7 el op0 op1 crn op2 crm t = pure true)
    (h8 : AArch64_AutoGen_SysRegRead__seg8 el op0 op1 crn op2 crm t = (h >>= fun _ => pure false))
    (hh : GTNoOk W sX E h) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := hh s hs
  unfold AArch64_AutoGen_SysRegRead
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  cases hrun : h s with
  | ok _ _ => rw [hrun] at hr; exact False.elim hr
  | error e t' => rw [hrun] at hr; exact hr

theorem agr_unalloc {W : Footprint} {sX : State} {E : State → Prop}
    {el op0 : BitVec 2} {op1 : BitVec 3} {crn : BitVec 4} {op2 : BitVec 3} {crm : BitVec 4} {t :
      Int}
    (h0 : AArch64_AutoGen_SysRegRead__seg0 el op0 op1 crn op2 crm t = pure true)
    (h1 : AArch64_AutoGen_SysRegRead__seg1 el op0 op1 crn op2 crm t = pure true)
    (h2 : AArch64_AutoGen_SysRegRead__seg2 el op0 op1 crn op2 crm t = pure true)
    (h3 : AArch64_AutoGen_SysRegRead__seg3 el op0 op1 crn op2 crm t = pure true)
    (h4 : AArch64_AutoGen_SysRegRead__seg4 el op0 op1 crn op2 crm t = pure true)
    (h5 : AArch64_AutoGen_SysRegRead__seg5 el op0 op1 crn op2 crm t = pure true)
    (h6 : AArch64_AutoGen_SysRegRead__seg6 el op0 op1 crn op2 crm t = pure true)
    (h7 : AArch64_AutoGen_SysRegRead__seg7 el op0 op1 crn op2 crm t = pure true)
    (h8 : AArch64_AutoGen_SysRegRead__seg8 el op0 op1 crn op2 crm t = pure true)
    (h9 : AArch64_AutoGen_SysRegRead__seg9 el op0 op1 crn op2 crm t =
      AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm true t)
    (hn0 : crn ≠ 0#4) (h11 : crn ≠ 11#4) (h15 : crn ≠ 15#4) :
    GTNoOk W sX E (AArch64_AutoGen_SysRegRead el op0 op1 crn op2 crm t) := by
  intro s hs
  have hr := noOk_of_unalloc_read (W := W) (sX := sX) (E := E) op0 op1 op2 crn crm t hn0 h11 h15 s
    hs
  unfold AArch64_AutoGen_SysRegRead
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp only [bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte]
  exact hr

/-! ## Head-only O(1) `GTNoOkAt` combinators for PMU Read handlers -/

def GTNoOkAt (W : Footprint) (sX : State) (E : State → Prop) (r0 : Regs) (m : SailM Unit) : Prop :=
  ∀ s, ExecInvW W sX s → s.regs = r0 →
    match m s with
    | .ok _ _ => False
    | .error (.User e) t =>
      (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true ∧
      (if IsExceptionTaken e then E t else Weak W sX t)
    | .error _ _ => False

theorem gtNoOk_of_at {W : Footprint} {sX : State} {E : State → Prop} {m : SailM Unit}
    (h : ∀ s, ExecInvW W sX s → GTNoOkAt W sX E s.regs m) : GTNoOk W sX E m :=
  fun s hs => h s hs s hs rfl

theorem noOk_bind_assoc {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs} {α β : Type}
    (a : SailM α) (f : α → SailM β) (g : β → SailM Unit)
    (h : GTNoOkAt W sX E r0 (a >>= fun x => f x >>= g)) :
    GTNoOkAt W sX E r0 ((a >>= f) >>= g) := by
  intro s hs hr; have h1 := h s hs hr
  simp only [bind, EStateM.bind] at h1 ⊢
  cases ha : a s with
  | ok v t => simp only [ha] at h1 ⊢; exact h1
  | error e t => simp only [ha] at h1 ⊢; exact h1

theorem noOk_bind_pure {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs} {α : Type}
    (v : α) (k : α → SailM Unit) (hk : GTNoOkAt W sX E r0 (k v)) :
    GTNoOkAt W sX E r0 (pure v >>= k) := hk

theorem noOk_bind_ps {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs} {α : Type}
    {a : SailM α} (ha : Ps W sX a) (k : α → SailM Unit)
    (hk : ∀ v, GTNoOkAt W sX E r0 (k v)) :
    GTNoOkAt W sX E r0 (a >>= k) := by
  intro s hs hr
  obtain ⟨v, t, h1, hr1, hm1, ht1⟩ := ha s hs
  have hEq : (a >>= k) s = k v t := by simp only [bind, EStateM.bind, h1]
  rw [hEq]; exact hk v t (sI_same s t hr1 hm1 ht1 hs) (hr1.trans hr)

theorem noOk_bind_readPSTATE {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    (k : ProcState → SailM Unit)
    (hk : ∀ p : ProcState, p.EL = EL0 → GTNoOkAt W sX E r0 (k p)) :
    GTNoOkAt W sX E r0 (readReg Register.PSTATE >>= k) := by
  intro s hs hr
  have hEq : (readReg Register.PSTATE >>= k) s = k s.regs.PSTATE s := by
    simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe,
      MonadState.get, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Register.PSTATE]
  rw [hEq]; exact hk s.regs.PSTATE hs.1.1.1.1.user.el0 s hs hr

theorem noOk_bind_readPMUSERENR {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    (ctx : SysRegCtx W sX E) (k : BitVec 64 → SailM Unit)
    (hk : ∀ v : BitVec 64,
      _get_PMUSERENR_EL0_Type_EN v = 0#1 →
      _get_PMUSERENR_EL0_Type_ER v = 0#1 →
      _get_PMUSERENR_EL0_Type_UEN v = 0#1 →
      GTNoOkAt W sX E r0 (k v)) :
    GTNoOkAt W sX E r0 (readReg Register.PMUSERENR_EL0 >>= k) := by
  intro s hs hr
  have hEq : (readReg Register.PMUSERENR_EL0 >>= k) s = k (Register.PMUSERENR_EL0.get s.regs) s :=
    by
    simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe,
      MonadState.get, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  rw [hEq]
  have ⟨hen, her, _, huen⟩ := ctx.perfOff s hs
  exact hk _ hen her huen s hs hr

theorem noOk_bind_halted {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    (k : Bool → SailM Unit) (hk : GTNoOkAt W sX E r0 (k false)) :
    GTNoOkAt W sX E r0 (Halted () >>= k) := by
  intro s hs hr
  have hhalt : Halted () s = .ok false s := by
    rw [IsaWitness.Std.halted_run s, IsaWitness.Std.UserView.haltedAt_of_off hs.1.1.1.1.off]
  have hEq : (Halted () >>= k) s = k false s := by simp only [bind, EStateM.bind, hhalt]
  rw [hEq]; exact hk s hs hr

theorem ps_edscr_read {W : Footprint} {sX : State} : Ps W sX (EDSCR_read ()) := by
  intro s _
  unfold EDSCR_read
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe,
    MonadState.get, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  exact ⟨_, s, rfl, rfl, rfl, trivial⟩

theorem noOk_bind_feature {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    (f : Feature) (k : Bool → SailM Unit)
    (hk : GTNoOkAt W sX E r0 (k (featureAt r0 f))) :
    GTNoOkAt W sX E r0 (IsFeatureImplemented f >>= k) := by
  intro s hs hr
  have hf : IsFeatureImplemented f s = .ok (featureAt r0 f) s := by
    change EStateM.Result.ok (featureAt s.regs f) s = _; rw [hr]
  have hEq : (IsFeatureImplemented f >>= k) s = k (featureAt r0 f) s := by
    simp only [bind, EStateM.bind, hf]
  rw [hEq]; exact hk s hs hr

theorem noOk_bind_el2Enabled {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    (k : Bool → SailM Unit)
    (hk : ∀ b, (b = true → SimdAccess.el2At sX.regs = true) → GTNoOkAt W sX E r0 (k b)) :
    GTNoOkAt W sX E r0 (EL2Enabled () >>= k) := by
  intro s hs hr
  have hrun := IsaWitness.Std.Mem.el2_run s.regs hs.1.1.1.1.user.noAArch32Above
    hs.1.1.1.1.user.aa64el0 s rfl
  have hEq : (EL2Enabled () >>= k) s = k (SimdAccess.el2At s.regs) (skipState (el2Sites s.regs) s)
    := by
    simp only [bind, EStateM.bind, hrun]
  rw [hEq]
  have hmte : (skipState (el2Sites s.regs) s).mem = s.mem ∧
      (skipState (el2Sites s.regs) s).tags = s.tags := by
    unfold skipState; exact bumpsState_mt_r (el2Sites s.regs) s
  have hs1 : ExecInvW W sX (skipState (el2Sites s.regs) s) :=
    sI_same s _ (skipState_regs _ _) hmte.1 hmte.2 hs
  exact hk (SimdAccess.el2At s.regs) (fun hb => by rw [← el2At_of_execInvW hs]; exact hb)
    _ hs1 ((skipState_regs _ _).trans hr)

theorem noOk_ite_true {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {c : Bool} {a b : SailM Unit} (hc : c = true) (ha : GTNoOkAt W sX E r0 a) :
    GTNoOkAt W sX E r0 (if c = true then a else b) := by
  simp only [hc, ↓reduceIte]; exact ha

theorem noOk_ite_false {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {c : Bool} {a b : SailM Unit} (hc : c = false) (hb : GTNoOkAt W sX E r0 b) :
    GTNoOkAt W sX E r0 (if c = true then a else b) := by
  simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hb

theorem noOk_bind_ite_true {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs} {α : Type}
    {c : Bool} {a b : SailM α} {k : α → SailM Unit} (hc : c = true)
    (ha : GTNoOkAt W sX E r0 (a >>= k)) :
    GTNoOkAt W sX E r0 ((if c = true then a else b) >>= k) := by
  simp only [hc, ↓reduceIte]; exact ha

theorem noOk_bind_ite_false {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs} {α : Type}
    {c : Bool} {a b : SailM α} {k : α → SailM Unit} (hc : c = false)
    (hb : GTNoOkAt W sX E r0 (b >>= k)) :
    GTNoOkAt W sX E r0 ((if c = true then a else b) >>= k) := by
  simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hb

theorem noOk_trap_el2_or_el1 {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    (hTrap : SysTrapExc W sX E) (b : Bool) (hb : b = true → SimdAccess.el2At sX.regs = true)
    (tge : BitVec 1) :
    GTNoOkAt W sX E r0
      (if (b && (tge == 1#1)) = true then
        AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8)
      else
        AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x18#8)) := by
  cases hbc : (b && (tge == 1#1)) with
  | true =>
    simp only [↓reduceIte]
    have hb1 : b = true := (Bool.and_eq_true _ _ |>.mp hbc).1
    intro s hs _
    have h24 : (↑(24#8).toNat : Int) = 24 := by decide
    rw [h24]
    obtain ⟨final, htr, hE⟩ := hTrap EL2 24 (Or.inr (Or.inl ⟨rfl, hb hb1⟩)) (by decide) s hs
    rw [htr]; exact ⟨rfl, by simp only [IsExceptionTaken, ↓reduceIte]; exact hE⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro s hs _
    have h24 : (↑(24#8).toNat : Int) = 24 := by decide
    rw [h24]
    obtain ⟨final, htr, hE⟩ := hTrap EL1 24 (Or.inl rfl) (by decide) s hs
    rw [htr]; exact ⟨rfl, by simp only [IsExceptionTaken, ↓reduceIte]; exact hE⟩

theorem noOk_bind_feature_cases {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    (f : Feature) (k : Bool → SailM Unit)
    (ht : featureAt r0 f = true → GTNoOkAt W sX E r0 (k true))
    (hf : featureAt r0 f = false → GTNoOkAt W sX E r0 (k false)) :
    GTNoOkAt W sX E r0 (IsFeatureImplemented f >>= k) := by
  cases h : featureAt r0 f with
  | true => exact noOk_bind_feature f k (by rw [h]; exact ht h)
  | false => exact noOk_bind_feature f k (by rw [h]; exact hf h)

macro "proj_pmev_read_noOk" ctx:ident hTrap:ident hfn:ident : tactic => do
  -- Counter reads and type/filter reads have different control flow.
  -- Each path records the corresponding rec_repeat indices for the rule table below.
  let counter := hfn.getId.eraseMacroScopes.getString!.startsWith "PMEVCNTR_"
  let digits (xs : Array Nat) : Array (Lean.TSyntax `num) :=
    xs.map fun i => Lean.Syntax.mkNumLit (toString i)
  let path0 := digits (if counter then
    #[2, 4, 6, 6, 6, 6, 6, 0, 5, 11, 0, 1, 0, 1, 12, 0, 1, 1, 9, 0, 13]
    else #[2, 4, 6, 3, 6, 6, 6, 6, 0, 5, 11, 0, 1, 0, 1, 12, 0, 1, 1, 9, 0, 13])
  let path1 := digits (if counter then
    #[5, 0, 0, 2, 0, 2, 0, 2, 1, 5, 1, 4, 0, 3, 1, 6]
    else #[5, 0, 0, 2, 0, 2, 1, 5, 1, 4, 0, 3, 1, 6])
  let path2 := digits (if counter then
    #[8, 0, 1, 8, 0, 2, 0, 1, 9, 0, 3, 0, 3, 1, 5, 0, 4, 1, 11]
    else #[8, 0, 1, 8, 0, 2, 0, 1, 1, 10, 0, 4, 1, 11])
  `(tactic| (
  refine gtNoOk_of_at fun s0 _ => ?_
  unfold $hfn
  have hEL0 : (EL0 == EL0) = true := by decide
  have h000 : (0#1 +++ (0#1 +++ 0#1) == 0b000#3) = true := by decide
  have h00 : (0#1 +++ 0#1 == 0b00#2) = true := by decide
  have h01 : (0#1 == 0#1) = true := by decide
  replay_first #[$path0,*] [
    (with_reducible apply noOk_bind_assoc),
    (with_reducible apply noOk_bind_pure),
    ((with_reducible apply noOk_bind_readPSTATE); intro _ hEL; try simp only [hEL, hEL0,
      ↓reduceIte]),
    ((with_reducible apply noOk_bind_readPMUSERENR $ctx); intro _ hen her huen; try simp only
      [hen, her, huen, h000, h00, h01, ↓reduceIte]),
    ((with_reducible apply noOk_bind_ps ps_edscr_read); intro _),
    (with_reducible apply noOk_bind_halted),
    ((with_reducible apply noOk_bind_ps (ps_readReg _)); intro _),
    (with_reducible apply noOk_ite_true rfl),
    (with_reducible apply noOk_ite_false rfl),
    (with_reducible apply noOk_ite_false (Bool.false_and _)),
    (with_reducible apply noOk_bind_ite_true rfl),
    (with_reducible apply noOk_bind_ite_false rfl),
    (with_reducible apply noOk_bind_ite_false (Bool.false_and _))]
  with_reducible apply noOk_bind_feature_cases
  · intro hft
    replay_first #[$path1,*] [
      (with_reducible apply noOk_bind_assoc),
      (with_reducible apply noOk_bind_pure),
      ((with_reducible apply noOk_bind_readPMUSERENR $ctx); intro _ hen her huen; try simp only
        [hen, her, huen, h000, h00, h01, ↓reduceIte]),
      ((with_reducible apply noOk_bind_el2Enabled); intro b hb),
      (with_reducible apply noOk_ite_true rfl),
      (with_reducible apply noOk_bind_ite_true rfl),
      exact noOk_trap_el2_or_el1 $hTrap _ ‹_› _]
  · intro hff
    replay_first #[$path2,*] [
      (with_reducible apply noOk_bind_assoc),
      (with_reducible apply noOk_bind_pure),
      ((with_reducible apply noOk_bind_feature); rw [hff]),
      ((with_reducible apply noOk_bind_readPMUSERENR $ctx); intro _ hen her huen; try simp only
        [hen, her, huen, h000, h00, h01, ↓reduceIte]),
      ((with_reducible apply noOk_bind_el2Enabled); intro b hb),
      (with_reducible apply noOk_ite_true rfl),
      (with_reducible apply noOk_ite_false rfl),
      (with_reducible apply noOk_bind_ite_true rfl),
      (with_reducible apply noOk_bind_ite_false rfl),
      (with_reducible apply noOk_bind_ite_true Bool.not_false),
      (with_reducible apply noOk_ite_true (show (!false && true) = true by decide)),
      exact noOk_trap_el2_or_el1 $hTrap _ ‹_› _]))

theorem noOk_bind_readReg_at {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {α : Type} (r : RegisterRef Regs α) (k : α → SailM Unit)
    (hk : GTNoOkAt W sX E r0 (k (r.get r0))) :
    GTNoOkAt W sX E r0 (readReg r >>= k) := by
  intro s hs hr
  have hEq : (readReg r >>= k) s = k (r.get r0) s := by
    simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe,
      MonadState.get, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hr]
  rw [hEq]; exact hk s hs hr

theorem pmxevtyper_el0_read_noOk {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E) (hTrap : SysTrapExc W sX E) (el op0 : BitVec 2)
    (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    GTNoOk W sX E (PMXEVTYPER_EL0_SysRegRead_822f8e38c465529c el op0 op1 crn op2 crm t) := by
  refine gtNoOk_of_at fun s0 _ => ?_
  unfold PMXEVTYPER_EL0_SysRegRead_822f8e38c465529c
  have hEL0 : (EL0 == EL0) = true := by decide
  have h00 : (0#1 +++ 0#1 == 0b00#2) = true := by decide
  have h01 : (0#1 == 0#1) = true := by decide
  repeat (first
    | (with_reducible apply noOk_bind_assoc)
    | (with_reducible apply noOk_bind_pure)
    | ((with_reducible apply noOk_bind_readPSTATE); intro _ hEL; try simp only [hEL, hEL0,
      ↓reduceIte])
    | ((with_reducible apply noOk_bind_readPMUSERENR ctx); intro _ hen her huen;
        try simp only [hen, her, huen, h00, h01, ↓reduceIte])
    | ((with_reducible apply noOk_bind_ps ps_edscr_read); intro _)
    | (with_reducible apply noOk_bind_readReg_at))
  have hw10_false :
      (if ((_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s0.regs)).toNat != 31) = true then
          ((_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s0.regs)).toNat ≥b 31)
        else false) = false := by
    split
    · rename_i hne
      simp only [bne_iff_ne, ne_eq] at hne
      have hlt : (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s0.regs)).toNat < 31 := by
        have := (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s0.regs)).isLt; omega
      simp only [ge_iff_le, decide_eq_false_iff_not, Nat.not_le]; exact hlt
    · rfl
  -- Split on `sel != 31` cleanly
  by_cases hne : ((_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s0.regs)).toNat != 31) = true
  · have hlt : (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s0.regs)).toNat < 31 := by
      simp only [bne_iff_ne, ne_eq] at hne
      have := (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s0.regs)).isLt; omega
    have hge : ((_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s0.regs)).toNat ≥b 31) = false :=
      by
      simp only [ge_iff_le, decide_eq_false_iff_not, Nat.not_le]; exact hlt
    apply noOk_bind_ite_true hne
    apply noOk_bind_assoc; apply noOk_bind_readReg_at; apply noOk_bind_pure
    rw [hge]
    repeat (first
      | (with_reducible apply noOk_bind_assoc)
      | (with_reducible apply noOk_bind_pure)
      | (with_reducible apply noOk_bind_halted)
      | (with_reducible apply noOk_ite_false rfl)
      | (with_reducible apply noOk_ite_false (Bool.false_and _))
      | (with_reducible apply noOk_bind_ite_false rfl)
      | (with_reducible apply noOk_bind_ite_false (Bool.false_and _)))
    with_reducible apply noOk_bind_feature_cases
    · intro hft
      repeat (first
        | (with_reducible apply noOk_bind_assoc)
        | (with_reducible apply noOk_bind_pure)
        | ((with_reducible apply noOk_bind_readPMUSERENR ctx); intro _ hen her huen;
            try simp only [hen, her, huen, h00, h01, ↓reduceIte])
        | ((with_reducible apply noOk_bind_el2Enabled); intro b hb)
        | (with_reducible apply noOk_ite_true rfl)
        | (with_reducible apply noOk_bind_ite_true rfl)
        | exact noOk_trap_el2_or_el1 hTrap _ ‹_› _)
    · intro hff
      repeat (first
        | (with_reducible apply noOk_bind_assoc)
        | (with_reducible apply noOk_bind_pure)
        | ((with_reducible apply noOk_bind_feature); rw [hff])
        | ((with_reducible apply noOk_bind_readPMUSERENR ctx); intro _ hen her huen;
            try simp only [hen, her, huen, h00, h01, ↓reduceIte])
        | ((with_reducible apply noOk_bind_el2Enabled); intro b hb)
        | (with_reducible apply noOk_ite_true rfl)
        | (with_reducible apply noOk_ite_false rfl)
        | (with_reducible apply noOk_bind_ite_true rfl)
        | (with_reducible apply noOk_bind_ite_false rfl)
        | (with_reducible apply noOk_bind_ite_true Bool.not_false)
        | (with_reducible apply noOk_ite_true (show (!false && true) = true by decide))
        | exact noOk_trap_el2_or_el1 hTrap _ ‹_› _)
  · have hnef : ((_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s0.regs)).toNat != 31) = false
    :=
      Bool.eq_false_iff.mpr hne
    apply noOk_bind_ite_false hnef
    repeat (first
      | (with_reducible apply noOk_bind_assoc)
      | (with_reducible apply noOk_bind_pure)
      | (with_reducible apply noOk_bind_halted)
      | (with_reducible apply noOk_ite_false rfl)
      | (with_reducible apply noOk_ite_false (Bool.false_and _))
      | (with_reducible apply noOk_bind_ite_false rfl)
      | (with_reducible apply noOk_bind_ite_false (Bool.false_and _)))
    with_reducible apply noOk_bind_feature_cases
    · intro hft
      repeat (first
        | (with_reducible apply noOk_bind_assoc)
        | (with_reducible apply noOk_bind_pure)
        | ((with_reducible apply noOk_bind_readPMUSERENR ctx); intro _ hen her huen;
            try simp only [hen, her, huen, h00, h01, ↓reduceIte])
        | ((with_reducible apply noOk_bind_el2Enabled); intro b hb)
        | (with_reducible apply noOk_ite_true rfl)
        | (with_reducible apply noOk_bind_ite_true rfl)
        | exact noOk_trap_el2_or_el1 hTrap _ ‹_› _)
    · intro hff
      repeat (first
        | (with_reducible apply noOk_bind_assoc)
        | (with_reducible apply noOk_bind_pure)
        | ((with_reducible apply noOk_bind_feature); rw [hff])
        | ((with_reducible apply noOk_bind_readPMUSERENR ctx); intro _ hen her huen;
            try simp only [hen, her, huen, h00, h01, ↓reduceIte])
        | ((with_reducible apply noOk_bind_el2Enabled); intro b hb)
        | (with_reducible apply noOk_ite_true rfl)
        | (with_reducible apply noOk_ite_false rfl)
        | (with_reducible apply noOk_bind_ite_true rfl)
        | (with_reducible apply noOk_bind_ite_false rfl)
        | (with_reducible apply noOk_bind_ite_true Bool.not_false)
        | (with_reducible apply noOk_ite_true (show (!false && true) = true by decide))
        | exact noOk_trap_el2_or_el1 hTrap _ ‹_› _)

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
