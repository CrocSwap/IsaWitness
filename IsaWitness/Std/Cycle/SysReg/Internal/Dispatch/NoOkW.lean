/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.NoOk
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.NoOk
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

/-! The `RMR_EL1/2/3` write encodings never return normally at EL0 (D152, Write side), and the write dispatcher's
bind rule that cuts the `TakeReset` branch after the call (M1549:657). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}
set_option maxHeartbeats 2000000 in
theorem noOk_RMR_EL1 (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hWd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6 el op0 op1 CRn op2 CRm t) := by
  unfold RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6
  sys_steps

set_option maxHeartbeats 2000000 in
theorem noOk_RMR_EL2 (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hWd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (RMR_EL2_SysRegWrite_fb0b01388c042301 el op0 op1 CRn op2 CRm t) := by
  unfold RMR_EL2_SysRegWrite_fb0b01388c042301
  sys_steps

set_option maxHeartbeats 2000000 in
theorem noOk_RMR_EL3 (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hWd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (RMR_EL3_SysRegWrite_d2303115883d7964 el op0 op1 CRn op2 CRm t) := by
  unfold RMR_EL3_SysRegWrite_d2303115883d7964
  sys_steps

theorem g_seg_miss {Pre Is Iw E : State → Prop} {β : Type} {seg : SailM Bool} {k : Bool → SailM β}
    (h : seg = pure true) (hk : G Pre Is Iw E (k true)) : G Pre Is Iw E (seg >>= k) := by
  rw [h]; exact g_pure_bind (Pre := Pre) (Is := Is) (Iw := Iw) (E := E) true hk

theorem g_seg_hit_noOk {Pre Iw E : State → Prop} {β : Type} {H : SailM Unit} {k : Bool → SailM β}
    (hH : G Pre (fun _ => False) Iw E H) :
    G Pre (fun _ => False) Iw E ((H >>= fun _ => (pure false : SailM Bool)) >>= k) :=
  g_bind (Is := fun _ => False) (g_bind (Is := fun _ => False) hH (fun _ _ h => h.elim)) (fun _ _ h => h.elim)

theorem seg0_rmr1 (el : BitVec 2) (t : Int) : AArch64_AutoGen_SysRegWrite__seg0 el 3#2 0#3 12#4 2#3 0#4 t =
    (do RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6 el 3#2 0#3 12#4 2#3 0#4 t; pure false) := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg0, ↓reduceIte]
theorem seg0_rmr2 (el : BitVec 2) (t : Int) : AArch64_AutoGen_SysRegWrite__seg0 el 3#2 4#3 12#4 2#3 0#4 t = pure true := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg0, ↓reduceIte]
theorem seg1_rmr2 (el : BitVec 2) (t : Int) : AArch64_AutoGen_SysRegWrite__seg1 el 3#2 4#3 12#4 2#3 0#4 t =
    (do RMR_EL2_SysRegWrite_fb0b01388c042301 el 3#2 4#3 12#4 2#3 0#4 t; pure false) := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg1, ↓reduceIte]
theorem seg0_rmr3 (el : BitVec 2) (t : Int) : AArch64_AutoGen_SysRegWrite__seg0 el 3#2 6#3 12#4 2#3 0#4 t = pure true := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg0, ↓reduceIte]
theorem seg1_rmr3 (el : BitVec 2) (t : Int) : AArch64_AutoGen_SysRegWrite__seg1 el 3#2 6#3 12#4 2#3 0#4 t = pure true := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg1, ↓reduceIte]
theorem seg2_rmr3 (el : BitVec 2) (t : Int) : AArch64_AutoGen_SysRegWrite__seg2 el 3#2 6#3 12#4 2#3 0#4 t = pure true := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg2, ↓reduceIte]
theorem seg3_rmr3 (el : BitVec 2) (t : Int) : AArch64_AutoGen_SysRegWrite__seg3 el 3#2 6#3 12#4 2#3 0#4 t = pure true := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg3, ↓reduceIte]
theorem seg4_rmr3 (el : BitVec 2) (t : Int) : AArch64_AutoGen_SysRegWrite__seg4 el 3#2 6#3 12#4 2#3 0#4 t =
    (do RMR_EL3_SysRegWrite_d2303115883d7964 el 3#2 6#3 12#4 2#3 0#4 t; pure false) := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg4, ↓reduceIte]

/-- At the `RMR_EL1/2/3` encodings the write dispatcher never returns normally from a strong state. -/
theorem noOk_autoGenWrite_rmr (ctx : SysRegCtx W sX) (el : BitVec 2) (op1 : BitVec 3)
    (h1 : op1 = 0#3 ∨ op1 = 4#3 ∨ op1 = 6#3) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (AArch64_AutoGen_SysRegWrite el 3#2 op1 12#4 2#3 0#4 t) := by
  unfold AArch64_AutoGen_SysRegWrite
  rcases h1 with rfl | rfl | rfl
  · rw [seg0_rmr1]; exact g_seg_hit_noOk (noOk_RMR_EL1 ctx.fp ctx.a64 ctx.wd ctx.t3 el _ _ _ _ _ t)
  · refine g_seg_miss (seg0_rmr2 el t) (g_ite_pos rfl ?_)
    rw [seg1_rmr2]; exact g_seg_hit_noOk (noOk_RMR_EL2 ctx.fp ctx.a64 ctx.wd ctx.t3 el _ _ _ _ _ t)
  · refine g_seg_miss (seg0_rmr3 el t) (g_ite_pos rfl ?_)
    refine g_seg_miss (seg1_rmr3 el t) (g_ite_pos rfl ?_)
    refine g_seg_miss (seg2_rmr3 el t) (g_ite_pos rfl ?_)
    refine g_seg_miss (seg3_rmr3 el t) (g_ite_pos rfl ?_)
    rw [seg4_rmr3]; exact g_seg_hit_noOk (noOk_RMR_EL3 ctx.fp ctx.a64 ctx.wd ctx.t3 el _ _ _ _ _ t)

/-- The write dispatcher's bind rule with the `RMR` cut: the code after the call may assume the encoding is not
`RMR_EL1/2/3` (stated as `AArch64_SysRegWrite`'s own address test, without its trailing data-bit conjunct). -/
theorem ge_sysRegWrite_autoGen_bind_rmr {ε β : Type} (ctx : SysRegCtx W sX) (hOpen : OpenRootsOK W sX)
    (hUnalloc : UnallocOK W sX) (el : BitVec 2) (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    {k : Unit → SailME ε β}
    (hk : ∀ v, ¬ (((((((op0 == 3) && ((crn == (BitVec.toNat 0xC#4)) : Bool)) && (((op1 == 6) || (op1 == 4)) ||
        (op1 == 0))) && (op2 == 2)) && (crm == 0)) : Bool) = true) →
        GE (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (k v)) :
    GE (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
      (monadLift (AArch64_AutoGen_SysRegWrite el (integer_subrange op0 1 0) (integer_subrange op1 2 0)
        (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t) >>= k) := by
  by_cases hc : (((((((op0 == 3) && ((crn == (BitVec.toNat 0xC#4)) : Bool)) && (((op1 == 6) || (op1 == 4)) ||
      (op1 == 0))) && (op2 == 2)) && (crm == 0)) : Bool) = true)
  · have h12 : ((BitVec.toNat 0xC#4 : Nat) : Int) = 12 := rfl
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, h12] at hc
    obtain ⟨⟨⟨⟨rfl, rfl⟩, h1⟩, rfl⟩, rfl⟩ := hc
    have h1' : integer_subrange op1 2 0 = 0#3 ∨ integer_subrange op1 2 0 = 4#3 ∨ integer_subrange op1 2 0 = 6#3 := by
      rcases h1 with (rfl | rfl) | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    have e0 : integer_subrange (3 : Int) 1 0 = 3#2 := rfl
    have e2 : integer_subrange (12 : Int) 3 0 = 12#4 := rfl
    have e3 : integer_subrange (2 : Int) 2 0 = 2#3 := rfl
    have e4 : integer_subrange (0 : Int) 3 0 = 0#4 := rfl
    rw [e0, e2, e3, e4]
    exact ge_bind (ge_monadLift (noOk_autoGenWrite_rmr ctx el _ h1' t)) (fun _ _ h => h.elim) (fun _ h => h.elim)
  · exact ge_bind (ge_monadLift (okT.ArmFull.Functions.AArch64_AutoGen_SysRegWrite ctx hOpen hUnalloc el _ _ _ _ _ t
      ht)) (fun v => hk v hc) (fun _ h => h)

end
end IsaWitness.Std.Cycle.Proof.SysGen
