/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.LoadStore.Writeback.Tactic
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Feat

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # LOAD/STORE kit: unprivileged immediate (LDTR*, STTR*)

`execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv` is the single-register
body with draws
4583/4584 and the privilege from `AArch64_IsUnprivAccessPriv`, which at EL0 draws once (site 1676)
and is false
(`unprivPriv_run`). The decodes fix `wback` and `postindex` false and tag-check when `n != 31`.

* `loadUP_run` / `storeUP_run`: the execute as `.bump 4583 (loadProg 4584 1676 ...)` / `.bump 4583
(storeProg ...)`;
  reads and effects are the kit's (`unprivLoad_reads`, `unprivLoad_fx`, ...). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
noncomputable section

theorem uao_run (s : State) : HaveUAOExt () s = .ok (featureAt s.regs .FEAT_UAO) s :=
  IsaWitness.Std.Exception.isFeatureImplemented_query .FEAT_UAO s

/-- At EL0 an unprivileged access is unprivileged: one draw (site 1676), then `false`. -/
theorem unprivPriv_run (s : State) (el0 : s.regs.PSTATE.EL = 0#2) :
    AArch64_IsUnprivAccessPriv () s = .ok false (bumpState 1676 s) := by
  unfold AArch64_IsUnprivAccessPriv
  obtain ⟨v, hv⟩ : ∃ v, undefined_bool_at (nextLabel 1676 s) () (bumpState 1676 s) = .ok v
      (bumpState 1676 s) :=
    ⟨_, rfl⟩
  simp only [bind_assoc]
  rw [bind_okS (occLabel_run 1676 s), bind_okS hv]
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := bumpState 1676 s)
      rfl).trans ?_
  have he : (s.regs.PSTATE.EL == EL0) = true := by simp [el0, EL0]
  simp only [he, ↓reduceIte, pure_bind]
  refine (bind_okS (uao_run _)).trans ?_
  cases featureAt (bumpState 1676 s).regs .FEAT_UAO
  · rfl
  · simp only [↓reduceIte, bind_assoc]
    refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := bumpState 1676 s)
        rfl).trans ?_
    rw [pure_bind]
    by_cases h : (s.regs.PSTATE.UAO == 1#1) = true
    · simp only [h, ↓reduceIte]
      refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := bumpState 1676 s)
          rfl).trans ?_
      simp [el0, EL0, pure, EStateM.pure]
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      rfl

theorem loadUP_run (dsz regsize : Nat) (signed : Bool) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz =
    64)
    (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤ regsize) (Rn Rt : BitVec 5) (offset : BitVec
        64)
    (post wb wbU tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv dsz .MemOp_LOAD
        Rn.toNat false
      offset post regsize false signed Rt.toNat tc wbU wb s =
      (Prog.bump 4583 (loadProg 4584 1676 dsz regsize signed Rn Rt offset post wb wbU tc)).run s :=
          by
  unfold execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
  simp only [loadProg, Prog.run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4583 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4584 (bumpState 4583 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (unprivPriv_run (bumpState 4584 (bumpState 4583 s)) hm.el0)).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_LOAD false false tc
    (bumpState 1676 (bumpState 4584 (bumpState 4583 s))) hm.el0 hm.noAArch32Above hm.aa64el0
        hm.securityEncoding hm.nRW)).trans ?_
  generalize accGPR0 MemOp.MemOp_LOAD false false tc (adDraw (bumpState 1676 (bumpState 4584
      (bumpState 4583 s))))
    (bumpState 1676 (bumpState 4584 (bumpState 4583 s))).regs = acc
  generalize ht : skipState (accSites (bumpState 1676 (bumpState 4584 (bumpState 4583 s))).regs)
    (bumpState 769 (bumpState 1676 (bumpState 4584 (bumpState 4583 s)))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl
                     | rfl <;> (try omega) <;> cases signed <;> cases post <;>
  · by_cases hn : Rn.toNat = 31
    · have hpf : (MemOp.MemOp_LOAD != MemOp.MemOp_PREFETCH) = true := by decide
      simp only [hn, hpf, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
      refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0) (by
          rw [hrt]; exact hm.noAArch32Above)
        (by rw [hrt]; exact hm.aa64el0) ?_
      have hr : (spCheckState t).regs = s.regs := by
          simp [spCheckState, skipState_regs, bump_regs, hrt]
      rw [Prog.run_peek]
      refine (bind_okS (IsaWitness.Std.Regs.sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
      ldst_loadw_tail hRt, hn, (by rw [hr]; exact hm.el0)
    · have hb : (Rn.toNat == 31) = false := by simp [hn]
      simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true]
      rw [Prog.run_peek]
      refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
      ldst_loadw_tail hRt, hn, (by rw [hrt]; exact hm.el0)


theorem storeUP_run (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (regsize : Nat) (Rn
    Rt : BitVec 5)
    (offset : BitVec 64) (post wb wbU rtU tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv dsz .MemOp_STORE
        Rn.toNat false
      offset post regsize rtU false Rt.toNat tc wbU wb s =
      (Prog.bump 4583 (storeProg 4584 1676 dsz Rn Rt offset post wb wbU rtU tc)).run s := by
  unfold execute_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv
  simp only [storeProg, Prog.run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4583 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4584 (bumpState 4583 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (unprivPriv_run (bumpState 4584 (bumpState 4583 s)) hm.el0)).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_STORE false false tc
    (bumpState 1676 (bumpState 4584 (bumpState 4583 s))) hm.el0 hm.noAArch32Above hm.aa64el0
        hm.securityEncoding hm.nRW)).trans ?_
  generalize accGPR0 MemOp.MemOp_STORE false false tc (adDraw (bumpState 1676 (bumpState 4584
      (bumpState 4583 s))))
    (bumpState 1676 (bumpState 4584 (bumpState 4583 s))).regs = acc
  generalize ht : skipState (accSites (bumpState 1676 (bumpState 4584 (bumpState 4583 s))).regs)
    (bumpState 769 (bumpState 1676 (bumpState 4584 (bumpState 4583 s)))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> cases post <;> cases rtU <;>
  · by_cases hn : Rn.toNat = 31
    · have hpf : (MemOp.MemOp_STORE != MemOp.MemOp_PREFETCH) = true := by decide
      simp only [hn, hpf, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
      refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0) (by
          rw [hrt]; exact hm.noAArch32Above)
        (by rw [hrt]; exact hm.aa64el0) ?_
      have hr : (spCheckState t).regs = s.regs := by
          simp [spCheckState, skipState_regs, bump_regs, hrt]
      rw [Prog.run_peek]
      refine (bind_okS (IsaWitness.Std.Regs.sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
      have hel : (spCheckState t).regs.PSTATE.EL = 0#2 := by rw [hr]; exact hm.el0
      ldst_storew_tail hRt, hn, hel
    · have hb : (Rn.toNat == 31) = false := by simp [hn]
      simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true]
      rw [Prog.run_peek]
      refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
      have hel : t.regs.PSTATE.EL = 0#2 := by rw [hrt]; exact hm.el0
      ldst_storew_tail hRt, hn, hel


theorem unprivLoad_reads (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (post wb wbU tc : Bool) :
    (Prog.bump 4583 (loadProg 4584 1676 dsz regsize signed Rn Rt offset post wb wbU tc)).Reads
        ldstReads :=
  .bump (loadProg_reads _ _ _ _ _ _ _ _ _ _ _ _)

theorem unprivStore_reads (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc :
    Bool) :
    (Prog.bump 4583 (storeProg 4584 1676 dsz Rn Rt offset post wb wbU rtU tc)).Reads ldstReads :=
  .bump (storeProg_reads _ _ _ _ _ _ _ _ _ _ _)

theorem unprivLoad_fx (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (post wb wbU tc : Bool) : Fx (Prog.bump 4583 (loadProg 4584 1676 dsz regsize signed Rn Rt offset
        post wb wbU tc)) :=
  bump_fx (loadProg_fx _ _ _ _ _ _ _ _ _ _ _ _)

theorem unprivStore_fx (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc :
    Bool) :
    Fx (Prog.bump 4583 (storeProg 4584 1676 dsz Rn Rt offset post wb wbU rtU tc)) :=
  bump_fx (storeProg_fx _ _ _ _ _ _ _ _ _ _ _)

end
end IsaWitness.Std.LdstKit
