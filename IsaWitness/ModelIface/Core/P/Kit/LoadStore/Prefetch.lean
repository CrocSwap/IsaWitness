/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.AddSubExtend.Extend
public import IsaWitness.ModelIface.Core.P.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Prefetch.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Prefetch.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Normal
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Literal
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.RegOffset
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess

public section

/-! # LOAD/STORE kit: prefetch (PRFM, PRFUM)

A prefetch is the single-register body with `MemOp_PREFETCH`: the access descriptor and the base
address (no SP
alignment check), then `Prefetch`, which draws its hint (site 2460) and does nothing else
(`Hint_Prefetch` is a
no-op): `prefetch_run`. The prefetch forms have no writeback.

* `prefetchB_run`: `ldstBody` with `MemOp_PREFETCH` as `prefetchProg`; `prefetchN_run` (PRFUM, the
unscaled
  execute) and `prefetchU_run` (PRFM immediate: `execute_..._immediate_unsigned` is `ldstBody 4678
  4679`,
  `unsigned_eq`); `litPrefetch_run` (PRFM literal, at `PC + offset`) as `litPrefetchProg`;
  `prefetchR_run` (PRFM register: `ExtendReg`,
  then the body at 4546/4547) as `regPrefetchProg`; `rangePrefetch_run` (RPRFM) as
  `rangePrefetchProg`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.SimdAccess (lift_ok)
open IsaWitness.Std.Forms.AddSubExtend (extendSites extendReg_run)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
noncomputable section

/-- `Prefetch`: the hint draw (site 2460), nothing else. -/
theorem prefetch_run (a : BitVec 64) (p : BitVec 5) (s : State) :
    Prefetch a p s = .ok () (bumpState 2460 s) := by
  obtain ⟨v, hv⟩ : ∃ v, undefined_PrefetchHint (nextLabel 2460 s) () (bumpState 2460 s) =
      .ok v (bumpState 2460 s) := ⟨_, rfl⟩
  have label : ((liftM (PreSail.occLabel 2460) : SailME Unit ChoiceLabel) :
      SailM (Except (Sail.Error exception ⊕ Unit) ChoiceLabel)) s = .ok (.ok (nextLabel 2460 s))
          (bumpState 2460 s) :=
    lift_ok _ _ _ _ (occLabel_run _ _)
  have draw : ((liftM (undefined_PrefetchHint (nextLabel 2460 s) ()) : SailME Unit PrefetchHint) :
      SailM (Except (Sail.Error exception ⊕ Unit) PrefetchHint)) (bumpState 2460 s) = .ok (.ok v)
          (bumpState 2460 s) :=
    lift_ok _ _ _ _ hv
  unfold Prefetch SailME.run PreSail.PreSailME.run
  rcases IsaWitness.Std.Regime.bit2_cases (BitVec.setWidth 2 (Sail.BitVec.extractLsb p 4 3)) with
      h | h | h | h <;>
  simp (config := {decide := true}) only [bind, EStateM.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
      ExceptT.bindCont,
    label, draw, h, pure, ExceptT.pure, EStateM.pure, SailME.throw, PreSail.PreSailME.throw] <;> rfl

theorem prefetchB_run (l1 l2 : Nat) (msgS msgZ : String) (dsz regsize : Nat) (Rn : BitVec 5) (offset
    : BitVec 64)
    (post rtU signed : Bool) (t : Nat) (tc : Bool) (s : State) (hm : MemReady s) :
    ldstBody l1 l2 msgS msgZ dsz .MemOp_PREFETCH Rn.toNat false offset post regsize rtU signed t tc
        false false s =
      (prefetchProg l1 l2 Rn tc).run s := by
  unfold ldstBody
  simp only [prefetchProg, Prog.run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState l1 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState l2 (bumpState l1 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState l2 (bumpState l1 s)) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_PREFETCH false (s.regs.PSTATE.EL != EL0) tc
    (bumpState l2 (bumpState l1 s)) hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding
        hm.nRW)).trans ?_
  generalize ht : skipState (accSites (bumpState l2 (bumpState l1 s)).regs)
    (bumpState 769 (bumpState l2 (bumpState l1 s))) = u
  have hru : u.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  have hpf : (MemOp.MemOp_PREFETCH != MemOp.MemOp_PREFETCH) = false := by decide
  by_cases hn : Rn.toNat = 31
  · simp only [hn, hpf, beq_self_eq_true, ↓reduceIte, pbaseProg, bind_assoc, pure_bind,
      Bool.false_eq_true]
    rw [Prog.run_peek]
    refine (bind_okS (IsaWitness.Std.Regs.sp_read_el0 _ (by rw [hru]; exact hm.el0))).trans ?_
    try simp only [Prog.run_bump]
    refine (bind_okS (prefetch_run _ _ _)).trans ?_
    try simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact speTail_run _
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    simp only [hb, hn, ↓reduceIte, pbaseProg, bind_assoc, Bool.false_eq_true]
    rw [Prog.run_peek]
    refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec Rn.toNat u Rn.isLt)).trans ?_
    try simp only [Prog.run_bump]
    refine (bind_okS (prefetch_run _ _ _)).trans ?_
    try simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact speTail_run _

theorem unsigned_eq (datasize : Nat) (memop : MemOp) (n : Nat) (nontemporal : Bool) (offset : BitVec
    64)
    (postindex : Bool) (regsize : Nat) (rt_unknown is_signed : Bool) (t : Nat) (tagchecked
        wb_unknown wback : Bool) :
    execute_aarch64_instrs_memory_single_general_immediate_unsigned datasize memop n nontemporal
        offset
      postindex regsize rt_unknown is_signed t tagchecked wb_unknown wback =
    ldstBody 4678 4679 unsMsgS unsMsgZ datasize memop n nontemporal offset postindex regsize
        rt_unknown is_signed t
      tagchecked wb_unknown wback := by rfl

theorem prefetchN_run (dsz regsize : Nat) (Rn : BitVec 5) (offset : BitVec 64) (signed : Bool) (t :
    Nat) (tc : Bool)
    (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal dsz .MemOp_PREFETCH
        Rn.toNat false
      offset false regsize false signed t tc false false s = (prefetchProg 4614 4615 Rn tc).run s :=
          by
  rw [normal_eq]
  exact prefetchB_run _ _ _ _ dsz regsize Rn offset false false signed t tc s hm

theorem prefetchU_run (dsz regsize : Nat) (Rn : BitVec 5) (offset : BitVec 64) (signed : Bool) (t :
    Nat) (tc : Bool)
    (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_unsigned dsz .MemOp_PREFETCH Rn.toNat
        false
      offset false regsize false signed t tc false false s = (prefetchProg 4678 4679 Rn tc).run s :=
          by
  rw [unsigned_eq]
  exact prefetchB_run _ _ _ _ dsz regsize Rn offset false false signed t tc s hm

theorem litPrefetch_run (n : Nat) (signed : Bool) (offset : BitVec 64) (t : Nat) (s : State) (hm :
    MemReady s) :
    execute_aarch64_instrs_memory_literal_general .MemOp_PREFETCH false offset signed n t false s =
      litPrefetchProg.run s := by
  unfold execute_aarch64_instrs_memory_literal_general
  simp only [litPrefetchProg, Prog.run_peek, Prog.run_bump, accGPRProg_run]
  refine (bind_okS (x := PC_read ()) (a := s.regs._PC) (s' := s) rfl).trans ?_
  refine (bind_dead _ _ s (bumpState 4462 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := bumpState 4462 s)
      rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_PREFETCH false (s.regs.PSTATE.EL != EL0) false
    (bumpState 4462 s) hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  refine (bind_okS (prefetch_run _ _ _)).trans ?_
  exact speTail_run _

theorem litPrefetchProg_reads : litPrefetchProg.Reads ldstReads :=
  .peek (fun _ _ h => IsaWitness.Std.agree_PC h (ldstReads_bti _ (by simp [btiReads]))) fun _ =>
    .bump (accGPRProg_reads _ _ _ fun _ => .bump speTail_reads)

theorem litPrefetchProg_fx : Fx litPrefetchProg :=
  peek_fx fun _ => bump_fx (accGPRProg_fx _ _ _ _ fun _ => bump_fx speTail_fx)

theorem litPrefetchProg_noRaise : litPrefetchProg.NoRaise :=
  .peek fun _ => .bump (accGPRProg_noRaise _ _ _ _ fun _ => .bump speTail_noRaise)

theorem pbaseProg_reads (Rn : BitVec 5) {k : BitVec 64 → Prog} (hk : ∀ v, (k v).Reads ldstReads) :
    (pbaseProg Rn k).Reads ldstReads := by
  unfold pbaseProg
  split
  · exact .peek (fun _ _ h => (sysEq_of_agree h).sp) hk
  · exact .peek (fun _ _ h => IsaWitness.Std.Forms.AddSubShift.rd64_agree Rn (toReadsList h)) hk

theorem pbaseProg_fx (Rn : BitVec 5) {k : BitVec 64 → Prog} (hk : ∀ v, Fx (k v)) : Fx (pbaseProg Rn
    k) := by
  unfold pbaseProg
  split <;> exact ⟨.peek fun _ => (hk _).w, .peek fun _ => (hk _).c, .peek fun _ => (hk _).k⟩

theorem prefetchProg_reads (l1 l2 : Nat) (Rn : BitVec 5) (tc : Bool) : (prefetchProg l1 l2 Rn
    tc).Reads ldstReads :=
  .bump <| .bump <| accGPRProg_reads _ _ _ fun _ => pbaseProg_reads Rn fun _ => .bump speTail_reads

theorem prefetchProg_fx (l1 l2 : Nat) (Rn : BitVec 5) (tc : Bool) : Fx (prefetchProg l1 l2 Rn tc) :=
  bump_fx <| bump_fx <| accGPRProg_fx _ _ _ _ fun _ => pbaseProg_fx Rn fun _ => bump_fx speTail_fx

theorem prefetchR_run (dsz regsize : Nat) (Rn Rm : BitVec 5) (ext : ExtendType) (sh : Nat) (hsh : sh
    ≤ 4)
    (signed : Bool) (t : Nat) (tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_register dsz ext Rm.toNat .MemOp_PREFETCH Rn.toNat
        false false
      regsize false sh signed t tc false false s = (regPrefetchProg Rn Rm tc).run s := by
  rw [reg_eq, regPrefetchProg, Prog.run_peek, run_bumps]
  refine (bind_okS (extendReg_run 64 ext sh Rm (rd64 Rm s.regs) s (by omega) hsh (xm_read Rm
      s))).trans ?_
  exact prefetchB_run _ _ _ _ dsz regsize Rn _ false false signed t tc _ (memReady_regs
      (bumpsState_regs _ _) hm)

theorem regPrefetchProg_reads (Rn Rm : BitVec 5) (tc : Bool) : (regPrefetchProg Rn Rm tc).Reads
    ldstReads :=
  .peek (fun _ _ h => IsaWitness.Std.Forms.AddSubShift.rd64_agree Rm (toReadsList h)) fun _ =>
    bumps_reads _ _ (prefetchProg_reads _ _ _ _)

theorem regPrefetchProg_fx (Rn Rm : BitVec 5) (tc : Bool) : Fx (regPrefetchProg Rn Rm tc) :=
  peek_fx fun _ => bumps_fx _ (prefetchProg_fx _ _ _ _)

theorem rangePrefetch_run (Rn Rm : BitVec 5) (op : BitVec 6) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_range Rm.toNat Rn.toNat op s = (rangePrefetchProg
        Rn Rm).run s := by
  unfold execute_aarch64_instrs_memory_single_general_range rangePrefetchProg pbaseProg
  by_cases h : Rn.toNat = 31
  · simp only [h, ↓reduceIte, beq_self_eq_true, Prog.run_peek, Prog.run_bump]
    refine (bind_okS (IsaWitness.Std.Regs.sp_read_el0 _ hm.el0)).trans ?_
    refine (bind_okS (xm_read Rm s)).trans ?_
    refine (bind_dead _ _ s (bumpState 4739 s) default ?_ ?_).trans ?_
    · exact ⟨_, rfl⟩
    · intro _ _; rfl
    rfl
  · have hb : (Rn.toNat == 31) = false := by simpa using h
    simp only [h, hb, ↓reduceIte, Bool.false_eq_true, Prog.run_peek, Prog.run_bump]
    refine (bind_okS (xm_read Rn s)).trans ?_
    refine (bind_okS (xm_read Rm s)).trans ?_
    refine (bind_dead _ _ s (bumpState 4739 s) default ?_ ?_).trans ?_
    · exact ⟨_, rfl⟩
    · intro _ _; rfl
    rfl

theorem rangePrefetchProg_reads (Rn Rm : BitVec 5) : (rangePrefetchProg Rn Rm).Reads ldstReads :=
  pbaseProg_reads Rn fun _ =>
    .peek (fun _ _ h => IsaWitness.Std.Forms.AddSubShift.rd64_agree Rm (toReadsList h)) fun _ =>
        .bump .done

theorem rangePrefetchProg_fx (Rn Rm : BitVec 5) : Fx (rangePrefetchProg Rn Rm) :=
  pbaseProg_fx Rn fun _ => peek_fx fun _ => bump_fx ⟨.done, .done, .done⟩

theorem rangePrefetchProg_noRaise (Rn Rm : BitVec 5) : (rangePrefetchProg Rn Rm).NoRaise := by
  unfold rangePrefetchProg pbaseProg
  split <;> exact .peek fun _ => .peek fun _ => .bump .done

end
end IsaWitness.Std.LdstKit
