/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.Writeback.Defs
import all IsaWitness.Std.Kit.LoadStore.Writeback.Defs
public import IsaWitness.Std.Kit.LoadStore.Reads
public import IsaWitness.Std.Kit.LoadStore.Body
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.Std.Base.Regs.SP

public section

/-! # LOAD/STORE kit: writeback

The base-register update of the pre-index and post-index forms (`SP_set` or `X_set n`, the new base UNKNOWN
when the decode's writeback-overlap choice says so), and the general family core for
`execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx` with every decode-time flag symbolic:
`postindex`, `wback`, `wb_unknown`, `rt_unknown` and `tagchecked`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

/-! ## Memory accesses keep EL0 -/

/-- A successful read keeps PSTATE.EL (`UserView.memRead_readCfg`). -/
theorem read_ok_el0 {va : BitVec 64} {size : Nat} {acc : AccessDescriptor} {s t : State} {v : BitVec (size * 8)}
    (h : Mem_read va size acc s = .ok v t) (el0 : s.regs.PSTATE.EL = 0#2) : t.regs.PSTATE.EL = 0#2 := by
  have := congrArg (fun c => c.1) (IsaWitness.Std.UserView.memRead_readCfg va size acc s v t h)
  simp only [IsaWitness.Std.UserView.readCfg] at this
  rw [this, el0]

theorem setX_run (Rn : BitVec 5) (hn : Rn.toNat ≠ 31) (v : BitVec 64) (k : Prog) (m : SailM Unit) (s : State)
    (hk : ∀ t, m t = k.run t) : (X_set (Rn.toNat : Int) 64 v >>= fun _ => m) s = (setX Rn v k).run s := by
  simp only [setX, Prog.run_setRegs]
  rw [bind_okS (IsaWitness.Std.Regs.x_write64_total_spec Rn.toNat v s Rn.isLt)]
  simp only [hn, ↓reduceIte]
  rw [hk]
  congr 2
  simp (config := { decide := true }) only [writeX64, hn, ↓reduceIte]

theorem setSP_run (v : BitVec 64) (k : Prog) (m : SailM Unit) (s : State) (el0 : s.regs.PSTATE.EL = 0#2)
    (hk : ∀ t, m t = k.run t) : (SP_set v >>= fun _ => m) s = (setSP v k).run s := by
  simp only [setSP, Prog.run_setRegs]
  rw [bind_okS (IsaWitness.Std.Regs.sp_set_el0 v s el0)]
  exact hk _

/-- The draw of an UNKNOWN value leaves the state as the label left it. -/
theorem unknown_run (n : Nat) (f : BitVec n → SailM Unit) (g : BitVec (Sail.Int.toNatChecked (n : Int)) → Prog)
    (s : State) (hfg : ∀ v, f (Sail.BitVec.castWidth v) (bumpState 6 s) = (g v).run (bumpState 6 s)) :
    (__UNKNOWN_bits n >>= f) s = (Prog.choose 6 (.bits (Sail.Int.toNatChecked (n : Int))) g).run s := by
  simp only [__UNKNOWN_bits, Prog.run_choose, Undef.run, map_eq_pure_bind, bind_assoc]
  obtain ⟨v, hv⟩ : ∃ v, undefined_bitvector_at (nextLabel 6 s) (Sail.Int.toNatChecked (n : Int))
      (bumpState 6 s) = .ok v (bumpState 6 s) := ⟨_, rfl⟩
  rw [bind_okS (occLabel_run 6 s), bind_okS hv, pure_bind]
  simp only [hv]
  exact hfg v

macro "wb_spe_close" : tactic => `(tactic| (first | exact speTail_run _ | exact fun t => speTail_run t))

/-- The writeback with base `SP`, then the SPE tail (the shape the execute takes once the bind is distributed). -/
theorem wbTailSP_run (Rn : BitVec 5) (hn : Rn.toNat = 31) (wb wbU : Bool) (a : BitVec 64) (s : State)
    (el0 : s.regs.PSTATE.EL = 0#2) :
    (if wb = true then
        ((if wbU = true then __UNKNOWN_bits 64 else pure a) >>= fun x =>
          SP_set x >>= fun _ =>
            readReg Register.SPESampleInFlight >>= fun w =>
              if w = true then SPESampleGeneralPurposeLoadStore () else pure ())
      else
        (readReg Register.SPESampleInFlight >>= fun w =>
          if w = true then SPESampleGeneralPurposeLoadStore () else pure ())) s =
      (wbTail Rn wb wbU a).run s := by
  unfold wbTail setBase
  cases wb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact speTail_run s
  cases wbU
  · simp only [↓reduceIte, Bool.false_eq_true, pure_bind, hn]
    exact setSP_run a speTail _ s el0 speTail_run
  · simp only [↓reduceIte, hn]
    exact unknown_run 64 _ _ s fun v => setSP_run _ speTail _ _ el0 speTail_run

/-- The writeback with base `X[n]`, then the SPE tail. -/
theorem wbTailX_run (Rn : BitVec 5) (hn : Rn.toNat ≠ 31) (wb wbU : Bool) (a : BitVec 64) (s : State) :
    (if wb = true then
        ((if wbU = true then __UNKNOWN_bits 64 else pure a) >>= fun x =>
          X_set (Rn.toNat : Int) 64 x >>= fun _ =>
            readReg Register.SPESampleInFlight >>= fun w =>
              if w = true then SPESampleGeneralPurposeLoadStore () else pure ())
      else
        (readReg Register.SPESampleInFlight >>= fun w =>
          if w = true then SPESampleGeneralPurposeLoadStore () else pure ())) s =
      (wbTail Rn wb wbU a).run s := by
  unfold wbTail setBase
  cases wb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact speTail_run s
  cases wbU
  · simp only [↓reduceIte, Bool.false_eq_true, pure_bind, hn]
    exact setX_run Rn hn a speTail _ s speTail_run
  · simp only [↓reduceIte, hn]
    exact unknown_run 64 _ _ s fun v => setX_run Rn hn _ speTail _ _ speTail_run

/-- The writeback and SPE tail, for either base. -/
macro "ldst_wb_close" hn:term : tactic => `(tactic|
  first
    | rw [wbTailSP_run _ $hn]
    | rw [wbTailX_run _ $hn])

/-- The EL0 side goal of the SP writeback, at the state after the register write. -/
macro "ldst_el0_close" hel:term : tactic => `(tactic|
  first
    | exact $hel
    | (split <;> exact $hel))

/-- The memory read, the register write, the writeback and the SPE tail, after the base address. -/
macro "ldst_loadw_tail" h:term "," hn:term "," hel:term : tactic => `(tactic| (
  simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, bind_assoc, bind_map_left, Prog.run_call,
    Call.run, Mem.Call.run, rd64]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind, dbytes]
  split
  · rename_i v s' hres
    have hel2 := read_ok_el0 hres $hel
    simp (config := { decide := true }) only [hres, setX, Prog.run_setRegs, loadVal, ↓reduceIte, Bool.false_eq_true,
      reduceCtorEq]
    refine (bind_okS (s' := s') (a := ()) ?_).trans ?_
    · simp (config := { decide := true }) [ArmFull.assert, PreSail.assert, pure, EStateM.pure]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    first
      | rw [IsaWitness.Std.Regs.x_write64_total_spec _ _ _ $h]
      | rw [IsaWitness.Std.Regs.x_write32_total_spec _ _ _ $h]
    simp only []
    ldst_wb_close $hn
    · congr 1
      split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte] <;> rfl
    all_goals ldst_el0_close hel2
  · rename_i e s' hres
    simp only [hres]))

theorem loadB_run (l1 l2 : Nat) (msgS msgZ : String) (dsz regsize : Nat) (signed : Bool) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤ regsize) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (post wb wbU tc : Bool) (s : State) (hm : MemReady s) :
    ldstBody l1 l2 msgS msgZ dsz .MemOp_LOAD Rn.toNat false offset post
      regsize false signed Rt.toNat tc wbU wb s =
      (loadProg l1 l2 dsz regsize signed Rn Rt offset post wb wbU tc).run s := by
  unfold ldstBody
  simp only [loadProg, Prog.run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState l1 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState l2 (bumpState l1 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState l2 (bumpState l1 s)) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_LOAD false (s.regs.PSTATE.EL != EL0) tc
    (bumpState l2 (bumpState l1 s)) hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  rw [hp]
  generalize accGPR0 MemOp.MemOp_LOAD false false tc (adDraw (bumpState l2 (bumpState l1 s)))
    (bumpState l2 (bumpState l1 s)).regs = acc
  generalize ht : skipState (accSites (bumpState l2 (bumpState l1 s)).regs)
    (bumpState 769 (bumpState l2 (bumpState l1 s))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> (try omega) <;> cases signed <;> cases post <;>
  · by_cases hn : Rn.toNat = 31
    · have hpf : (MemOp.MemOp_LOAD != MemOp.MemOp_PREFETCH) = true := by decide
      simp only [hn, hpf, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
      refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0) (by rw [hrt]; exact hm.noAArch32Above)
        (by rw [hrt]; exact hm.aa64el0) ?_
      have hr : (spCheckState t).regs = s.regs := by simp [spCheckState, skipState_regs, bump_regs, hrt]
      rw [Prog.run_peek]
      refine (bind_okS (IsaWitness.Std.Regs.sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
      ldst_loadw_tail hRt, hn, (by rw [hr]; exact hm.el0)
    · have hb : (Rn.toNat == 31) = false := by simp [hn]
      simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true]
      rw [Prog.run_peek]
      refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
      ldst_loadw_tail hRt, hn, (by rw [hrt]; exact hm.el0)


/-- After the store data: the memory write, the writeback and the SPE tail. -/
macro "ldst_storew_after" hn:term "," hel:term : tactic => `(tactic| (
  simp (config := { decide := true }) only [storeData, ↓reduceIte, Sail.BitVec.castWidth_eq, dbytes, Prog.run_call,
    Call.run, Mem.Call.run, bind_assoc]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind]
  split
  · rename_i v s' hres
    have hel2 := store_ok_el0 _ _ _ _ _ _ hres $hel
    simp only [hres]
    ldst_wb_close $hn
    all_goals ldst_el0_close hel2
  · rename_i e s' hres
    simp only [hres]))

/-- The store data (`X[t]` or UNKNOWN), the memory write, the writeback and the SPE tail, after the base address. -/
macro "ldst_storew_tail" h:term "," hn:term "," hel:term : tactic => `(tactic| (
  simp (config := { decide := true }) only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, bind_assoc,
    bind_map_left, Prog.run_peek, rd64, reduceCtorEq, storeDataProg]
  first
    | (refine (bind_okS (IsaWitness.Std.Regs.x_read8_total_spec _ _ $h)).trans ?_; ldst_storew_after $hn, $hel)
    | (refine (bind_okS (IsaWitness.Std.Regs.x_read16_total_spec _ _ $h)).trans ?_; ldst_storew_after $hn, $hel)
    | (refine (bind_okS (IsaWitness.Std.Regs.x_read32_total_spec _ _ $h)).trans ?_; ldst_storew_after $hn, $hel)
    | (refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec _ _ $h)).trans ?_; ldst_storew_after $hn, $hel)
    | (refine unknown_run _ _ _ _ (fun v => ?_); ldst_storew_after $hn, $hel)))

theorem storeB_run (l1 l2 : Nat) (msgS msgZ : String) (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (regsize : Nat) (Rn Rt : BitVec 5)
    (offset : BitVec 64) (post wb wbU rtU tc : Bool) (s : State) (hm : MemReady s) :
    ldstBody l1 l2 msgS msgZ dsz .MemOp_STORE Rn.toNat false offset post
      regsize rtU false Rt.toNat tc wbU wb s =
      (storeProg l1 l2 dsz Rn Rt offset post wb wbU rtU tc).run s := by
  unfold ldstBody
  simp only [storeProg, Prog.run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState l1 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState l2 (bumpState l1 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState l2 (bumpState l1 s)) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_STORE false (s.regs.PSTATE.EL != EL0) tc
    (bumpState l2 (bumpState l1 s)) hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  rw [hp]
  generalize accGPR0 MemOp.MemOp_STORE false false tc (adDraw (bumpState l2 (bumpState l1 s)))
    (bumpState l2 (bumpState l1 s)).regs = acc
  generalize ht : skipState (accSites (bumpState l2 (bumpState l1 s)).regs)
    (bumpState 769 (bumpState l2 (bumpState l1 s))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> cases post <;> cases rtU <;>
  · by_cases hn : Rn.toNat = 31
    · have hpf : (MemOp.MemOp_STORE != MemOp.MemOp_PREFETCH) = true := by decide
      simp only [hn, hpf, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
      refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0) (by rw [hrt]; exact hm.noAArch32Above)
        (by rw [hrt]; exact hm.aa64el0) ?_
      have hr : (spCheckState t).regs = s.regs := by simp [spCheckState, skipState_regs, bump_regs, hrt]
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

/-- The immediate execute (`imm_eq`). -/
theorem loadW_run (dsz regsize : Nat) (signed : Bool) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤ regsize) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (post wb wbU tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx dsz .MemOp_LOAD Rn.toNat false offset post
      regsize false signed Rt.toNat tc wbU wb s =
      (loadProg 4463 4464 dsz regsize signed Rn Rt offset post wb wbU tc).run s := by
  rw [imm_eq]
  exact loadB_run _ _ _ _ dsz regsize signed hd hr hfit Rn Rt offset post wb wbU tc s hm

theorem storeW_run (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (regsize : Nat) (Rn Rt : BitVec 5)
    (offset : BitVec 64) (post wb wbU rtU tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx dsz .MemOp_STORE Rn.toNat false offset post
      regsize rtU false Rt.toNat tc wbU wb s =
      (storeProg 4463 4464 dsz Rn Rt offset post wb wbU rtU tc).run s := by
  rw [imm_eq]
  exact storeB_run _ _ _ _ dsz hd regsize Rn Rt offset post wb wbU rtU tc s hm


/-! ## Reads -/

theorem setSP_reads (v : BitVec 64) {k : Prog} (hk : k.Reads ldstReads) : (setSP v k).Reads ldstReads := by
  refine .setRegs (fun _ _ r r' _ _ => ?_) hk
  intro l hl
  simp only [spFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  simp [Loc.copy]

theorem setBase_reads (Rn : BitVec 5) (v : BitVec 64) {k : Prog} (hk : k.Reads ldstReads) :
    (setBase Rn v k).Reads ldstReads := by
  unfold setBase
  split
  · exact setSP_reads v hk
  · exact setX_reads Rn v hk

theorem wbTail_reads (Rn : BitVec 5) (wb wbU : Bool) (a : BitVec 64) : (wbTail Rn wb wbU a).Reads ldstReads := by
  unfold wbTail
  split
  · split
    · exact .choose fun _ => setBase_reads Rn _ speTail_reads
    · exact setBase_reads Rn a speTail_reads
  · exact speTail_reads

theorem loadProg_reads (l1 l2 : Nat) (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (post wb wbU tc : Bool) : (loadProg l1 l2 dsz regsize signed Rn Rt offset post wb wbU tc).Reads ldstReads :=
  .bump <| .bump <| accGPRProg_reads _ _ _ fun _ => baseProg_reads Rn fun _ =>
    .call (fun _ _ _ => rfl) fun _ => setX_reads _ _ (wbTail_reads _ _ _ _)

theorem storeDataProg_reads (dsz : Nat) (Rt : BitVec 5) (rtU : Bool) {k : BitVec dsz → Prog}
    (hk : ∀ d, (k d).Reads ldstReads) : (storeDataProg dsz Rt rtU k).Reads ldstReads := by
  unfold storeDataProg
  split
  · exact .choose fun _ => hk _
  · exact .peek (fun _ _ h => storeData_agree dsz Rt h) hk

theorem storeProg_reads (l1 l2 : Nat) (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc : Bool) :
    (storeProg l1 l2 dsz Rn Rt offset post wb wbU rtU tc).Reads ldstReads :=
  .bump <| .bump <| accGPRProg_reads _ _ _ fun _ => baseProg_reads Rn fun _ =>
    storeDataProg_reads dsz Rt rtU fun _ => .call (fun _ _ _ => rfl) fun _ => wbTail_reads _ _ _ _

end
end IsaWitness.Std.LdstKit
