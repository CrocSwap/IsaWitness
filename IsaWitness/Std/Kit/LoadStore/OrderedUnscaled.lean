/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.OrderedUnscaled.Defs
import all IsaWitness.Std.Kit.LoadStore.OrderedUnscaled.Defs
public import IsaWitness.Std.Kit.Memory.Internal.AtomicReads
public import IsaWitness.Std.Kit.FeatureProgram

@[expose] public section

/-!
# LOAD/STORE kit: Unscaled Ordered / RCpc (`LDAPUR*`, `STLUR*`)

Covers `execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl` with
`postindex = false`, `wback = false`, `rt_unknown = false`, `wb_unknown = false`:
* `ldapurLoadProg` / `ldapurLoad_run` / `ldapurLoadProg_reads` (`LDAPUR`, `LDAPURB`, `LDAPURH`, `LDAPURSB`, `LDAPURSH`, `LDAPURSW`)
* `stlurStoreProg` / `stlurStore_run` / `stlurStoreProg_reads` (`STLUR`, `STLURB`, `STLURH`)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.OrderedUnscaled
noncomputable section

theorem btiReads_sub_unscaledReads : ∀ l ∈ BtiStep.btiReads, l ∈ unscaledReads := fun _ hl =>
  List.mem_cons_of_mem _ (btiReads_sub_ldstReads _ hl)

theorem speTail_reads : speTail.Reads unscaledReads := by
  unfold speTail
  refine .test (fun _ _ h => agree_bBool h .SPESampleInFlight (List.mem_cons_of_mem _ (List.mem_append_right _ (by decide))))
    (.setRegs (fun _ _ r r' _ hrr => ?_) .done) .done
  have hsub : r.bank_BitVec_8 .SPESampleSubclass = r'.bank_BitVec_8 .SPESampleSubclass := by
    have := congrArg (fun q : Regs => q.bank_BitVec_8 .SPESampleSubclass) (hrr (.bBitVec_8 .SPESampleSubclass) (List.mem_cons_self ..))
    simpa [Loc.copy] using this
  intro l hl
  simp only [speFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;>
    simp [speGPR, Loc.copy, Register.SPESampleClass, Register.SPESampleSubclass, Register.SPESampleSubclassValid,
      Regs.ref_BitVec_2, Regs.ref_BitVec_8, Regs.ref_Bool, RegMap.set_set_same, hsub]


theorem ldapurLoadProg_reads (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec 64) :
    (ldapurLoadProg dsz regsize signed Rn Rt offset).Reads unscaledReads := by
  unfold ldapurLoadProg
  refine .bump <| .bump <| .bump ?_
  have hnarrow : ∀ {r r' : Regs}, Agree unscaledReads r r' → Agree ldstReads r r' :=
    fun h l hl => h l (List.mem_cons_of_mem _ hl)
  refine .choose fun D => .skip (fun _ _ h => ?_) <| .peek (fun _ _ h => ?_) fun acc => ?_
  · have := accLDAcqPCProg_reads (Rn.toNat != 31) (k := fun _ => .done) (fun _ => .done)
    cases this with | choose hc => cases hc D with | skip hks _ => exact hks _ _ (hnarrow h)
  · have := accLDAcqPCProg_reads (Rn.toNat != 31) (k := fun _ => .done) (fun _ => .done)
    cases this with | choose hc => cases hc D with | skip _ hp => cases hp with | peek hf _ => exact hf _ _ (hnarrow h)
  · have hbase := baseProg_reads Rn (k := fun _ => .done) (fun _ => .done)
    unfold baseProg at hbase ⊢
    by_cases hn : Rn.toNat = 31
    · simp only [hn, ↓reduceIte] at hbase ⊢
      have hsp := spCheckProg_reads (k := .done) .done
      unfold spCheckProg at hsp ⊢
      cases hsp with | bump h1 => cases h1 with | skip hks h2 => cases h2 with | test hc _ _ =>
        exact .bump <| .skip (fun _ _ h => hks _ _ (hnarrow h)) <|
          .test (fun _ _ h => hc _ _ (hnarrow h))
            (.call (fun _ _ _ => rfl) fun _ =>
              .peek (fun _ _ h => agree_SP_EL0 (hnarrow h) (List.mem_append_right _ (by decide))) fun _ =>
                .call (fun _ _ _ => rfl) fun d => (by have hset := setX_reads Rt (loadVal dsz regsize signed (Sail.BitVec.castWidth d)) .done; cases hset with | setRegs hg _ => exact .setRegs (fun _ _ _ _ h1 h2 => hg _ _ _ _ (hnarrow h1) (hnarrow h2)) speTail_reads))
            (.peek (fun _ _ h => agree_SP_EL0 (hnarrow h) (List.mem_append_right _ (by decide))) fun _ =>
              .call (fun _ _ _ => rfl) fun d => (by have hset := setX_reads Rt (loadVal dsz regsize signed (Sail.BitVec.castWidth d)) .done; cases hset with | setRegs hg _ => exact .setRegs (fun _ _ _ _ h1 h2 => hg _ _ _ _ (hnarrow h1) (hnarrow h2)) speTail_reads))
    · simp only [hn, ↓reduceIte] at hbase ⊢
      cases hbase with | peek hf _ =>
        exact .peek (fun _ _ h => hf _ _ (hnarrow h)) fun _ =>
          .call (fun _ _ _ => rfl) fun d => (by have hset := setX_reads Rt (loadVal dsz regsize signed (Sail.BitVec.castWidth d)) .done; cases hset with | setRegs hg _ => exact .setRegs (fun _ _ _ _ h1 h2 => hg _ _ _ _ (hnarrow h1) (hnarrow h2)) speTail_reads)

theorem ldapurLoad_run (dsz regsize : Nat) (signed : Bool)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤ regsize)
    (Rn Rt : BitVec 5) (offset : BitVec 64) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl dsz .MemOp_LOAD Rn.toNat offset
      false regsize false signed Rt.toNat (Rn.toNat != 31) false false s =
      (ldapurLoadProg dsz regsize signed Rn Rt offset).run s := by
  unfold execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl ldapurLoadProg
  dsimp only
  simp only [Prog.run_bump]
  refine (bind_dead _ _ s (bumpState 4398 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4399 (bumpState 4398 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4400 (bumpState 4399 (bumpState 4398 s))) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hm3 : MemReady (bumpState 4400 (bumpState 4399 (bumpState 4398 s))) :=
    memReady_of_regs_eq (s := s) rfl hm
  have hload : (MemOp.MemOp_LOAD == MemOp.MemOp_LOAD) = true := by decide
  have hnpref : (bne MemOp.MemOp_LOAD MemOp.MemOp_PREFETCH) = true := by decide
  simp only [hload, hnpref, ↓reduceIte, Bool.not_false, Bool.false_eq_true, pure_bind,
    accLDAcqPCProg, accDescProg_run, bind_assoc]
  refine (bind_okS (createAccDescLDAcqPC_run (Rn.toNat != 31) _
    hm3.el0 hm3.noAArch32Above hm3.aa64el0 hm3.securityEncoding hm3.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4400 (bumpState 4399 (bumpState 4398 s))).regs)
      (bumpState 769 (bumpState 4400 (bumpState 4399 (bumpState 4398 s))))) :=
    memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm
  refine baseProg_run Rn _ _ _ hmt fun addr t' _ => ?_
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> (try omega) <;> (
    cases signed <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, bind_map_left, Prog.run_call, Call.run, Mem.Call.run]
      show EStateM.bind _ _ _ = _
      simp only [EStateM.bind, dbytes]
      split
      · rename_i v s' hres
        simp (config := { decide := true }) only [hres, setX, Prog.run_setRegs, loadVal, ↓reduceIte,
          Bool.false_eq_true, reduceCtorEq, pure_bind]
        refine (bind_okS (s' := s') (a := ()) ?_).trans ?_
        · simp (config := { decide := true }) [ArmFull.assert, PreSail.assert, pure, EStateM.pure]
        show EStateM.bind _ _ _ = _
        simp only [EStateM.bind]
        first
          | rw [IsaWitness.Std.Regs.x_write64_total_spec _ _ _ hRt]
          | rw [IsaWitness.Std.Regs.x_write32_total_spec _ _ _ hRt]
        simp only []
        rw [speTail_run]
        congr 1
        split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte] <;> rfl
      · rename_i e s' hres
        simp only [hres]))

theorem stlurStoreProg_reads (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) :
    (stlurStoreProg dsz Rn Rt offset).Reads unscaledReads := by
  unfold stlurStoreProg
  refine .bump <| .bump <| .bump ?_
  have hnarrow : ∀ {r r' : Regs}, Agree unscaledReads r r' → Agree ldstReads r r' :=
    fun h l hl => h l (List.mem_cons_of_mem _ hl)
  refine .choose fun D => .skip (fun _ _ h => ?_) <| .peek (fun _ _ h => ?_) fun acc => ?_
  · have := accAcqRelProg_reads .MemOp_STORE (Rn.toNat != 31) (k := fun _ => .done) (fun _ => .done)
    cases this with | choose hc => cases hc D with | skip hks _ => exact hks _ _ (hnarrow h)
  · have := accAcqRelProg_reads .MemOp_STORE (Rn.toNat != 31) (k := fun _ => .done) (fun _ => .done)
    cases this with | choose hc => cases hc D with | skip _ hp => cases hp with | peek hf _ => exact hf _ _ (hnarrow h)
  · have hbase := baseProg_reads Rn (k := fun _ => .done) (fun _ => .done)
    unfold baseProg at hbase ⊢
    by_cases hn : Rn.toNat = 31
    · simp only [hn, ↓reduceIte] at hbase ⊢
      have hsp := spCheckProg_reads (k := .done) .done
      unfold spCheckProg at hsp ⊢
      cases hsp with | bump h1 => cases h1 with | skip hks h2 => cases h2 with | test hc _ _ =>
        exact .bump <| .skip (fun _ _ h => hks _ _ (hnarrow h)) <|
          .test (fun _ _ h => hc _ _ (hnarrow h))
            (.call (fun _ _ _ => rfl) fun _ =>
              .peek (fun _ _ h => agree_SP_EL0 (hnarrow h) (List.mem_append_right _ (by decide))) fun _ =>
                .peek (fun _ _ h => storeData_agree dsz Rt (hnarrow h)) fun _ =>
                  .call (fun _ _ _ => rfl) fun _ => speTail_reads)
            (.peek (fun _ _ h => agree_SP_EL0 (hnarrow h) (List.mem_append_right _ (by decide))) fun _ =>
              .peek (fun _ _ h => storeData_agree dsz Rt (hnarrow h)) fun _ =>
                .call (fun _ _ _ => rfl) fun _ => speTail_reads)
    · simp only [hn, ↓reduceIte] at hbase ⊢
      cases hbase with | peek hf _ =>
        exact .peek (fun _ _ h => hf _ _ (hnarrow h)) fun _ =>
          .peek (fun _ _ h => storeData_agree dsz Rt (hnarrow h)) fun _ =>
            .call (fun _ _ _ => rfl) fun _ => speTail_reads

theorem stlurStore_run (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (regsize : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl dsz .MemOp_STORE Rn.toNat offset
      false regsize false false Rt.toNat (Rn.toNat != 31) false false s =
      (stlurStoreProg dsz Rn Rt offset).run s := by
  unfold execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl stlurStoreProg
  dsimp only
  simp only [Prog.run_bump]
  refine (bind_dead _ _ s (bumpState 4398 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4399 (bumpState 4398 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4400 (bumpState 4399 (bumpState 4398 s))) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hm3 : MemReady (bumpState 4400 (bumpState 4399 (bumpState 4398 s))) :=
    memReady_of_regs_eq (s := s) rfl hm
  have hnl : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  have hst : (MemOp.MemOp_STORE == MemOp.MemOp_STORE) = true := by decide
  have hnpref : (bne MemOp.MemOp_STORE MemOp.MemOp_PREFETCH) = true := by decide
  simp only [hnl, hst, hnpref, ↓reduceIte, Bool.not_false, Bool.false_eq_true, pure_bind,
    accAcqRelProg, accDescProg_run, bind_assoc]
  refine (bind_okS (createAccDescAcqRel_run .MemOp_STORE (Rn.toNat != 31) _
    hm3.el0 hm3.noAArch32Above hm3.aa64el0 hm3.securityEncoding hm3.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4400 (bumpState 4399 (bumpState 4398 s))).regs)
      (bumpState 769 (bumpState 4400 (bumpState 4399 (bumpState 4398 s))))) :=
    memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm
  refine baseProg_run Rn _ _ _ hmt fun addr t' _ => ?_
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> (
    simp only [bind_assoc, bind_map_left, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run, pure_bind]
    first
      | refine (bind_okS (IsaWitness.Std.Regs.x_read8_total_spec _ _ hRt)).trans ?_
      | refine (bind_okS (IsaWitness.Std.Regs.x_read16_total_spec _ _ hRt)).trans ?_
      | refine (bind_okS (IsaWitness.Std.Regs.x_read32_total_spec _ _ hRt)).trans ?_
      | refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec _ _ hRt)).trans ?_
    simp (config := { decide := true }) only [storeData, ↓reduceIte, Sail.BitVec.castWidth_eq, dbytes]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    split
    · rename_i v s' hres
      simp only [hres]
      exact speTail_run s'
    · rename_i e s' hres
      simp only [hres])


end
end IsaWitness.Std.LdstKit.OrderedUnscaled
