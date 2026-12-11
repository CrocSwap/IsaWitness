/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
public import IsaWitness.Std.Kit.LoadStore.Align
public import IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.Std.Kit.AddSubShift.Core.Defs
public import IsaWitness.Std.Kit.AddSubShift.Core.Lemmas

public section

/-! # LOAD/STORE kit: single-register transfers

Shared register writes (`setX`, `setSP`), the SPE sample tail every general-purpose load/store ends with
(`speTail`), the base register with the SP alignment check (`baseProg`), and the family core for
`execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx`: the execute every general
unsigned-offset, pre-index and post-index LDR*/STR* decode calls (only PRFM calls the `_unsigned` execute). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

theorem x_frames (d : BitVec 5) (v : BitVec 64) : (xFp d).Frames (writeX64 d v) := by
  intro r
  unfold xFp writeX64 Footprint.restore
  by_cases h : d.toNat < 31
  · have hne : d.toNat ≠ 31 := by omega
    simp [h, hne, Loc.copy, set_back]
  · have he : d.toNat = 31 := by have := d.isLt; omega
    simp [he, Loc.copy]

@[expose]
def setX (d : BitVec 5) (v : BitVec 64) (k : Prog) : Prog :=
  .setRegs (fun _ => writeX64 d v) (xFp d) (fun _ => x_frames d v) k

theorem sp_frames (v : BitVec 64) : spFp.Frames (fun r => { r with SP_EL0 := v }) := by
  intro r; simp [spFp, Footprint.restore, Loc.copy]

@[expose]
def setSP (v : BitVec 64) (k : Prog) : Prog :=
  .setRegs (fun _ r => { r with SP_EL0 := v }) spFp (fun _ => sp_frames v) k

theorem spe_frames : speFp.Frames speGPR := by
  intro r
  simp [speFp, Footprint.restore, Loc.copy, speGPR, Register.SPESampleClass, Register.SPESampleSubclass,
    Register.SPESampleSubclassValid, Regs.ref_BitVec_2, Regs.ref_BitVec_8, Regs.ref_Bool, regmap_set_self]

/-- Every general-purpose load/store ends with the SPE sample, when one is in flight. -/
@[expose]
def speTail : Prog :=
  .test (fun s => Register.SPESampleInFlight.get s.regs)
    (.setRegs (fun _ => speGPR) speFp (fun _ => spe_frames) .done) .done

theorem speTail_run (s : State) :
    (do
      let w ← readReg Register.SPESampleInFlight
      if w then SPESampleGeneralPurposeLoadStore () else pure () : SailM Unit) s = speTail.run s := by
  simp only [speTail, Prog.run_test]
  cases h : Register.SPESampleInFlight.get s.regs <;>
    change s.regs.bank_Bool Bank_Bool.SPESampleInFlight = _ at h
  · simp [bind, EStateM.bind, PreSail.readReg_apply, h, pure, EStateM.pure, Prog.run_done]
  · simp [bind, EStateM.bind, PreSail.readReg_apply, h, Prog.run_setRegs, Prog.run_done,
      SPESampleGeneralPurposeLoadStore, PreSail.writeReg_apply, speGPR]

/-- A step whose value the rest ignores. -/
theorem bind_dead {α β : Type} (x : SailM α) (k : α → SailM β) (s s' : State) (a0 : α)
    (hx : ∃ a, x s = .ok a s') (hk : ∀ a b, k a = k b) : (x >>= k) s = k a0 s' := by
  obtain ⟨a, h⟩ := hx
  rw [bind_okS h, hk a a0]

@[expose]
def loadUProg (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec 64) : Prog :=
  .bump 4463 <| .bump 4464 <|
  accGPRProg .MemOp_LOAD false false (Rn.toNat != 31) fun acc =>
  baseProg Rn fun base =>
  .call (fun _ => .mem (.read (base + offset) (dbytes dsz) acc)) fun d =>
    setX Rt (loadVal dsz regsize signed (Sail.BitVec.castWidth d)) speTail

/-- The memory read, the register write and the SPE tail, after the base address. `h : Rt.toNat < 32`. -/
macro "ldst_load_tail" h:term : tactic => `(tactic| (
  simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, bind_assoc, bind_map_left, Prog.run_call,
    Call.run, Mem.Call.run, rd64]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind, dbytes]
  split
  · rename_i v s' hres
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
    rw [speTail_run]
    congr 1
    split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte] <;> rfl
  · rename_i e s' hres
    simp only [hres]))

theorem loadU_run (dsz regsize : Nat) (signed : Bool) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤ regsize) (Rn Rt : BitVec 5) (offset : BitVec 64) (s : State)
    (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx dsz .MemOp_LOAD Rn.toNat false offset false
      regsize false signed Rt.toNat (Rn.toNat != 31) false false s =
      (loadUProg dsz regsize signed Rn Rt offset).run s := by
  unfold execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
  simp only [loadUProg, Prog.run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4463 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4464 (bumpState 4463 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState 4464 (bumpState 4463 s)) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_LOAD false (s.regs.PSTATE.EL != EL0) (Rn.toNat != 31)
    (bumpState 4464 (bumpState 4463 s)) hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  rw [hp]
  generalize accGPR0 MemOp.MemOp_LOAD false false (Rn.toNat != 31) (adDraw (bumpState 4464 (bumpState 4463 s)))
    (bumpState 4464 (bumpState 4463 s)).regs = acc
  generalize ht : skipState (accSites (bumpState 4464 (bumpState 4463 s)).regs)
    (bumpState 769 (bumpState 4464 (bumpState 4463 s))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> (try omega) <;> cases signed <;>
  · by_cases hn : Rn.toNat = 31
    · have hpf : (MemOp.MemOp_LOAD != MemOp.MemOp_PREFETCH) = true := by decide
      simp only [hn, hpf, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
      refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0) (by rw [hrt]; exact hm.noAArch32Above)
        (by rw [hrt]; exact hm.aa64el0) ?_
      have hr : (spCheckState t).regs = s.regs := by simp [spCheckState, skipState_regs, bump_regs, hrt]
      rw [Prog.run_peek]
      refine (bind_okS (IsaWitness.Std.Regs.sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
      ldst_load_tail hRt
    · have hb : (Rn.toNat == 31) = false := by simp [hn]
      simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true]
      rw [Prog.run_peek]
      refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
      ldst_load_tail hRt


/-- The store data is read after the base address (a `peek`), before the memory call. -/
@[expose]
def storeUProg (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) : Prog :=
  .bump 4463 <| .bump 4464 <|
  accGPRProg .MemOp_STORE false false (Rn.toNat != 31) fun acc =>
  baseProg Rn fun base =>
  .peek (storeData dsz Rt) fun d =>
  .call (fun _ => .mem (.write (base + offset) (dbytes dsz) acc (Sail.BitVec.castWidth d))) fun _ => speTail

/-- The data read, the memory write and the SPE tail, after the base address. `h : Rt.toNat < 32`. -/
macro "ldst_store_tail" h:term : tactic => `(tactic| (
  simp (config := { decide := true }) only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, bind_assoc,
    bind_map_left, Prog.run_call, Prog.run_peek, Call.run, Mem.Call.run, rd64, reduceCtorEq]
  first
    | refine (bind_okS (IsaWitness.Std.Regs.x_read8_total_spec _ _ $h)).trans ?_
    | refine (bind_okS (IsaWitness.Std.Regs.x_read16_total_spec _ _ $h)).trans ?_
    | refine (bind_okS (IsaWitness.Std.Regs.x_read32_total_spec _ _ $h)).trans ?_
    | refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec _ _ $h)).trans ?_
  simp (config := { decide := true }) only [storeData, ↓reduceIte, Sail.BitVec.castWidth_eq, dbytes]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind]
  split
  · rename_i v s' hres
    simp only [hres]
    exact speTail_run s'
  · rename_i e s' hres
    simp only [hres]))

theorem storeU_run (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (regsize : Nat) (Rn Rt : BitVec 5)
    (offset : BitVec 64) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx dsz .MemOp_STORE Rn.toNat false offset false
      regsize false false Rt.toNat (Rn.toNat != 31) false false s =
      (storeUProg dsz Rn Rt offset).run s := by
  unfold execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
  simp only [storeUProg, Prog.run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4463 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4464 (bumpState 4463 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState 4464 (bumpState 4463 s)) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_STORE false (s.regs.PSTATE.EL != EL0) (Rn.toNat != 31)
    (bumpState 4464 (bumpState 4463 s)) hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  rw [hp]
  generalize accGPR0 MemOp.MemOp_STORE false false (Rn.toNat != 31) (adDraw (bumpState 4464 (bumpState 4463 s)))
    (bumpState 4464 (bumpState 4463 s)).regs = acc
  generalize ht : skipState (accSites (bumpState 4464 (bumpState 4463 s)).regs)
    (bumpState 769 (bumpState 4464 (bumpState 4463 s))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;>
  · by_cases hn : Rn.toNat = 31
    · have hpf : (MemOp.MemOp_STORE != MemOp.MemOp_PREFETCH) = true := by decide
      simp only [hn, hpf, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
      refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0) (by rw [hrt]; exact hm.noAArch32Above)
        (by rw [hrt]; exact hm.aa64el0) ?_
      have hr : (spCheckState t).regs = s.regs := by simp [spCheckState, skipState_regs, bump_regs, hrt]
      rw [Prog.run_peek]
      refine (bind_okS (IsaWitness.Std.Regs.sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
      ldst_store_tail hRt
    · have hb : (Rn.toNat == 31) = false := by simp [hn]
      simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true]
      rw [Prog.run_peek]
      refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
      ldst_store_tail hRt


/-! ## Decode-side normalisations shared by the single-register forms -/

theorem shiftl8 (k : Nat) (hk : k < 4) : (Int.shiftl 8 k).toNat = 8 * 2 ^ k := by
  rcases k with _ | _ | _ | _ | k <;> first | rfl | omega

theorem natCast_bne31 (n : Nat) : ((n : Int) != 31) = (n != 31) := by
  have hb : ((n : Int) == 31) = (n == 31) := by
    by_cases h : n = 31
    · subst h; rfl
    · have h' : (n : Int) ≠ 31 := by omega
      have h1 : ((n : Int) == 31) = false := by simpa using h'
      have h2 : (n == 31) = false := by simpa using h
      rw [h1, h2]
  simp only [bne, hb]

theorem tagchecked_load (n : Nat) :
    ((MemOp.MemOp_LOAD != MemOp.MemOp_PREFETCH) && (false || ((n : Int) != 31))) = (n != 31) := by
  rw [natCast_bne31]; rfl

theorem tagchecked_store (n : Nat) :
    ((MemOp.MemOp_STORE != MemOp.MemOp_PREFETCH) && (false || ((n : Int) != 31))) = (n != 31) := by
  rw [natCast_bne31]; rfl

end
end IsaWitness.Std.LdstKit
