/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.UserSysFootprintEL0
import IsaWitness.ModelIface.Arch.Memory.Defs.UserSysFootprintEL0
public import IsaWitness.ModelIface.Arch.SysTableCatalog
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprints
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# EL0 register frame for MRS / MSR of the six EL0 system registers

From a ready EL0 state (`SysTable.accessReady`, plus `writeReady` for MSR), an access of one of the
ten
(register, direction) rows leaves every location disjoint from `el0Writes` unchanged. `el0Writes` is
`memCallWrites` plus NZCV and `TPIDR_EL0`. The run is the row's register effect, a system-access
trap, or
Undefined (`SysTable.*_cases`, math-1). This covers what L6 executes; no global `CallFootprint
.userSys` is
registered (the frame over all ELs is out of scope). burn-1.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SysTable IsaWitness.Std.Mem.CallFootprintCore
    IsaWitness.Std.Mem.CallFootprintFrames
set_option autoImplicit false

namespace IsaWitness.Std.Mem.UserSysFootprintEL0

theorem overlaps_comm (a b : Loc) : a.overlaps b = b.overlaps a := by
  cases a <;> cases b <;> simp only [Loc.overlaps, beq_iff_eq, eq_comm, Bool.beq_comm] <;> rfl

theorem gpr_mem (i : Fin 31) : Loc.gpr i ∈ el0Writes := by
  apply List.mem_append_left
  simp only [memCallWrites, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))))

theorem framed_agree {fp : List Loc} {g : Regs → Regs} (fr : Footprint.Frames fp g)
    (sub : ∀ w ∈ fp, w ∈ el0Writes) (l : Loc) (hl : ∀ w ∈ el0Writes, w.overlaps l = false) (r :
        Regs) :
    Agree [l] r (g r) := by
  have h := UserView.LocAlg.agreeAt_symm
    (UserView.LocAlg.frames_unchanged fr (fun l' hm => by
      show l.overlaps l' = false
      rw [overlaps_comm]; exact hl l' (sub l' hm)) r)
  intro l' hl'
  simp only [List.mem_singleton] at hl'
  subst hl'
  exact h

theorem outcome_frame {row : SysRow} {t : BitVec 5} {s : State} {res}
    (hw : ∀ w ∈ row.writes, w ∈ el0Writes) (h : Outcome row t s res) (l : Loc)
    (hl : ∀ w ∈ el0Writes, w.overlaps l = false) : Agree [l] s.regs (resultState res).regs := by
  cases h with
  | read =>
    exact framed_agree (LdstKit.x_frames t (row.get s.regs))
      (fun w hm => by
        unfold LdstKit.xFp at hm
        split at hm
        · simp only [List.mem_singleton] at hm; subst hm; exact gpr_mem _
        · simp at hm) l hl s.regs
  | write => exact framed_agree (row.put_frames _) hw l hl s.regs
  | trap sites el ec =>
    rw [trapProg_run]
    have hf := IsaWitness.Std.Mem.CallFootprints.systemAccessTrapFootprint.frames (Call.exc
        (.systemAccessTrap el ec)) rfl
      (skipState sites s) l (fun w hm => hl w (List.mem_append_left _ hm))
    rw [skipState_regs] at hf
    exact hf
  | undef sites =>
    simp only [Prog.run_skip, Prog.run_raise, resultState, skipState_regs]
    intro l' hl'
    simp only [List.mem_singleton] at hl'
    subst hl'
    exact UserView.LocAlg.copy_self _ _

private theorem readExact (row : SysRow) (dir : row.dir = .read) (t : BitVec 5) (s : State)
    (h : row.pre s.regs = true) : (row.prog t).run s = .ok () (readEffect row t s) := by
  simp only [SysRow.prog, Prog.run_test, h, ite_true, Prog.run_skip, dir, Prog.run_peek,
    LdstKit.setX, Prog.run_setRegs, Prog.run_done, readEffect, skipState_regs]

private theorem writeExact (row : SysRow) (dir : row.dir = .write) (t : BitVec 5) (s : State)
    (h : row.pre s.regs = true) : (row.prog t).run s = .ok () (writeEffect row t s) := by
  simp only [SysRow.prog, Prog.run_test, h, ite_true, Prog.run_skip, dir, Prog.run_peek,
    Prog.run_setRegs, Prog.run_done, writeEffect, skipState_regs]

theorem fp_outcome {row : SysRow} {t : BitVec 5} {s : State} (g : FpGate) (sites : List Nat) (succ :
    State)
    (hs : Outcome row t s (.ok () succ)) : Outcome row t s (fpResolved g sites s succ) := by
  cases g with
  | pass => exact hs
  | trap el ec => exact .trap sites el ec
  | undefined => exact .undef sites

theorem fgt_outcome {row : SysRow} {t : BitVec 5} {s : State} (c : Bool) (sites : List Nat) (el :
    BitVec 2) (ec : Int)
    (succ : EStateM.Result (Sail.Error ArmFull.exception) State Unit) (hs : Outcome row t s succ) :
    Outcome row t s (if c then (trapProg sites el ec).run s else succ) := by
  cases c
  · exact hs
  · exact .trap sites el ec

/-! ## The ten rows -/

theorem tpidrRead_o (t : BitVec 5) (s : State) (h : accessReady s.regs = true) :
    Outcome tpidrReadRow t s (tpidrReadRow.run t s) := by
  rw [tpidrRead_cases t s h]; exact fgt_outcome _ _ _ _ _ .read
theorem tpidrroRead_o (t : BitVec 5) (s : State) (h : accessReady s.regs = true) :
    Outcome tpidrroReadRow t s (tpidrroReadRow.run t s) := by
  rw [tpidrroRead_cases t s h]; exact fgt_outcome _ _ _ _ _ .read
theorem dczidRead_o (t : BitVec 5) (s : State) (h : accessReady s.regs = true) :
    Outcome dczidReadRow t s (dczidReadRow.run t s) := by
  rw [dczidRead_cases t s h]; exact fgt_outcome _ _ _ _ _ .read
theorem tpidrWrite_o (t : BitVec 5) (s : State) (h : writeReady s.regs = true) :
    Outcome tpidrWriteRow t s (tpidrWriteRow.run t s) := by
  rw [tpidrWrite_cases t s h]; exact fgt_outcome _ _ _ _ _ .write
theorem fpcrRead_o (t : BitVec 5) (s : State) (h : accessReady s.regs = true) :
    Outcome fpcrReadRow t s (fpcrReadRow.run t s) := by
  rw [fpcrRead_cases t s h]; exact fp_outcome _ _ _ .read
theorem fpsrRead_o (t : BitVec 5) (s : State) (h : accessReady s.regs = true) :
    Outcome fpsrReadRow t s (fpsrReadRow.run t s) := by
  rw [fpsrRead_cases t s h]; exact fp_outcome _ _ _ .read
theorem fpcrWrite_o (t : BitVec 5) (s : State) (h : writeReady s.regs = true) :
    Outcome fpcrWriteRow t s (fpcrWriteRow.run t s) := by
  rw [fpcrWrite_cases t s h]; exact fp_outcome _ _ _ .write
theorem fpsrWrite_o (t : BitVec 5) (s : State) (h : writeReady s.regs = true) :
    Outcome fpsrWriteRow t s (fpsrWriteRow.run t s) := by
  rw [fpsrWrite_cases t s h]; exact fp_outcome _ _ _ .write
theorem nzcvRead_o (t : BitVec 5) (s : State) (h : accessReady s.regs = true) :
    Outcome nzcvRead t s (nzcvRead.run t s) := by
  rw [nzcvRead_sound t s h, readExact nzcvRead rfl t s h]; exact .read
theorem nzcvWrite_o (t : BitVec 5) (s : State) (h : writeReady s.regs = true) :
    Outcome nzcvWrite t s (nzcvWrite.run t s) := by
  rw [nzcvWrite_sound t s h, writeExact nzcvWrite rfl t s h]; exact .write

theorem rowOf_run (u : UserSysReg) (read : Bool) (row : SysRow) (h : rowOf u read = some row) (t :
    BitVec 5) :
    UserSysReg.access u t read = row.run t := by
  cases u <;> cases read <;> simp only [rowOf, Option.some.injEq, reduceCtorEq]
      at h <;> subst h <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem tpidr_el0_true_frame (t : BitVec 5) (s : State) (hr : accessReady s.regs = true) (l : Loc)
    (hl : ∀ w ∈ el0Writes, w.overlaps l = false) :
    Agree [l] s.regs (resultState (UserSysReg.access .tpidr_el0 t true s)).regs := by
  have e : UserSysReg.access .tpidr_el0 t true = tpidrReadRow.run t := rowOf_run .tpidr_el0 true
      tpidrReadRow rfl t
  rw [e]
  exact outcome_frame (by decide) (tpidrRead_o t s hr) l hl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem tpidr_el0_false_frame (t : BitVec 5) (s : State) (hwr : writeReady s.regs = true) (l : Loc)
    (hl : ∀ w ∈ el0Writes, w.overlaps l = false) :
    Agree [l] s.regs (resultState (UserSysReg.access .tpidr_el0 t false s)).regs := by
  have e : UserSysReg.access .tpidr_el0 t false = tpidrWriteRow.run t := rowOf_run .tpidr_el0 false
      tpidrWriteRow rfl t
  rw [e]
  exact outcome_frame (by decide) (tpidrWrite_o t s hwr) l hl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem tpidrro_el0_true_frame (t : BitVec 5) (s : State) (hr : accessReady s.regs = true) (l : Loc)
    (hl : ∀ w ∈ el0Writes, w.overlaps l = false) :
    Agree [l] s.regs (resultState (UserSysReg.access .tpidrro_el0 t true s)).regs := by
  have e : UserSysReg.access .tpidrro_el0 t true = tpidrroReadRow.run t := rowOf_run .tpidrro_el0
      true tpidrroReadRow rfl t
  rw [e]
  exact outcome_frame (by decide) (tpidrroRead_o t s hr) l hl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem dczid_el0_true_frame (t : BitVec 5) (s : State) (hr : accessReady s.regs = true) (l : Loc)
    (hl : ∀ w ∈ el0Writes, w.overlaps l = false) :
    Agree [l] s.regs (resultState (UserSysReg.access .dczid_el0 t true s)).regs := by
  have e : UserSysReg.access .dczid_el0 t true = dczidReadRow.run t := rowOf_run .dczid_el0 true
      dczidReadRow rfl t
  rw [e]
  exact outcome_frame (by decide) (dczidRead_o t s hr) l hl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem nzcv_true_frame (t : BitVec 5) (s : State) (hr : accessReady s.regs = true) (l : Loc)
    (hl : ∀ w ∈ el0Writes, w.overlaps l = false) :
    Agree [l] s.regs (resultState (UserSysReg.access .nzcv t true s)).regs := by
  have e : UserSysReg.access .nzcv t true = nzcvRead.run t := rowOf_run .nzcv true nzcvRead rfl t
  rw [e]
  exact outcome_frame (by decide) (nzcvRead_o t s hr) l hl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem nzcv_false_frame (t : BitVec 5) (s : State) (hwr : writeReady s.regs = true) (l : Loc)
    (hl : ∀ w ∈ el0Writes, w.overlaps l = false) :
    Agree [l] s.regs (resultState (UserSysReg.access .nzcv t false s)).regs := by
  have e : UserSysReg.access .nzcv t false = nzcvWrite.run t := rowOf_run .nzcv false nzcvWrite rfl
      t
  rw [e]
  exact outcome_frame (by decide) (nzcvWrite_o t s hwr) l hl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem fpcr_true_frame (t : BitVec 5) (s : State) (hr : accessReady s.regs = true) (l : Loc)
    (hl : ∀ w ∈ el0Writes, w.overlaps l = false) :
    Agree [l] s.regs (resultState (UserSysReg.access .fpcr t true s)).regs := by
  have e : UserSysReg.access .fpcr t true = fpcrReadRow.run t := rowOf_run .fpcr true fpcrReadRow
      rfl t
  rw [e]
  exact outcome_frame (by decide) (fpcrRead_o t s hr) l hl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem fpcr_false_frame (t : BitVec 5) (s : State) (hwr : writeReady s.regs = true) (l : Loc)
    (hl : ∀ w ∈ el0Writes, w.overlaps l = false) :
    Agree [l] s.regs (resultState (UserSysReg.access .fpcr t false s)).regs := by
  have e : UserSysReg.access .fpcr t false = fpcrWriteRow.run t := rowOf_run .fpcr false
      fpcrWriteRow rfl t
  rw [e]
  exact outcome_frame (by decide) (fpcrWrite_o t s hwr) l hl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem fpsr_true_frame (t : BitVec 5) (s : State) (hr : accessReady s.regs = true) (l : Loc)
    (hl : ∀ w ∈ el0Writes, w.overlaps l = false) :
    Agree [l] s.regs (resultState (UserSysReg.access .fpsr t true s)).regs := by
  have e : UserSysReg.access .fpsr t true = fpsrReadRow.run t := rowOf_run .fpsr true fpsrReadRow
      rfl t
  rw [e]
  exact outcome_frame (by decide) (fpsrRead_o t s hr) l hl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem fpsr_false_frame (t : BitVec 5) (s : State) (hwr : writeReady s.regs = true) (l : Loc)
    (hl : ∀ w ∈ el0Writes, w.overlaps l = false) :
    Agree [l] s.regs (resultState (UserSysReg.access .fpsr t false s)).regs := by
  have e : UserSysReg.access .fpsr t false = fpsrWriteRow.run t := rowOf_run .fpsr false
      fpsrWriteRow rfl t
  rw [e]
  exact outcome_frame (by decide) (fpsrWrite_o t s hwr) l hl

/-- **EL0 frame of MRS / MSR.** From a ready EL0 state, an MRS of any of the six EL0 registers, or
an MSR of a
writable one, changes no location disjoint from `el0Writes`. -/
theorem access_el0_frame (u : UserSysReg) (read : Bool) (hw : read = false → u.writable = true) (t :
    BitVec 5)
    (s : State) (hr : accessReady s.regs = true) (hwr : read = false → writeReady s.regs = true)
    (l : Loc) (hl : ∀ w ∈ el0Writes, w.overlaps l = false) :
    Agree [l] s.regs (resultState (UserSysReg.access u t read s)).regs := by
  cases u <;> cases read
  · exact tpidr_el0_false_frame t s (hwr rfl) l hl
  · exact tpidr_el0_true_frame t s hr l hl
  · exact absurd (hw rfl) (by decide)
  · exact tpidrro_el0_true_frame t s hr l hl
  · exact nzcv_false_frame t s (hwr rfl) l hl
  · exact nzcv_true_frame t s hr l hl
  · exact fpcr_false_frame t s (hwr rfl) l hl
  · exact fpcr_true_frame t s hr l hl
  · exact fpsr_false_frame t s (hwr rfl) l hl
  · exact fpsr_true_frame t s hr l hl
  · exact absurd (hw rfl) (by decide)
  · exact dczid_el0_true_frame t s hr l hl

theorem keyed_run (row : SysRow) (u : UserSysReg) (hk : u.key = row.key) (t : BitVec 5) :
    row.run t = UserSysReg.access u t (decide (row.dir = .read)) := by
  cases hd : row.dir <;>
    simp only [SysRow.run, UserSysReg.access, SysRow.op0, SysRow.op1, SysRow.crn, SysRow.crm,
        SysRow.op2,
      UserSysReg.op0, UserSysReg.op1, UserSysReg.crn, UserSysReg.crm, UserSysReg.op2, hk, hd,
          decide_true,
      decide_false, reduceCtorEq, ↓reduceIte, Bool.false_eq_true]

/-- **EL0 frame of a keyed MRS / MSR** (`UserSysOp.keyed`): `SysRow.el0` reduces it to
  `access_el0_frame`. -/
theorem keyed_el0_frame (row : SysRow) (t : BitVec 5) (s : State) (hr : accessReady s.regs = true)
    (hwr : row.dir = .write → writeReady s.regs = true) (l : Loc) (hl : ∀ w ∈ el0Writes, w.overlaps
        l = false) :
    Agree [l] s.regs (resultState (row.run t s)).regs := by
  obtain ⟨u, hk, hd⟩ := row.el0
  rw [keyed_run row u hk t]
  apply access_el0_frame u _ _ t s hr _ l hl
  · intro h
    rcases hd with hd | hd
    · simp [hd] at h
    · exact hd
  · intro h
    apply hwr
    cases hdir : row.dir <;> simp_all



end IsaWitness.Std.Mem.UserSysFootprintEL0
