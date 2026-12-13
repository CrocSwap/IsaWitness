/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.SysTableRows.Defs
public import IsaWitness.ModelIface.Arch.LoadStore.Pair
public import IsaWitness.Base.Interface.Readiness

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! The proof interface for keyed EL0 system-register rows, and the exact NZCV rows. -/
-- CORE: turn source-wrapper state transitions into keyed program soundness and bind exact trap
-- calls.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.SysTable
open Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

theorem accessReady_fields (r : Regs) (h : accessReady r = true) :
    r.PSTATE.EL = EL0 ∧ r.PSTATE.nRW = 0#1 ∧ featureAt r .FEAT_AA64EL0 = true ∧
    Regime.noAArch32Above r ∧ featureAt r .FEAT_TME = false := by
  simpa [accessReady, Bool.and_eq_true, and_assoc, Regime.noAArch32Above] using h

theorem writeReady_fields (r : Regs) (h : writeReady r = true) :
    accessReady r = true ∧ PmuCountersWellFormed r := by
  simp only [writeReady, Bool.and_eq_true] at h
  exact ⟨h.1, of_decide_eq_true h.2⟩

theorem readSound (row : SysRow) (dir : row.dir = .read)
    (exactRun : ∀ t s, row.pre s.regs = true → row.run t s = .ok () (readEffect row t s)) :
    row.Sound := by
  intro t s h
  rw [exactRun t s h]
  simp only [SysRow.prog, Prog.run_test, h, ite_true, Prog.run_skip, dir, Prog.run_peek,
    LdstKit.setX, Prog.run_setRegs, Prog.run_done, readEffect, skipState_regs]

theorem writeSound (row : SysRow) (dir : row.dir = .write)
    (exactRun : ∀ t s, row.pre s.regs = true → row.run t s = .ok () (writeEffect row t s)) :
    row.Sound := by
  intro t s h
  rw [exactRun t s h]
  simp only [SysRow.prog, Prog.run_test, h, ite_true, Prog.run_skip, dir, Prog.run_peek,
    Prog.run_setRegs, Prog.run_done, writeEffect, skipState_regs]

theorem xSetSpec (t : BitVec 5) (v : BitVec 64) (s : State) :
    X_set t.toNat 64 v s = .ok () { s with regs := writeX64 t v s.regs } := by
  rw [IsaWitness.Std.Regs.x_write64_total_spec _ _ _ t.isLt]
  by_cases ht : t.toNat = 31 <;> simp [writeX64, ht]

theorem xSet_preservesEL (t : BitVec 5) (v : BitVec 64) (r : Regs) :
    (writeX64 t v r).PSTATE.EL = r.PSTATE.EL := by rw [LdstKit.writeX64_pstate]

theorem nzcvRead_body (el : BitVec 2) (t : BitVec 5) (s : State) (hel : s.regs.PSTATE.EL = EL0) :
    NZCV_SysRegRead_66dd3f91dc048279 el 3#2 3#3 4#4 0#3 2#4 t.toNat s =
      .ok () { s with regs := writeX64 t (nzcvValue s.regs) s.regs } := by
  have h : (Register.PSTATE.get s.regs).EL = EL0 := hel
  simp only [NZCV_SysRegRead_66dd3f91dc048279, Bind.bind, EStateM.bind, PreSail.readReg_apply,
    h, beq_self_eq_true, ↓reduceIte]
  exact xSetSpec t (nzcvValue s.regs) s

theorem nzcvRead_sound : nzcvRead.Sound := readSound _ rfl (by
  intro t s h
  obtain ⟨hel, _, _, _, htme⟩ := accessReady_fields s.regs h
  simp only [SysRow.run]
  rw [Regime.bind_okS (checkSystemAccess_off _ _ _ _ _ _ _ s htme)]
  change AArch64_SysRegRead 3 3 4 2 0 t.toNat s = _
  rw [Wrappers.nzcv_read, rawRead_run]
  have hu : (skipState [2895, 2896] s).regs.PSTATE.EL = EL0 := hel
  rw [Regime.bind_okS (nzcvRead_body _ _ _ hu)]
  apply currentELTail_el0
  rw [show (skipState [2895, 2896] s).regs = s.regs from rfl, xSet_preservesEL]
  exact hel)

theorem nzcvWrite_body (el : BitVec 2) (t : BitVec 5) (s : State) (hel : s.regs.PSTATE.EL = EL0) :
    NZCV_SysRegWrite_a24ec14709a57410 el 3#2 3#3 4#4 0#3 2#4 t.toNat s =
      .ok () { s with regs := nzcvUpdate (rd64 t s.regs) s.regs } := by
  have h : (Register.PSTATE.get s.regs).EL = EL0 := hel
  simp only [NZCV_SysRegWrite_a24ec14709a57410, Bind.bind, EStateM.bind, PreSail.readReg_apply,
    h, beq_self_eq_true, ↓reduceIte, Regs.x_read64_total_spec _ _ t.isLt]
  simp only [PreSail.writeReg_apply, nzcvUpdate, rd64]
  simp [Register.PSTATE, RegisterRef.get, RegisterRef.set, hel]

set_option maxHeartbeats 600000 in
theorem nzcvWrite_sound : nzcvWrite.Sound := by
  apply writeSound nzcvWrite rfl
  intro t s h
  obtain ⟨ha, hpmu⟩ := writeReady_fields s.regs h
  obtain ⟨hel, nrw, aa64, h32, htme⟩ := accessReady_fields s.regs ha
  simp only [SysRow.run]
  rw [Regime.bind_okS (checkSystemAccess_off _ _ _ _ _ _ _ s htme)]
  change AArch64_SysRegWrite 3 3 4 2 0 t.toNat s = _
  rw [Wrappers.nzcv_write]
  obtain ⟨m, hm⟩ := pmuMask_run (bumpState 2897 s) hel nrw h32 aa64 hpmu
  rw [rawWrite_run _ _ _ (pmuMaskSites s.regs) m hm]
  have hEl : (skipState (writeSites s.regs) s).regs.PSTATE.EL = EL0 := by
    rwa [skipState_regs]
  erw [nzcvWrite_body _ _ _ hEl]
  simp only [writeEffect, nzcvWrite, writeRow, writeSites, skipState_regs]


open IsaWitness.Std.Kit.Tools.NoReturn in
source_no_return systemAccessTrap_nr :
    fun (el : BitVec 2) (ec : Int) => AArch64_SystemAccessTrap el ec

theorem trapProg_run (sites : List Nat) (el : BitVec 2) (ec : Int) (s : State) :
    (trapProg sites el ec).run s = AArch64_SystemAccessTrap el ec (skipState sites s) := by
  simp only [trapProg, Prog.run_skip, Prog.run_call, Call.run, Exc.run]
  cases h : AArch64_SystemAccessTrap el ec (skipState sites s) with
  | ok v u => exact (systemAccessTrap_nr el ec (skipState sites s) v u h).elim
  | error e u => rfl


end IsaWitness.Std.SysTable
end
