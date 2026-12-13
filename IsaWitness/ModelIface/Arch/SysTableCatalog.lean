/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.SysTableCatalog.Defs
import IsaWitness.ModelIface.Arch.SysTableCatalog.Defs
public import IsaWitness.ModelIface.Arch.SysTableDczid
public import IsaWitness.ModelIface.Arch.SysTableFp

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Certified EL0 system-register keys and their normal instruction interface. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.SysTable
noncomputable section
set_option autoImplicit false

theorem lookup_userCoverage (r : UserSysReg) :
    (lookup r.key .read).isSome = true ∧ (lookup r.key .write).isSome = r.writable := by
  cases r <;> exact ⟨rfl, rfl⟩

theorem lookup_row {key : BitVec 16} {dir : SysDir} {e : Entry}
    (h : lookup key dir = some e) : e.row.key = key ∧ e.row.dir = dir := by
  have hfound := List.find?_some (p := fun e : Entry =>
      e.row.key == key && decide (e.row.dir = dir)) h
  simp only [Bool.and_eq_true] at hfound
  exact ⟨beq_iff_eq.mp hfound.1, of_decide_eq_true hfound.2⟩

theorem Entry.run_eq (e : Entry) (t : BitVec 5) (s : State) :
    e.row.run t s = (e.row.prog t).run s := by
  cases h : e.row.pre s.regs
  · cases hr : e.row.run t s <;>
      simp [SysRow.prog, Prog.run_test, h, Prog.run_call, Call.run, SysOp.run, UserSysOp.run, hr]
  · exact e.sound t s h

theorem Entry.program_run (e : Entry) (t : BitVec 5) (s : State) :
    e.row.run t s = (e.program t).run s := by
  simp only [Entry.program, Prog.run_peek]
  cases h : e.trapAt s.regs with
  | none => exact e.run_eq t s
  | some trap => exact e.trap_sound t s trap h


end
end IsaWitness.Std.SysTable
