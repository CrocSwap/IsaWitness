/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.EntryProjection
public import IsaWitness.Std.Release.Premises.EntrySyncProjection
public import IsaWitness.Std.Release.Premises.FetchProjection
public import IsaWitness.Std.Arch.Exception.Defs.Drive
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Defs.Defs
import all IsaWitness.Std.Arch.Exception.Defs.Drive
import all IsaWitness.Std.Kit.UserView.Defs

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Exception
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

/-- For a fault or interrupt that retries the instruction, the projection at entry
is already the original register file. -/
theorem projRegs_of_retryEntry {extra : Footprint} {cls : ExceptionClass} {s t : State}
    (hs : s.regs.PSTATE.EL = 0#2) (ha : s.regs.PSTATE.nRW = 0#1)
    (h : ExceptionOutcomeFrom extra cls s t) (hx : extra.all entryInert = true)
    (hv : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128)
    (helr : t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC) :
    projRegs t = projRegs s := by
  rw [projRegs_of_entry hs ha h hx hv, helr, ← projRegs_pc_el0 hs]

theorem projRegs_of_interrupt {cls : ExceptionClass} {s t : State}
    (hs : s.regs.PSTATE.EL = 0#2) (ha : s.regs.PSTATE.nRW = 0#1)
    (h : InterruptOutcome cls s t)
    (hv : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128)
    (helr : t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC) :
    projRegs t = projRegs s :=
  projRegs_of_retryEntry (extra := interruptEntryFp) (cls := cls) hs ha h (by decide) hv helr

/-- A supervisor call reports the following PC. Rewind exactly once. -/
theorem projRegs_of_svc {s before t : State}
    (hs : s.regs.PSTATE.EL = 0#2) (ha : s.regs.PSTATE.nRW = 0#1)
    (same : Drive.Same s before) (h : ExceptionOutcome .svc before t)
    (hv : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128)
    (helr : t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC + 4) :
    { projRegs t with pc := (projRegs t).pc - 4 } = projRegs s := by
  obtain ⟨el, rec, ret, off, hel, -, ht, hr, -⟩ := h
  have he : el = 1#2 ∨ el = 2#2 ∨ el = 3#2 := hel.imp_right Or.inl
  have hr' := hr
  obtain ⟨q, d, -, hret, -, -, -, -, hfp, -⟩ := hr'
  have hk := entryKept_of_receipt (extra := []) (s := before.regs) (t := t.regs)
    he rfl (by simpa only [List.append_nil] using hfp)
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := ret) (off := off)
    (s := before) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    (by rw [same.1, hs]) (by rw [same.1, ha]) he ht hr hk (by rw [same.1]; exact hv)
  rw [ht, hret] at helr
  rw [eq, helr, projRegs_congr same.1]
  have cancel (pc : BitVec 64) : pc + 4 - 4 = pc := BitVec.add_sub_cancel _ _
  simp only [cancel, ← projRegs_pc_el0 hs]

end
end IsaWitness.Std.Release
