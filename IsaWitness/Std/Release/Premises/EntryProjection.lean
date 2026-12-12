/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.EntryKept
public import IsaWitness.Std.Release.Premises.EntryFlags
public import IsaWitness.Std.Kit.UserView
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Kit.UserView.Defs
import IsaWitness.Std.Model.UserView.LocAlg

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.UserView.LocAlg
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

/-- The user projection of an exception receipt. A whole-Z footprint alone does
not constrain the low lanes, which come from the actual entry trace. -/
theorem projRegs_of_receipt {el : BitVec 2} {s t : State} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int} {sub : SubFootprints} {M : State → State → Prop}
    (hs : s.regs.PSTATE.EL = 0#2) (ha : s.regs.PSTATE.nRW = 0#1)
    (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) (ht : t.regs.PSTATE.EL = el)
    (h : ReceiptMem M sub el rec ret off s t)
    (hk : entryKept t.regs = entryKept s.regs)
    (hv : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) :
    projRegs t = { projRegs s with pc := ret } := by
  obtain ⟨q, d, hq, hr, hp, -⟩ := h
  have hn := entrySpsrNzcv_proved s q.psr q rec d ha hq.1 rfl
  obtain ⟨hn, hz, hc, hvf⟩ := hn
  simp only [entryKept, Prod.mk.injEq] at hk
  obtain ⟨sp, gp, fc, fs, rw, ro⟩ := hk
  have hpc : elrAt t.regs = ret := by
    rcases hel with rfl | rfl | rfl <;> simp [elrAt, ht] <;> exact hr
  have hps : spsrAt t.regs = entrySpsr q rec d := by
    rcases hel with rfl | rfl | rfl <;> simp [spsrAt, ht] <;> exact hp
  have hne : t.regs.PSTATE.EL ≠ 0#2 := by rw [ht]; rcases hel with rfl | rfl | rfl <;> decide
  simp [projRegs, hs, hne, hpc, hps, sp, gp, fc, fs, rw, ro, hn, hz, hc, hvf]
  exact funext hv

theorem projRegs_of_taken {extra : Footprint} {cls : ExceptionClass} {s t : State}
    (hs : s.regs.PSTATE.EL = 0#2) (ha : s.regs.PSTATE.nRW = 0#1)
    (h : ExceptionOutcomeTaken extra cls s t) (hx : extra.all entryInert = true)
    (hv : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) :
    projRegs t = { projRegs s with pc := t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) } := by
  obtain ⟨el, rec, ret, off, hel, -, ht, hr, -⟩ := h
  have hr' := hr
  obtain ⟨q, d, -, hret, -, -, -, -, hfp, -⟩ := hr'
  rw [ht, hret]
  exact projRegs_of_receipt hs ha hel ht hr (entryKept_of_receipt hel hx hfp) hv

theorem projRegs_of_entry {extra : Footprint} {cls : ExceptionClass} {s t : State}
    (hs : s.regs.PSTATE.EL = 0#2) (ha : s.regs.PSTATE.nRW = 0#1)
    (h : ExceptionOutcomeFrom extra cls s t) (hx : extra.all entryInert = true)
    (hv : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) :
    projRegs t = { projRegs s with pc := t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) } := by
  obtain ⟨el, rec, ret, off, hel, -, ht, hr, -⟩ := h
  have hr' := hr
  obtain ⟨q, d, -, hret, -, -, -, -, hfp, -⟩ := hr'
  rw [ht, hret]
  exact projRegs_of_receipt (sub := { Iesb.entrySub with spe := Iesb.entrySub.spe ++ extra })
    (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags) (rec := rec) (off := off)
    hs ha hel ht hr (entryKept_of_receipt hel hx hfp) hv

end
end IsaWitness.Std.Release
