/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.EntryKept
public import IsaWitness.ModelIface.Arch.Interface.UserEntryFlags
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.Arch.Interface.Exception.Drive

@[expose] public noncomputable section

/-! # L1: `entryKept`, `projRegs_of_receipt`, `projRegs_of_entry`, `projRegs_of_retryEntry`,
`projRegs_of_interrupt`, `projRegs_of_svc` (v10 `EntryKept` + `EntryProjection` + `EntryReturn`) -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User
set_option autoImplicit false

private theorem entryKept_copy (l : Loc) (s t : Regs) (h : entryInert l = true) :
    entryKept (l.copy s t) = entryKept t := by
  cases l with
  | field f => cases f <;> first | rfl | cases h
  | gpr => cases h
  | bBitVec_64 k =>
    simp only [entryInert, decide_eq_true_eq] at h
    simp [entryKept, Loc.copy, Ne.symm h.1, Ne.symm h.2]
  | _ => rfl

private theorem entryKept_restore (fp : Footprint) (s t : Regs) (h : fp.all entryInert = true) :
    entryKept (fp.restore s t) = entryKept t := by
  induction fp generalizing t with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    change entryKept (Footprint.restore ls s (l.copy s t)) = entryKept t
    rw [ih _ h.2, entryKept_copy _ _ _ h.1]

theorem entryKept_of_receipt {el : BitVec 2} {extra : Footprint} {s t : Regs}
    (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) (hx : extra.all entryInert = true)
    (h : (entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++
      (Iesb.entrySub.spe ++ extra))).restore s t = s) :
    entryKept t = entryKept s := by
  refine (entryKept_restore _ s t ?_).symm.trans (congrArg entryKept h)
  have he : (entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++
      (Iesb.entrySub.spe ++ extra))) =
      entryFootprint el
        (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe) ++ extra := by
    simp only [entryFootprint, List.append_assoc]
  rw [he, List.all_append, hx, Bool.and_true]
  rcases hel with rfl | rfl | rfl <;> decide +kernel

theorem projRegs_pc_el0 {s : State} (hs : s.regs.PSTATE.EL = 0#2) :
    { projRegs s with pc := s.regs._PC } = projRegs s := by
  unfold projRegs
  simp [hs]

theorem projRegs_congr {s t : State} (h : s.regs = t.regs) : projRegs s = projRegs t := by
  unfold projRegs elrAt spsrAt; simp [h]

theorem projRegs_of_receipt [hEF : IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    {el : BitVec 2} {s t : State} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int} {sub : SubFootprints} {M : State → State → Prop}
    (hs : s.regs.PSTATE.EL = 0#2) (ha : s.regs.PSTATE.nRW = 0#1)
    (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) (ht : t.regs.PSTATE.EL = el)
    (h : ReceiptMem M sub el rec ret off s t)
    (hk : entryKept t.regs = entryKept s.regs)
    (hv : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) :
    projRegs t = { projRegs s with pc := ret } := by
  obtain ⟨q, d, hq, hr, hp, -⟩ := h
  obtain ⟨hn, hz, hc, hvf⟩ := hEF.entrySpsrNzcv s q.psr q rec d ha hq.1 rfl
  simp only [entryKept, Prod.mk.injEq] at hk
  obtain ⟨sp, gp, fc, fs, rw, ro⟩ := hk
  have hpc : elrAt t.regs = ret := by
    rcases hel with rfl | rfl | rfl <;> simp [elrAt, ht] <;> exact hr
  have hps : spsrAt t.regs = entrySpsr q rec d := by
    rcases hel with rfl | rfl | rfl <;> simp [spsrAt, ht] <;> exact hp
  have hne : t.regs.PSTATE.EL ≠ 0#2 := by rw [ht]; rcases hel with rfl | rfl | rfl <;> decide
  simp [projRegs, hs, hne, hpc, hps, sp, gp, fc, fs, rw, ro, hn, hz, hc, hvf]
  exact funext hv

theorem projRegs_of_taken [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    {extra : Footprint} {cls : ExceptionClass} {s t : State}
    (hs : s.regs.PSTATE.EL = 0#2) (ha : s.regs.PSTATE.nRW = 0#1)
    (h : ExceptionOutcomeTaken extra cls s t) (hx : extra.all entryInert = true)
    (hv : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) :
    projRegs t = { projRegs s with pc := t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) } := by
  obtain ⟨el, rec, ret, off, hel, -, ht, hr, -⟩ := h
  have hr' := hr
  obtain ⟨q, d, -, hret, -, -, -, -, hfp, -⟩ := hr'
  rw [ht, hret]
  exact projRegs_of_receipt hs ha hel ht hr (entryKept_of_receipt hel hx hfp) hv

theorem projRegs_of_entry [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    {extra : Footprint} {cls : ExceptionClass} {s t : State}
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

theorem projRegs_of_retryEntry [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    {extra : Footprint} {cls : ExceptionClass} {s t : State}
    (hs : s.regs.PSTATE.EL = 0#2) (ha : s.regs.PSTATE.nRW = 0#1)
    (h : ExceptionOutcomeFrom extra cls s t) (hx : extra.all entryInert = true)
    (hv : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128)
    (helr : t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC) :
    projRegs t = projRegs s := by
  rw [projRegs_of_entry hs ha h hx hv, helr, projRegs_pc_el0 hs]

theorem projRegs_of_interrupt [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    {cls : ExceptionClass} {s t : State}
    (hs : s.regs.PSTATE.EL = 0#2) (ha : s.regs.PSTATE.nRW = 0#1)
    (h : InterruptOutcome cls s t)
    (hv : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128)
    (helr : t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC) :
    projRegs t = projRegs s :=
  projRegs_of_retryEntry (extra := interruptEntryFp) (cls := cls) hs ha h (by decide) hv helr

theorem projRegs_of_svc [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    {s before t : State}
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
  simp only [cancel, projRegs_pc_el0 hs]

end IsaWitness.Cycle.Proof.User
