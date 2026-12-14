/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Transport

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hLo32 : IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
include hMF hLo32

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb

namespace IsaWitness.Std.Exception.TakeExceptionEdscr
set_option autoImplicit false
set_option linter.unusedSectionVars false

private theorem agree_of_see_restore {a b : ArmFull.Regs}
    (h : Footprint.restore [.bInt .SEE] a b = a) :
    Agree entryReadLocs a b := by
  intro k hk
  have hdis : ∀ x ∈ entryReadLocs, LocAlg.overlap x (.bInt .SEE) = false := by
    rw [entryReadLocs_eq]; decide
  have hcopy : (Loc.bInt .SEE).copy a b = a := h
  have hfr : Footprint.Frames [.bInt .SEE] (fun r => (Loc.bInt .SEE).copy b r) := by
    intro r
    change (Loc.bInt .SEE).copy r ((Loc.bInt .SEE).copy b r) = r
    cases r
    simp only [Loc.copy, ArmFull.Regs.mk.injEq, true_and, and_true]
    funext x
    by_cases hx : x = .SEE <;> simp [RegMap.set, hx]
  have hb : (Loc.bInt .SEE).copy b a = b := by
    rw [← hcopy]
    cases b
    simp only [Loc.copy, ArmFull.Regs.mk.injEq, true_and, and_true]
    funext x
    by_cases hx : x = .SEE <;> simp [RegMap.set, hx]
  have hu := LocAlg.frames_unchanged hfr (fun l hl => by
    simp only [List.mem_singleton] at hl; subst hl; exact hdis k hk) a
  rw [hb] at hu
  exact LocAlg.agreeAt_symm hu

public theorem receipt_transport_nil_pf (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (hel : el = 1#2 ∨ el = 2#2) (s e t : State) (ha64 : s.regs.PSTATE.nRW = 0#1)
    (hregs : e.regs = s.regs) (hmem : e.mem = s.mem) (htags : e.tags = s.tags)
    (h : Receipt entrySub el rec ret off e t) :
    Receipt { entrySub with spe := entrySub.spe ++ [] } el rec ret off s t := by
  have hne : el ≠ 0#2 := by rcases hel with rfl | rfl <;> decide
  exact receipt_transport [] (List.nil_sublist _) el rec ret off hne s e t ha64
    (by rw [hregs]; rfl) hmem htags h

public theorem receipt_transport_see_mem_pf (el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) (hel : el = 1#2 ∨ el = 2#2) (s e t : State)
    (ha64 : s.regs.PSTATE.nRW = 0#1)
    (hregs : Footprint.restore [.bInt .SEE] s.regs e.regs = s.regs)
    (htags : e.tags = s.tags) (h : Receipt entrySub el rec ret off e t) :
    ∃ (q : EntryQ) (d : EntryDraws),
      q.Reads el rec off s ∧
      t.regs.bank_BitVec_64 (elrOf el) = ret ∧
      t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
      t.regs.PSTATE = { entryPState q el s.regs.PSTATE with
        N := s.regs.PSTATE.N, Z := s.regs.PSTATE.Z,
        C := s.regs.PSTATE.C, V := s.regs.PSTATE.V } ∧
      t.regs._PC = q.pc ∧
      (reports rec = true → t.regs.bank_BitVec_64 (esrOf el) = esrValue q rec) ∧
      (entryFootprint el
        (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ [.bInt .SEE]))).restore
        s.regs t.regs = s.regs ∧
      t.mem = e.mem ∧ t.tags = s.tags := by
  have hne : el ≠ 0#2 := by rcases hel with rfl | rfl <;> decide
  have hdisj : (entryFootprint el
      (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ [.bInt .SEE]))).Pairwise Disj := by
    unfold Disj; rcases hel with rfl | rfl <;> decide
  have hnodup : (entryFootprint el
      (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ [.bInt .SEE]))).Nodup := by
    rcases hel with rfl | rfl <;> decide
  have hS := receipt_transport_gen [.bInt .SEE] el rec ret off hne
    {s with mem := e.mem} e t hdisj hnodup ha64 (agree_of_see_restore hregs) hregs rfl htags h
  obtain ⟨q, d, hR, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  have hself : Agree entryReadLocs s.regs s.regs := fun l _ => LocAlg.copy_self l s.regs
  exact ⟨q, d, reads_transport_agree q el rec off hne s {s with mem := e.mem} ha64 hself hR,
    h1, h2, h3, h4, h5, h6, h7, h8⟩

end IsaWitness.Std.Exception.TakeExceptionEdscr
