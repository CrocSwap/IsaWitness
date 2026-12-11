/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
public import IsaWitness.Std.Cycle.Proof.S4Sat
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import IsaWitness.Std.UserView.Cycle.Internal.CycleProof
import all IsaWitness.Std.UserView.Fetch.Internal.Fetch

/-! Satisfiability of `Iesb.receipt_transport`'s hypotheses on a real PC-alignment entry (the S4 witness state),
with `X` the fetch prelude's writes. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- The observed PC-alignment entry from a misaligned EL0 state, with its entry state. -/
private theorem alignment_receipt (s : State) (hready : UserReadyCycle s)
    (hUnaligned : s.regs._PC.toNat % 4 ≠ 0) (hsync : UserView.CycleSynchronousEntryConfig s.regs) :
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (e t : State),
      el ≠ 0#2 ∧ e.regs.PSTATE.nRW = 0#1 ∧ Exception.Iesb.Receipt Exception.Iesb.entrySub el rec ret off e t := by
  have hUser : Debug.UserCtx s := {
    el0 := hready.el0
    aarch64 := hready.aarch64
    aa64el0 := hready.aa64el0
    noAArch32Above := hready.noAArch32Above
    securityEncoding := hready.securityEncoding
    pmuCounters := hready.census.pmuCounters
  }
  obtain ⟨u, k, frame, hEq⟩ := UserView.fetchInstr_pcAlignment_cut s hready.el0
    hready.noAArch32Above hready.aa64el0 hready.aarch64 hready.securityEncoding
    hready.cfg.debugOff.mdscr.1 hUnaligned
  have uRegs : u.regs = UserView.cutRegs s := by first | exact frame.1 | exact frame.1.symm
  have userU : Debug.UserCtx u := UserView.userCtx_cutRegs hUser uRegs
  obtain ⟨target, entry, levels, enabled, entryRegs, route⟩ :=
    pcAlignmentFault_route u userU.el0 userU.noAArch32Above.2.2
  let exc : ExceptionRecord :=
    { (SimdAccess.syndrome u).1 with exceptype := .Exception_PCAlignment, syndrome := 0#25, vaddress := u.regs._PC }
  have entryCut : entry.regs = UserView.cutRegs s := entryRegs.trans uRegs
  have userE : Debug.UserCtx entry := userCtx_congr userU entryRegs
  have hHaltedS : haltedAt s.regs = false := haltedAt_of_off hready.cfg.debugOff
  have hfi : entry.regs.FeatureImpl = s.regs.FeatureImpl := by rw [entryCut]; rfl
  have hint : entry.regs.bank_Int = s.regs.bank_Int := by rw [entryCut]; rfl
  have hfeat : ∀ f, featureAt entry.regs f = featureAt s.regs f := fun f => by simp [featureAt, hfi]
  have ctx := UserView.Decode.exceptionEntry_ctx_of_halted entry entry (same_refl' entry) userE
    (by rw [entryCut]; exact hHaltedS) (by rw [hfeat]; exact hsync.1.2.2.2.2.1)
    (by rw [hfeat]; exact hsync.2.1) target levels enabled
  have quiet : Exception.CatchQuiet entry := by
    unfold Exception.CatchQuiet; rw [entryCut]; exact hready.cfg.catchQuiet
  have configuration : Exception.EntryLivenessConfig entry.regs := by
    have hl := hsync.1
    exact ⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
      ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1, by rw [hfeat]; exact hl.2.2.1.2.2⟩,
      by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
      by
        have hsve : entry.regs.bank_Int .__max_implemented_sveveclen = s.regs.bank_Int .__max_implemented_sveveclen :=
          congrFun hint .__max_implemented_sveveclen
        have hsme : entry.regs.bank_Int .__max_implemented_smeveclen = s.regs.bank_Int .__max_implemented_smeveclen :=
          congrFun hint .__max_implemented_smeveclen
        simpa [ImplementationParametersWellFormed, maximumNonStreamingVectorLength,
          Register.__max_implemented_sveveclen, Register.__max_implemented_smeveclen,
          Regs.ref_Int, hsve, hsme, hfeat] using hl.2.2.2.2.2.2.2.2⟩
  obtain ⟨final, finished⟩ := Exception.takeException_el0_taken_fetchKind target exc u.regs._PC 0 entry
    ctx quiet userE.el0 configuration (Or.inl rfl) (syndrome_pavalid u)
  have hObs := (Iesb.takeException_observed target exc u.regs._PC 0 entry ctx quiet).2
    (.Error_ExceptionTaken ()) final finished
  have hne : target ≠ 0#2 := by rcases levels with h | h <;> (subst h; decide)
  exact ⟨target, exc, u.regs._PC, 0, entry, final, hne, userE.aarch64, hObs.2⟩

public section

/-- Satisfiability of the hypotheses of `Iesb.receipt_transport`: a real PC-alignment entry, `X` the fetch prelude's
writes (`fetchEntryFp`). -/
theorem receipt_transport_sat :
    ∃ (X : Footprint) (_ : X.Sublist Exception.Iesb.entryInertLocs) (el : BitVec 2) (rec : ExceptionRecord)
      (ret : BitVec 64) (off : Int) (s e t : State),
      el ≠ 0#2 ∧ s.regs.PSTATE.nRW = 0#1 ∧ X.restore s.regs e.regs = s.regs ∧ e.mem = s.mem ∧ e.tags = s.tags ∧
        Exception.Iesb.Receipt Exception.Iesb.entrySub el rec ret off e t := by
  obtain ⟨s, hr, hu, hs⟩ := s4_fetchInstr_pcAlignment_sat
  obtain ⟨el, rec, ret, off, e, t, hel, ha, hR⟩ := alignment_receipt s hr hu hs
  exact ⟨[.bBool .InGuardedPage, .bBool .«__InstructionStep», .field .BTypeCompatible], by rw [Exception.Iesb.entryInertLocs_eq]; decide,
    el, rec, ret, off, e, e, t, hel, ha, Exception.restore_self _ _, rfl, rfl, hR⟩

/-- The witness is a genuine instance: the theorem applies to it. -/
example : True := by
  obtain ⟨X, hX, el, rec, ret, off, s, e, t, hel, ha, hregs, hmem, htags, hR⟩ := receipt_transport_sat
  have _ := Exception.Iesb.receipt_transport X hX el rec ret off hel s e t ha hregs hmem htags hR
  trivial

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `Iesb.receipt_transport_gen`: the same real entry, with PartTaken's own
extension `[SEE]`. -/
theorem receipt_transport_gen_sat :
    ∃ (X : Footprint) (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s e t : State),
      el ≠ 0#2 ∧
      (entryFootprint el (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
        (Exception.Iesb.entrySub.spe ++ X))).Pairwise Disj ∧
      (entryFootprint el (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
        (Exception.Iesb.entrySub.spe ++ X))).Nodup ∧
      s.regs.PSTATE.nRW = 0#1 ∧ Agree Exception.Iesb.entryReadLocs s.regs e.regs ∧
      X.restore s.regs e.regs = s.regs ∧ e.mem = s.mem ∧ e.tags = s.tags ∧
        Exception.Iesb.Receipt Exception.Iesb.entrySub el rec ret off e t := by
  obtain ⟨s, hr, hu, hs⟩ := s4_fetchInstr_pcAlignment_sat
  obtain ⟨el, rec, ret, off, e, t, hel, ha, hR⟩ := alignment_receipt s hr hu hs
  have hdn : (entryFootprint el (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
        (Exception.Iesb.entrySub.spe ++ [.bInt .SEE]))).Pairwise Disj ∧
      (entryFootprint el (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
        (Exception.Iesb.entrySub.spe ++ [.bInt .SEE]))).Nodup := by
    unfold Disj
    rcases Exception.el_cases el hel with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  exact ⟨[.bInt .SEE], el, rec, ret, off, e, e, t, hel, hdn.1, hdn.2, ha,
    fun l _ => by simpa [Footprint.restore] using Exception.restore_self [l] e.regs, Exception.restore_self _ _, rfl, rfl, hR⟩

/-- The general witness is a genuine instance. -/
example : True := by
  obtain ⟨X, el, rec, ret, off, s, e, t, hel, hd, hn, ha, hv, hregs, hmem, htags, hR⟩ := receipt_transport_gen_sat
  have _ := Exception.Iesb.receipt_transport_gen X el rec ret off hel s e t hd hn ha hv hregs hmem htags hR
  trivial

end


end IsaWitness.Std.Cycle.Proof
