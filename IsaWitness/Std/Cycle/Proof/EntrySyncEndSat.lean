/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.EntrySyncEnd
public import IsaWitness.Std.Cycle.Proof.S4Sat
import all IsaWitness.Std.Cycle.Proof.S4Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import IsaWitness.Std.UserView.Cycle.Internal.CycleProof
import all IsaWitness.Std.UserView.Fetch.Internal.Fetch
import IsaWitness.Std.Kit.Memory.Internal.MpamEL0

/-! Satisfiability of `entry_syncEnd`'s hypotheses on a real PC-alignment entry (the S4 witness state). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Mem

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Satisfiability of the hypotheses of `entry_syncEnd`: the observed PC-alignment entry from the S4 witness. -/
theorem entry_syncEnd_sat :
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (e tE : State),
      (el = 1#2 ∨ el = 2#2) ∧ Exception.Iesb.EntryCtx el e ∧ Exception.CatchQuiet e ∧
      AArch64_TakeException el rec ret off e = .error (.User (.Error_ExceptionTaken ())) tE ∧
      Register.SPESampleInFlight.get e.regs = false ∧
      _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get e.regs) = 0#1 ∧
      featureAt e.regs .FEAT_RME = false ∧ haveEL e.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get e.regs) = 1#1 ∧
      noAArch32Above e.regs ∧ featureAt e.regs .FEAT_AA64EL0 = true ∧
      (el = 2#2 → SimdAccess.el2At e.regs = true) ∧
      Register.ShouldAdvanceIT.get e.regs = false ∧
      (Register._EDSCR.get e.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  have hready : UserReadyCycle witStateMis := witStateMis_userReadyCycle
  have hsync : UserView.CycleSynchronousEntryConfig witStateMis.regs := witRegs_syncCfg
  have hUnaligned : witStateMis.regs._PC.toNat % 4 ≠ 0 := by decide +kernel
  generalize hsdef : witStateMis = s at hready hsync hUnaligned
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
  have entryEL2 (at2 : target = EL2) : SimdAccess.el2At entry.regs = true := by
    have query := Regime.el2Enabled_run entry
    rw [enabled at2] at query
    have canonical := IsaWitness.Std.Mem.el2_run entry.regs
      userE.noAArch32Above userE.aa64el0 entry rfl
    exact (EStateM.Result.ok.inj (canonical.symm.trans query)).1
  subst hsdef
  refine ⟨target, exc, u.regs._PC, 0, entry, final, levels, ctx, quiet, finished, ?_, ?_, ?_, ?_, ?_,
    userE.noAArch32Above, by rw [hfeat]; exact hready.aa64el0, entryEL2, ?_, ?_⟩
  · rw [entryCut]; decide +kernel
  · rw [entryCut]; exact hready.cfg.debugOff.mdscr.1
  · rw [hfeat]; exact witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [entryCut]; exact witRegs_haveEL3
  · rw [entryCut]; decide +kernel
  · rw [entryCut]; decide +kernel
  · rw [entryCut]; decide +kernel

/-- The witness is a genuine instance: the theorem applies to it. -/
example : True := by
  obtain ⟨el, rec, ret, off, e, tE, hel, ctx, quiet, hrun, idle, noStep, noRme, has3, ns, h32, h64, el2, hnoIT,
    hedscr⟩ := entry_syncEnd_sat
  have _ := entry_syncEnd el hel rec ret off e tE ctx quiet hrun idle noStep noRme has3 ns h32 h64 el2 hnoIT hedscr
  trivial

end


end IsaWitness.Std.Cycle.Proof
