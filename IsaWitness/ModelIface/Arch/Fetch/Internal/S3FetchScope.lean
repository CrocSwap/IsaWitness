/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S3FetchKeep
public import IsaWitness.ModelIface.Arch.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntrySecurityState
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.InstTactic

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
variable [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
variable [hDR : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Drive.Facts]
variable [hES : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
include hMF

/-!
# `FetchScopeNS` transport across pre-fetch writes (`S3FetchScope`)

Proves `FetchScopeNS` is preserved across `Drive.Same`, `pipeReg` (`EDSCR.PipeAdv := 1`),
`ShouldAdvanceIT := false`, and `ShouldAdvanceSS := true`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Kit.BitFieldSummary
open IsaWitness.ModelIface.Arch.S3FetchKeep

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Arch.S3FetchScope

/-- The register update that sets `EDSCR.PipeAdv := 1` after the `MDCCSR` read overlay. -/
def pipeReg : RegisterRef Regs Unit where
  get := fun _ => ()
  set := fun _ r =>
    Register._EDSCR.set (_update_EDSCR_Type_PipeAdv (Exception.edscrB r) 1#1) r

private theorem updateSameSlice {w : Nat} (x : BitVec w) (start len : Nat) :
    Sail.BitVec.updateSubrange' x start len (BitVec.slice x start len) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases before : i < start
  · exact getLsbD_update_below _ _ _ _ before
  · by_cases after : start + len ≤ i
    · exact getLsbD_update_above _ _ _ _ after
    · have lower : start ≤ i := by omega
      have inside : i - start < len := by omega
      have back : start + (i - start) = i := by omega
      simp [Sail.BitVec.updateSubrange', BitVec.slice, hi, inside, back]
      cases x[i] <;> simp

private theorem pipeHaltFields (word : BitVec 32) :
    let updated := _update_EDSCR_Type_PipeAdv word 1#1
    _get_EDSCR_Type_HDE updated = _get_EDSCR_Type_HDE word ∧
    _get_EDSCR_Type_TDA updated = _get_EDSCR_Type_TDA word ∧
    _get_EDSCR_Type_STATUS updated = _get_EDSCR_Type_STATUS word := by
  simp (config := {decide := true}) [_update_EDSCR_Type_PipeAdv, _get_EDSCR_Type_HDE,
    _get_EDSCR_Type_TDA, _get_EDSCR_Type_STATUS, extract_update_below]

private theorem pipeChannel (r : Regs) :
    BitVec.slice (_update_EDSCR_Type_PipeAdv (Exception.edscrB r) 1#1) 29 2 =
      BitVec.slice (Register.MDCCSR_EL0.get r) 29 2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have few : i = 0 ∨ i = 1 := by omega
  rcases few with rfl | rfl <;>
    simp [BitVec.slice, _update_EDSCR_Type_PipeAdv, Exception.edscrB,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']

theorem pipeWrite_run (s : State) :
    EDSCR_write (_update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1) s =
      .ok () (W pipeReg () s) := by
  have same := updateSameSlice (Register.MDCCSR_EL0.get s.regs) 29 2
  change Sail.BitVec.updateSubrange (Register.MDCCSR_EL0.get s.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2) =
      Register.MDCCSR_EL0.get s.regs at same
  have setSelf : Register.MDCCSR_EL0.set (Register.MDCCSR_EL0.get s.regs) s.regs = s.regs := by
    simp [Register.MDCCSR_EL0, Regs.ref_BitVec_64, UserView.LocAlg.regmap_set_self]
  unfold EDSCR_write
  simp only [bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply,
    pipeChannel, same, setSelf]
  rfl

theorem pipeViewFields (s : State) :
    let updated := Exception.edscrB (W pipeReg () s).regs
    _get_EDSCR_Type_HDE updated = _get_EDSCR_Type_HDE (Exception.edscrB s.regs) ∧
    _get_EDSCR_Type_TDA updated = _get_EDSCR_Type_TDA (Exception.edscrB s.regs) ∧
    _get_EDSCR_Type_STATUS updated = _get_EDSCR_Type_STATUS (Exception.edscrB s.regs) := by
  let raw := _update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1
  have overlay := hDC.edscrHaltFields raw (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)
  have pipe := pipeHaltFields (Exception.edscrB s.regs)
  exact ⟨overlay.1.trans pipe.1, overlay.2.1.trans pipe.2.1, overlay.2.2.trans pipe.2.2⟩

theorem pipeEdscrStatus (r : Regs) :
    (Register._EDSCR.get (pipeReg.set () r)).extractLsb' 0 6 =
      (Register._EDSCR.get r).extractLsb' 0 6 := by
  have h1 : (Register._EDSCR.get (pipeReg.set () r)).extractLsb' 0 6 =
      (_update_EDSCR_Type_PipeAdv (Exception.edscrB r) 1#1).extractLsb' 0 6 := rfl
  rw [h1]
  have h2 : ∀ (a : BitVec 32) (b : BitVec 2),
      (_update_EDSCR_Type_PipeAdv (Sail.BitVec.updateSubrange a 30 29 b) 1#1).extractLsb' 0 6 =
        a.extractLsb' 0 6 := by
    intro a b; ext i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp (config := {decide := true}) [_update_EDSCR_Type_PipeAdv,
        Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
        BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]
  exact h2 _ _

private theorem edscr_read_run' (s : State) :
    EDSCR_read () s = .ok (Exception.edscrB s.regs) s := rfl

private theorem halted_run' (s : State) :
    Halted () s = .ok (Exception.haltedB s.regs) s := by
  unfold Halted Exception.haltedB
  simp only [bind, EStateM.bind, edscr_read_run', pure, EStateM.pure]
  cases h : (_get_EDSCR_Type_STATUS (Exception.edscrB s.regs) == 1#6) <;>
    simp [EStateM.bind, EStateM.pure, edscr_read_run']

write_keep PipeKeep : pipeReg

theorem _root_.IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto.ArmFull.Functions.Halted
    (u : Unit) : PipeKeep (Halted u) := by
  cases u
  refine (PipeKeep.iff _).2 ((wKeep_iff pipeReg _).2 fun _ s => ?_)
  rw [halted_run', halted_run']
  simp only [Exception.haltedB, pipeViewFields s |>.2.2, mapFin]

#prop_gen ArmFull.Functions.CurrentSecurityState PipeKeep
  IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto by
  write_keep_inst_tac PipeKeep IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto
#prop_gen_slice ArmFull.Functions.DoubleLockStatus PipeKeep
  IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto 0 5 by
  write_keep_inst_tac PipeKeep IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto
#prop_gen_slice ArmFull.Functions.DoubleLockStatus PipeKeep
  IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto 6 44 by
  write_keep_inst_tac PipeKeep IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto
#prop_gen_slice ArmFull.Functions.HaltingAllowed PipeKeep
  IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto 0 56 by
  write_keep_inst_tac PipeKeep IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto
#prop_gen_slice ArmFull.Functions.HaltingAllowed PipeKeep
  IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto 57 63 by
  write_keep_inst_tac PipeKeep IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto
#prop_gen_slice ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom PipeKeep
  IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto 0 45 by
  write_keep_inst_tac PipeKeep IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto
#prop_gen_slice ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom PipeKeep
  IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto 46 53 by
  write_keep_inst_tac PipeKeep IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto
#prop_gen_slice ArmFull.Functions.AArch64_GenerateDebugExceptions PipeKeep
  IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto 0 45 by
  write_keep_inst_tac PipeKeep IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto
#prop_gen_slice ArmFull.Functions.AArch64_GenerateDebugExceptions PipeKeep
  IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto 46 65 by
  write_keep_inst_tac PipeKeep IsaWitness.ModelIface.Arch.S3FetchScope.PipeAuto

theorem PipeAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint
    (u : Unit) : PipeKeep (HaltOnBreakpointOrWatchpoint u) := by
  cases u
  refine (PipeKeep.iff _).2 ((wKeep_iff pipeReg _).2 fun _ s => ?_)
  have allowed := (wKeep_iff pipeReg _).1 ((PipeKeep.iff _).1
    (PipeAuto.ArmFull.Functions.HaltingAllowed ())) () s
  unfold _root_.ArmFull.Functions.HaltOnBreakpointOrWatchpoint
  simp only [bind, EStateM.bind, allowed]
  cases found : _root_.ArmFull.Functions.HaltingAllowed () s with
  | error e t => rfl
  | ok allowed t =>
    cases allowed <;>
      simp only [EStateM.bind, mapFin, Bool.false_eq_true, ite_false, ite_true,
        pure, EStateM.pure, edscr_read_run', pipeViewFields t |>.1]; try (split <;> rfl)

def advSameRegs (a b : Regs) : Prop :=
  sameRegs Register.ShouldAdvanceIT a b ∨ sameRegs Register.ShouldAdvanceSS a b

@[irreducible] def AdvKeep {α : Type} (p : IsaWitness.Std.Kit.Closure.M α) : Prop :=
  WKeep Register.ShouldAdvanceIT p ∧ WKeep Register.ShouldAdvanceSS p

theorem AdvKeep.iff {α : Type} (p : IsaWitness.Std.Kit.Closure.M α) :
    AdvKeep p ↔ WKeep Register.ShouldAdvanceIT p ∧ WKeep Register.ShouldAdvanceSS p := by
  unfold AdvKeep; exact Iff.rfl

theorem AdvKeep.closed : ClosedRL advSameRegs @AdvKeep where
  pure a := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).pure a, (wClosed Register.ShouldAdvanceSS).pure a⟩
  bind p f hp hf := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).bind p f ((AdvKeep.iff _).1 hp).1
       (fun x => ((AdvKeep.iff _).1 (hf x)).1),
     (wClosed Register.ShouldAdvanceSS).bind p f ((AdvKeep.iff _).1 hp).2
       (fun x => ((AdvKeep.iff _).1 (hf x)).2)⟩
  throw e := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).throw e, (wClosed Register.ShouldAdvanceSS).throw e⟩
  readReg r hr := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).readReg r (fun a b h => hr a b (.inl h)),
     (wClosed Register.ShouldAdvanceSS).readReg r (fun a b h => hr a b (.inr h))⟩
  logEvent e := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).logEvent e, (wClosed Register.ShouldAdvanceSS).logEvent e⟩
  occLabel n := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).occLabel n, (wClosed Register.ShouldAdvanceSS).occLabel n⟩
  chooseAt q l := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).chooseAt q l,
     (wClosed Register.ShouldAdvanceSS).chooseAt q l⟩
  choose q := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).choose q, (wClosed Register.ShouldAdvanceSS).choose q⟩
  writeByte a v := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).writeByte a v,
     (wClosed Register.ShouldAdvanceSS).writeByte a v⟩
  tryCatch p h hp hh := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).tryCatch p h ((AdvKeep.iff _).1 hp).1
       (fun e => ((AdvKeep.iff _).1 (hh e)).1),
     (wClosed Register.ShouldAdvanceSS).tryCatch p h ((AdvKeep.iff _).1 hp).2
       (fun e => ((AdvKeep.iff _).1 (hh e)).2)⟩

theorem AdvKeep.writeReg {τ : Type} (r : RegisterRef Regs τ) (v : τ)
    (hI : ∀ w s, Register.ShouldAdvanceIT.set w (r.set v s) =
      r.set v (Register.ShouldAdvanceIT.set w s))
    (hS : ∀ w s, Register.ShouldAdvanceSS.set w (r.set v s) =
      r.set v (Register.ShouldAdvanceSS.set w s)) :
    AdvKeep (Sail.ConcurrencyInterfaceV1.PreSail.writeReg r v) :=
  (AdvKeep.iff _).2 ⟨writeRegW _ _ _ hI, writeRegW _ _ _ hS⟩

set_option hygiene false in
macro "adv_reg" : tactic =>
  `(tactic| (intro a b h; rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> rfl))

set_option hygiene false in
macro "adv_tac " pfx:ident : tactic =>
  `(tactic| repeat (first
    | ev_abs_let_beta
    | rl_heads AdvKeep.closed resolving adv_reg
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
        refine AdvKeep.writeReg _ _ ?_ ?_ <;> wk_reg)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg;
        refine AdvKeep.writeReg _ _ ?_ ?_ <;> wk_reg)
    | ev_known_inst $pfx
    | rl_prims AdvKeep.closed resolving adv_reg
    | (ev_unfold_head)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

#prop_gen ArmFull.Functions.CurrentSecurityState AdvKeep AdvAuto by adv_tac AdvAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions AdvKeep AdvAuto by adv_tac AdvAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint AdvKeep AdvAuto by adv_tac AdvAuto

private theorem runVal_write' {α τ : Type} {r : RegisterRef Regs τ} {f : SailM α} (h : WKeep r f)
    (v : τ) (s : State) : runVal f (W r v s) = runVal f s := by
  have eqRun := run_eq r h v s
  change f (W r v s) = _ at eqRun
  unfold runVal
  rw [eqRun]
  cases f s <;> rfl

theorem fetchScopeNS_pipe (s : State) (sc : FetchScopeNS s) :
    FetchScopeNS (W pipeReg () s) := by
  obtain ⟨acc, c, ha, hs⟩ := sc.scope
  have hW : W pipeReg () s =
      W Register._EDSCR (_update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1) s := rfl
  refine ⟨sc.el0, sc.aarch64, sc.legal, sc.aligned, sc.softwareStepOff,
    ⟨acc, c, by rw [hW]; exact (ifetchAcc_edscr s _).trans ha,
     { cfg := by rw [hW]; exact (cfgAt_edscr s _ s.regs._PC).trans hs.cfg
       el0 := hs.el0
       nonsecure := hs.nonsecure
       kind := hs.kind
       plain := hs.plain
       s1on := by
         rw [hW]
         exact (runVal_write' ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1Enabled _ _)).1
           _ s).trans hs.s1on
       execEL0 := hs.execEL0
       aarch64 := hs.aarch64
       aa64el0 := hs.aa64el0
       noA32 := hs.noA32
       curSS := (runVal_write' ((PipeKeep.iff _).1
         (PipeAuto.ArmFull.Functions.CurrentSecurityState ())) () s).trans hs.curSS
       noSPE := hs.noSPE
       debugQuiet := by
         simpa only [runVal_write' ((PipeKeep.iff _).1
           (PipeAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions ())) () s,
           runVal_write' ((PipeKeep.iff _).1
           (PipeAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ())) () s,
           show Register.MDSCR_EL1.get (W pipeReg () s).regs = Register.MDSCR_EL1.get s.regs
             from rfl] using hs.debugQuiet
       descMem := hs.descMem }⟩⟩

theorem fetchScopeNS_it (s : State) (b : Bool) (sc : FetchScopeNS s) :
    FetchScopeNS (W Register.ShouldAdvanceIT b s) := by
  obtain ⟨acc, c, ha, hs⟩ := sc.scope
  refine ⟨sc.el0, sc.aarch64, sc.legal, sc.aligned, sc.softwareStepOff,
    ⟨acc, c, (ifetchAcc_it s b).trans ha,
     { cfg := (cfgAt_it s b s.regs._PC).trans hs.cfg
       el0 := hs.el0
       nonsecure := hs.nonsecure
       kind := hs.kind
       plain := hs.plain
       s1on := (runVal_write' ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1Enabled _ _)).2.1
         b s).trans hs.s1on
       execEL0 := hs.execEL0
       aarch64 := hs.aarch64
       aa64el0 := hs.aa64el0
       noA32 := hs.noA32
       curSS := (runVal_write' ((AdvKeep.iff _).1
         (AdvAuto.ArmFull.Functions.CurrentSecurityState ())).1 b s).trans hs.curSS
       noSPE := hs.noSPE
       debugQuiet := by
         simpa only [runVal_write' ((AdvKeep.iff _).1
           (AdvAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions ())).1 b s,
           runVal_write' ((AdvKeep.iff _).1
           (AdvAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ())).1 b s,
           show Register.MDSCR_EL1.get (W Register.ShouldAdvanceIT b s).regs =
             Register.MDSCR_EL1.get s.regs from rfl] using hs.debugQuiet
       descMem := hs.descMem }⟩⟩

theorem fetchScopeNS_ss (s : State) (b : Bool) (sc : FetchScopeNS s) :
    FetchScopeNS (W Register.ShouldAdvanceSS b s) := by
  obtain ⟨acc, c, ha, hs⟩ := sc.scope
  refine ⟨sc.el0, sc.aarch64, sc.legal, sc.aligned, sc.softwareStepOff,
    ⟨acc, c, (ifetchAcc_ss s b).trans ha,
     { cfg := (cfgAt_ss s b s.regs._PC).trans hs.cfg
       el0 := hs.el0
       nonsecure := hs.nonsecure
       kind := hs.kind
       plain := hs.plain
       s1on := (runVal_write' ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1Enabled _ _)).2.2
         b s).trans hs.s1on
       execEL0 := hs.execEL0
       aarch64 := hs.aarch64
       aa64el0 := hs.aa64el0
       noA32 := hs.noA32
       curSS := (runVal_write' ((AdvKeep.iff _).1
         (AdvAuto.ArmFull.Functions.CurrentSecurityState ())).2 b s).trans hs.curSS
       noSPE := hs.noSPE
       debugQuiet := by
         simpa only [runVal_write' ((AdvKeep.iff _).1
           (AdvAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions ())).2 b s,
           runVal_write' ((AdvKeep.iff _).1
           (AdvAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ())).2 b s,
           show Register.MDSCR_EL1.get (W Register.ShouldAdvanceSS b s).regs =
             Register.MDSCR_EL1.get s.regs from rfl] using hs.debugQuiet
       descMem := hs.descMem }⟩⟩

end IsaWitness.ModelIface.Arch.S3FetchScope
